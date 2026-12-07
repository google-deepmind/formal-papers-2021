module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debarnab Mitra, Lev Tauz, Lara Dolecek,
   "Overcoming Data Availability Attacks in Blockchain Systems: Short Code-Length LDPC Code
   Design for Coded Merkle Tree", arXiv:2108.13332 (v3), https://arxiv.org/abs/2108.13332, DOI:
   https://doi.org/10.1109/TCOMM.2022.3194138. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13332.PEGBase
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Papers.arxiv_2108_13332.LPOptimization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Progressive Edge Growth Algorithms (EC-PEG, MC-PEG, LC-PEG) and Cycle LP Bounds

This module builds on `Papers.arxiv_2108_13332.PEGBase` to formalize the entropy-constrained,
minimum-cycle, and LP-constrained PEG Tanner-graph design algorithms and cycle-based linear
programming relaxations of Mitra–Tauz–Dolecek (`arXiv:2108.13332v3`) under standard Lean
axioms:

1. **Entropy-Constrained PEG (`EC-PEG`, Section III-B, Algorithm 3)**: newly formed $g$-cycles
   `newCycles`, cycle VN supports `cycleVNs`, incremental cycle counts `updateCycleCounts`,
   normalized and joint cycle distributions `normCycleDist` and `jointCycleDist`, discrete
   Shannon entropy `shannonVecEntropy` (nonnegativity, Dirac vanishing, $\log_2 n$ uniform bound),
   and `ecPegBuild` with exact VN degree regularity `ecPegBuild_vnDeg`.
2. **Cycle-to-stopping-set LP bound and modified cycle LP (Section IV-B, `\label{eqn:LP_LC_PEG}`)**:
   `max_stoppingSet_le_max_cycle`, cycle VN support finset `cycleVNSets`, base-layer to cycle-LP
   objective bound `baseLPObj_le_cycleLPObj`, epigraph encoding `cycleLPMatrix`/`cycleLPRhs`,
   strong LP duality `exists_cycleLP_optimal`, and optimal value `lpObjectiveValue`.
3. **MC-PEG and LC-PEG (Section IV-B, Remark 4 and Algorithm 4)**: minimum-new-cycle selection
   `minNewCyclesCNs` ($\mathcal{K}_{\mathrm{mincycles}}$), cycle EMD `cycleEMD`, bad-cycle filtering
   ($\mathrm{EMD} \le T_{\mathrm{th}}$), `mcPegBuild` and `lcPegBuild` with exact VN degree
   regularity (`mcPegBuild_vnDeg`, `lcPegBuild_vnDeg`), and concrete $(4, 3, 2)$ and $(6, 4, 3)$
   witnesses.

## Main declarations

- `Papers.arxiv_2108_13332.newCycles`, `cycleVNs`, `updateCycleCounts`, `normCycleDist`,
  `jointCycleDist`, `shannonVecEntropy`, `ecPegSelectCN`, `ecPegStep`, `ecPegInnerLoop`,
  `ecPegBuild`, `ecPegBuild_vnDeg`, `max_stoppingSet_le_max_cycle`, `cycleVNSets`,
  `cycleIncidenceMatrix`, `cycleLPObj`, `baseLPObj_le_cycleLPObj`, `cycleLPMatrix`, `cycleLPRhs`,
  `cycleLP_isUnrestrictedIneqPrimalFeasible_iff`, `exists_cycleLP_optimal`, `lpObjectiveValue`,
  `minNewCyclesCNs`, `cycleEMD`, `mcPegSelectCN`, `mcPegStep`, `mcPegInnerLoop`, `mcPegBuild`,
  `mcPegBuild_vnDeg`, `lcPegSelectCN`, `lcPegStep`, `lcPegInnerLoop`, `lcPegBuild`,
  `lcPegBuild_vnDeg`, `exists_ecPegBuild_4x3_witness`, `exists_lcPegBuild_4x3_witness`,
  `exists_regular_dv3_witness`.

## Source correspondence

- `ms.tex`:
  - Section III-B, Algorithm 3:
    `newCycles`, `updateCycleCounts`, `normCycleDist`, `jointCycleDist`, `shannonVecEntropy`,
    `ecPegSelectCN`, `ecPegStep`, `ecPegInnerLoop`, `ecPegBuild`, `ecPegBuild_vnDeg`.
  - Section IV-B, cycle-to-stopping-set bound and LP (Eq. (3)):
    `max_stoppingSet_le_max_cycle`, `cycleVNSets`,
    `baseLPObj_le_cycleLPObj`, `cycleIncidenceMatrix`, `cycleLPObj`, `cycleLPMatrix`, `cycleLPRhs`,
    `cycleLP_isUnrestrictedIneqPrimalFeasible_iff`, `exists_cycleLP_optimal`, `lpObjectiveValue`.
  - Section IV-B, Remark 4 and Algorithm 4:
    `minNewCyclesCNs`, `cycleEMD`, `mcPegBuild`, `mcPegBuild_vnDeg`, `lcPegSelectCN`,
    `lcPegStep`, `lcPegInnerLoop`, `lcPegBuild`, `lcPegBuild_vnDeg`.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2108_13332

open InformationTheory

/-! ### 1. Entropy-Constrained PEG (EC-PEG, Algorithm 3) -/

section ECPEG

/-- Newly formed `g`-cycles resulting from adding edge `(c, v)` to `G`. -/
noncomputable def newCycles {m n : ℕ} (G : BipartiteTannerGraph m n) (v : Fin n)
    (c : Fin m) (g : ℕ) : Finset (Finset (Sym2 (Fin n ⊕ Fin m))) :=
  cyclesOfLength (tannerMatrix (addEdge G c v)) g \ cyclesOfLength (tannerMatrix G) g

theorem newCycles_def {m n : ℕ} (G : BipartiteTannerGraph m n) (v : Fin n)
    (c : Fin m) (g : ℕ) :
    newCycles G v c g =
      cyclesOfLength (tannerMatrix (addEdge G c v)) g \ cyclesOfLength (tannerMatrix G) g := rfl

@[simp, grind =] theorem mem_newCycles_iff {m n : ℕ} (G : BipartiteTannerGraph m n)
    (v : Fin n) (c : Fin m) (g : ℕ) (E : Finset (Sym2 (Fin n ⊕ Fin m))) :
    E ∈ newCycles G v c g ↔
      E ∈ cyclesOfLength (tannerMatrix (addEdge G c v)) g ∧
        E ∉ cyclesOfLength (tannerMatrix G) g :=
  Finset.mem_sdiff

/-- Every cycle in `newCycles G v c g` uses the newly inserted edge `s(.inl v, .inr c)`. -/
theorem mem_edge_of_mem_newCycles {m n : ℕ} (G : BipartiteTannerGraph m n)
    (v : Fin n) (c : Fin m) (g : ℕ) {E : Finset (Sym2 (Fin n ⊕ Fin m))}
    (hE : E ∈ newCycles G v c g) : s(.inl v, .inr c) ∈ E := by
  obtain ⟨hE1, hE2⟩ := (mem_newCycles_iff G v c g E).mp hE
  obtain ⟨a, w, hw, hlen, rfl⟩ :=
    (isTannerCycleEdgeSet_def _ g E).mp ((mem_cyclesOfLength_iff _ g E).mp hE1)
  by_contra hnot
  exact hE2 (mem_cyclesOfLength_of_not_mem_new_edge G v c w hw hlen
    fun h ↦ hnot (List.mem_toFinset.mpr h))

theorem newCycles_eq_empty_of_pegCandidates_none {m n : ℕ} (G : BipartiteTannerGraph m n)
    (v : Fin n) {c : Fin m} (hnone : (pegCandidates G v).2 = none)
    (hc : c ∈ (pegCandidates G v).1) (g : ℕ) : newCycles G v c g = ∅ := by
  rw [newCycles_def, (pegCandidates_none_no_cycle G v hnone hc).2 g, Finset.sdiff_self]

theorem newCycles_eq_empty_of_lt_pegCandidates_some {m n : ℕ} (G : BipartiteTannerGraph m n)
    (v : Fin n) {c : Fin m} {g₀ g : ℕ} (hsome : (pegCandidates G v).2 = some g₀)
    (hg₀ : 4 ≤ g₀) (hc : c ∈ (pegCandidates G v).1) (hlt : g < g₀) :
    newCycles G v c g = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro E hE
  have hedge := mem_edge_of_mem_newCycles G v c g hE
  obtain ⟨a, w, hw, hlen, rfl⟩ := (isTannerCycleEdgeSet_def _ g E).mp
    ((mem_cyclesOfLength_iff _ g E).mp ((mem_newCycles_iff G v c g E).mp hE).1)
  have := pegCandidates_some_girth_bound G v hsome hg₀ hc a w hw (List.mem_toFinset.mp hedge)
  omega

/-- Variable nodes participating in a cycle edge set `E`. -/
noncomputable def cycleVNs {m n : ℕ} (E : Finset (Sym2 (Fin n ⊕ Fin m))) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v : Fin n ↦ vnTouchesCycle (ρ := Fin m) v E

theorem cycleVNs_def {m n : ℕ} (E : Finset (Sym2 (Fin n ⊕ Fin m))) :
    cycleVNs E = by
      classical
      exact Finset.univ.filter fun v : Fin n ↦ vnTouchesCycle (ρ := Fin m) v E := rfl

@[simp, grind =] theorem mem_cycleVNs_iff {m n : ℕ} (E : Finset (Sym2 (Fin n ⊕ Fin m)))
    (v : Fin n) : v ∈ cycleVNs E ↔ vnTouchesCycle (ρ := Fin m) v E := by
  classical
  simp [cycleVNs_def]

theorem card_cycleVNs_of_mem_cyclesOfLength {m n : ℕ}
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} {g : ℕ}
    {E : Finset (Sym2 (Fin n ⊕ Fin m))} (hE : E ∈ cyclesOfLength H g) :
    g = 2 * (cycleVNs E).card ∧ 2 ≤ (cycleVNs E).card := by
  classical
  obtain ⟨a, w, hw, hlen, rfl⟩ :=
    (isTannerCycleEdgeSet_def H g E).mp ((mem_cyclesOfLength_iff H g E).mp hE)
  have h1 := tannerGraph_isCycle_length_eq_two_mul_card_filter H hw
  have h2 := (tannerGraph_isCycle_four_le_length H hw).2
  have heq : cycleVNs w.edges.toFinset =
      Finset.univ.filter fun v : Fin n ↦ Sum.inl v ∈ w.support := by
    ext v; simp [vnTouchesCycle_iff_mem_support hw v]
  rw [← heq, hlen] at h1; exact ⟨h1, by omega⟩

theorem cycleVNs_nonempty_of_mem_cyclesOfLength {m n : ℕ}
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} {g : ℕ}
    {E : Finset (Sym2 (Fin n ⊕ Fin m))} (hE : E ∈ cyclesOfLength H g) :
    (cycleVNs E).Nonempty :=
  Finset.card_pos.mp (by have := (card_cycleVNs_of_mem_cyclesOfLength hE).2; omega)

/-- Incremental update of variable-node `g'`-cycle touch counts upon adding edge `(c, v)`. -/
noncomputable def updateCycleCounts {m n : ℕ} (G : BipartiteTannerGraph m n)
    (v : Fin n) (c : Fin m) (g : ℕ) (counts : ℕ → Fin n → ℕ) : ℕ → Fin n → ℕ :=
  fun g' i ↦
    if g' = g then
      counts g i +
        (@Finset.filter _ (fun E ↦ vnTouchesCycle (ρ := Fin m) i E) (Classical.decPred _)
          (newCycles G v c g)).card
    else counts g' i

theorem updateCycleCounts_def {m n : ℕ} (G : BipartiteTannerGraph m n)
    (v : Fin n) (c : Fin m) (g : ℕ) (counts : ℕ → Fin n → ℕ) :
    updateCycleCounts G v c g counts = fun g' i ↦
      if g' = g then
        counts g i +
          (@Finset.filter _ (fun E ↦ vnTouchesCycle (ρ := Fin m) i E) (Classical.decPred _)
            (newCycles G v c g)).card
      else counts g' i := rfl

@[simp, grind =] theorem updateCycleCounts_apply {m n : ℕ} (G : BipartiteTannerGraph m n)
    (v : Fin n) (c : Fin m) (g : ℕ) (counts : ℕ → Fin n → ℕ) (g' : ℕ) (i : Fin n) :
    updateCycleCounts G v c g counts g' i =
      if g' = g then
        counts g i +
          (@Finset.filter _ (fun E ↦ vnTouchesCycle (ρ := Fin m) i E) (Classical.decPred _)
            (newCycles G v c g)).card
      else counts g' i := rfl

/-- Normalized cycle distribution `α^(g')_i = c^(g')_i / ∑_k c^(g')_k` (with `0 / 0 = 0`). -/
noncomputable def normCycleDist {n : ℕ} (c : Fin n → ℕ) (i : Fin n) : ℝ :=
  (c i : ℝ) / ∑ k : Fin n, (c k : ℝ)

theorem normCycleDist_def {n : ℕ} (c : Fin n → ℕ) (i : Fin n) :
    normCycleDist c i = (c i : ℝ) / ∑ k : Fin n, (c k : ℝ) := rfl

theorem normCycleDist_nonneg {n : ℕ} (c : Fin n → ℕ) (i : Fin n) :
    0 ≤ normCycleDist c i := by rw [normCycleDist_def]; positivity

theorem normCycleDist_le_one {n : ℕ} (c : Fin n → ℕ) (i : Fin n) :
    normCycleDist c i ≤ 1 := by
  rw [normCycleDist_def]
  have hsum_nonneg : (0 : ℝ) ≤ ∑ k : Fin n, (c k : ℝ) := Finset.sum_nonneg fun k _ ↦ by positivity
  by_cases h0 : (∑ k : Fin n, (c k : ℝ)) = 0
  · simp [h0]
  · rw [div_le_one (lt_of_le_of_ne hsum_nonneg (Ne.symm h0))]
    exact Finset.single_le_sum (fun k _ ↦ Nat.cast_nonneg (c k)) (Finset.mem_univ i)

theorem sum_normCycleDist_eq_one_of_pos {n : ℕ} {c : Fin n → ℕ} (hpos : ∃ k : Fin n, 0 < c k) :
    ∑ i : Fin n, normCycleDist c i = 1 := by
  obtain ⟨k₀, hk₀⟩ := hpos
  have hsum_pos : (0 : ℝ) < ∑ k : Fin n, (c k : ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast hk₀)
      (Finset.single_le_sum (fun k _ ↦ Nat.cast_nonneg (c k)) (Finset.mem_univ k₀))
  simp_rw [normCycleDist_def, ← Finset.sum_div]; exact div_self hsum_pos.ne'

/-- Joint average cycle distribution `α̃` over even cycle lengths in `[4, gMax)`. -/
noncomputable def jointCycleDist {n : ℕ} (gMax : ℕ) (counts : ℕ → Fin n → ℕ) (i : Fin n) : ℝ :=
  let lengths := (Finset.Ico 4 gMax).filter Even
  ∑ g' ∈ lengths, normCycleDist (counts g') i / (lengths.card : ℝ)

theorem jointCycleDist_def {n : ℕ} (gMax : ℕ) (counts : ℕ → Fin n → ℕ) (i : Fin n) :
    jointCycleDist gMax counts i =
      let lengths := (Finset.Ico 4 gMax).filter Even
      ∑ g' ∈ lengths, normCycleDist (counts g') i / (lengths.card : ℝ) := rfl

theorem jointCycleDist_nonneg {n : ℕ} (gMax : ℕ) (counts : ℕ → Fin n → ℕ) (i : Fin n) :
    0 ≤ jointCycleDist gMax counts i := by
  rw [jointCycleDist_def]
  exact Finset.sum_nonneg fun g' _ ↦ div_nonneg (normCycleDist_nonneg _ i) (Nat.cast_nonneg _)

theorem jointCycleDist_le_one {n : ℕ} (gMax : ℕ) (counts : ℕ → Fin n → ℕ) (i : Fin n) :
    jointCycleDist gMax counts i ≤ 1 := by
  rw [jointCycleDist_def]
  let lengths := (Finset.Ico 4 gMax).filter Even
  by_cases h0 : lengths.card = 0
  · simp [lengths, h0]
  · have hpos : (0 : ℝ) < (lengths.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    calc
      ∑ g' ∈ lengths, normCycleDist (counts g') i / (lengths.card : ℝ)
          ≤ ∑ _g' ∈ lengths, (1 : ℝ) / (lengths.card : ℝ) :=
            Finset.sum_le_sum fun g' _ ↦
              div_le_div_of_nonneg_right (normCycleDist_le_one _ i) hpos.le
      _ = (lengths.card : ℝ) * ((1 : ℝ) / (lengths.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := by field_simp [hpos.ne']

/-- Base-2 discrete Shannon entropy `ℋ(α) = ∑_i -α_i log_2(α_i)` of a vector `α : Fin n → ℝ`. -/
noncomputable def shannonVecEntropy {n : ℕ} (α : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, Real.negMulLog (α i) / Real.log 2

theorem shannonVecEntropy_def {n : ℕ} (α : Fin n → ℝ) :
    shannonVecEntropy α = ∑ i : Fin n, Real.negMulLog (α i) / Real.log 2 := rfl

theorem shannonVecEntropy_nonneg {n : ℕ} {α : Fin n → ℝ}
    (h0 : ∀ i : Fin n, 0 ≤ α i) (h1 : ∀ i : Fin n, α i ≤ 1) :
    0 ≤ shannonVecEntropy α := by
  rw [shannonVecEntropy_def]
  exact Finset.sum_nonneg fun i _ ↦
    div_nonneg (Real.negMulLog_nonneg (h0 i) (h1 i)) (Real.log_pos (by norm_num)).le

theorem shannonVecEntropy_dirac_eq_zero {n : ℕ} (i₀ : Fin n) :
    shannonVecEntropy (fun i : Fin n ↦ if i = i₀ then (1 : ℝ) else 0) = 0 := by
  rw [shannonVecEntropy_def]
  exact Finset.sum_eq_zero fun i _ ↦ by by_cases hi : i = i₀ <;> simp [hi]

/-- Any probability distribution `α` on `Fin n` (`0 < n`) has entropy at most `log_2 n`. -/
theorem shannonVecEntropy_le_logb_card {n : ℕ} (hn : 0 < n) {α : Fin n → ℝ}
    (h0 : ∀ i : Fin n, 0 ≤ α i) (hsum : ∑ i : Fin n, α i = 1) :
    shannonVecEntropy α ≤ Real.logb 2 n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ i : Fin n,
      (n : ℝ) * Real.negMulLog (α i) - (n : ℝ) * α i * Real.log (n : ℝ) ≤ 1 - (n : ℝ) * α i := by
    intro i
    have hlog : Real.negMulLog ((n : ℝ) * α i) =
        (n : ℝ) * Real.negMulLog (α i) - (n : ℝ) * α i * Real.log (n : ℝ) := by
      by_cases hai : α i = 0; · simp [hai]
      · simp only [Real.negMulLog, Real.log_mul hn_pos.ne' hai]; ring
    rw [← hlog]; exact Real.negMulLog_le_one_sub_self (mul_nonneg hn_pos.le (h0 i))
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm i
  have hlhs : ∑ i : Fin n, ((n : ℝ) * Real.negMulLog (α i) -
      (n : ℝ) * α i * Real.log (n : ℝ)) =
      (n : ℝ) * (∑ i : Fin n, Real.negMulLog (α i)) - (n : ℝ) * Real.log (n : ℝ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h2 : ∑ i : Fin n, (n : ℝ) * α i * Real.log (n : ℝ) =
        ((n : ℝ) * Real.log (n : ℝ)) * ∑ i : Fin n, α i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h2, hsum, mul_one]
  have hrhs : ∑ i : Fin n, (1 - (n : ℝ) * α i) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, hsum, mul_one, sub_self]
  rw [hlhs, hrhs] at hsum_le
  have hnat_le : ∑ i : Fin n, Real.negMulLog (α i) ≤ Real.log (n : ℝ) :=
    le_of_mul_le_mul_left (by linarith) hn_pos
  rw [shannonVecEntropy_def, ← Finset.sum_div, ← Real.log_div_log]
  exact div_le_div_of_nonneg_right hnat_le hlog2_pos.le

/-- The uniform distribution `1 / n` on `Fin n` (`0 < n`) achieves maximum entropy `log_2 n`. -/
theorem shannonVecEntropy_uniform_eq_logb_card {n : ℕ} (hn : 0 < n) :
    shannonVecEntropy (fun _ : Fin n ↦ (1 : ℝ) / (n : ℝ)) = Real.logb 2 n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [shannonVecEntropy_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Real.log_div_log]
  have hneg : Real.negMulLog ((1 : ℝ) / (n : ℝ)) = (1 : ℝ) / (n : ℝ) * Real.log (n : ℝ) := by
    rw [Real.negMulLog, one_div, Real.log_inv]; ring
  rw [hneg]; field_simp [hn_pos.ne']

/-- Check-node selection rule of EC-PEG for variable node `v`. -/
noncomputable def ecPegSelectCN {m n : ℕ} (hm : 0 < m) (gMax : ℕ)
    (G : BipartiteTannerGraph m n) (counts : ℕ → Fin n → ℕ) (v : Fin n) : Fin m :=
  match (pegCandidates G v).2 with
  | none => pegSelectMinDeg hm G v
  | some g =>
    if gMax ≤ g then pegSelectMinDeg hm G v
    else argminFinset (pegCandidates G v).1 (pegCandidates_nonempty hm G v) fun c ↦
      shannonVecEntropy (jointCycleDist gMax (updateCycleCounts G v c g counts))

private lemma ecPegSelectCN_mem_candidates {m n : ℕ} (hm : 0 < m) (gMax : ℕ)
    (G : BipartiteTannerGraph m n) (counts : ℕ → Fin n → ℕ) (v : Fin n) :
    ecPegSelectCN hm gMax G counts v ∈ (pegCandidates G v).1 := by
  rcases h : (pegCandidates G v).2 with _ | g
  · simp only [ecPegSelectCN, h]; exact pegSelectMinDeg_mem_candidates hm G v
  · simp only [ecPegSelectCN, h]; by_cases hg : gMax ≤ g
    · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hg)]
      exact pegSelectMinDeg_mem_candidates hm G v
    · rw [ite_eq_right_iff.mpr fun hy ↦ False.elim (hg hy)]
      exact argminFinset_mem _ _ (fun c ↦
        shannonVecEntropy (jointCycleDist gMax (updateCycleCounts G v c g counts)))

/-- Single edge-addition step of EC-PEG for variable node `v`. -/
noncomputable def ecPegStep {m n : ℕ} (gMax : ℕ)
    (state : BipartiteTannerGraph m n × (ℕ → Fin n → ℕ)) (v : Fin n) :
    BipartiteTannerGraph m n × (ℕ → Fin n → ℕ) :=
  if hm : 0 < m then
    let cSel := ecPegSelectCN hm gMax state.1 state.2 v
    let G' := addEdge state.1 cSel v
    let counts' := match (pegCandidates state.1 v).2 with
      | none => state.2
      | some g => if gMax ≤ g then state.2 else updateCycleCounts state.1 v cSel g state.2
    (G', counts')
  else state

/-- Inner `d_v`-edge loop of EC-PEG for a single variable node `v`. -/
noncomputable def ecPegInnerLoop {m n : ℕ} (d_v gMax : ℕ)
    (state : BipartiteTannerGraph m n × (ℕ → Fin n → ℕ)) (v : Fin n) :
    BipartiteTannerGraph m n × (ℕ → Fin n → ℕ) :=
  (fun st ↦ ecPegStep gMax st v)^[d_v] state

/-- Entropy-Constrained PEG (`EC-PEG`) Tanner-graph construction with `n` variable nodes,
`m` check nodes, target variable degree `d_v`, and cycle-length bound `gMax`. -/
noncomputable def ecPegBuild (n m d_v gMax : ℕ) : BipartiteTannerGraph m n :=
  ((List.finRange n).foldl (ecPegInnerLoop d_v gMax) (emptyTannerGraph m n, fun _ _ ↦ 0)).1

/-- When `d_v ≤ m`, every variable node `v : Fin n` in `ecPegBuild n m d_v gMax` has exact degree
`d_v`. -/
theorem ecPegBuild_vnDeg {n m d_v gMax : ℕ} (hd : d_v ≤ m) (v : Fin n) :
    vnDeg (ecPegBuild n m d_v gMax) v = d_v := by
  refine finRange_foldl_vnDeg Prod.fst (emptyTannerGraph m n, fun _ _ ↦ 0) rfl (ecPegStep gMax)
    (fun st u hlt ↦ ?_) hd v
  have hm : 0 < m := by omega
  simpa [ecPegStep, hm] using vnDeg_addEdge_of_not_adj st.1
    (pegCandidates_not_adj st.1 u hlt (ecPegSelectCN_mem_candidates hm gMax st.1 st.2 u))

theorem ecPegBuild_tannerGraph_isBipartite (n m d_v gMax : ℕ) :
    (tannerGraph (tannerMatrix (ecPegBuild n m d_v gMax))).IsBipartite :=
  tannerGraph_isBipartite _

theorem ecPegBuild_tannerGraph_vnDegree {n m d_v gMax : ℕ} (hd : d_v ≤ m) (v : Fin n) :
    (tannerGraph (tannerMatrix (ecPegBuild n m d_v gMax))).degree (.inl v) = d_v := by
  rw [tannerGraph_degree_inl_eq_vnDeg, ecPegBuild_vnDeg hd v]

end ECPEG

/-! ### 2. Cycle-to-Stopping-Set LP Bound and Modified Cycle LP -/

section CycleLP

/-- Cycle-covering supremum inequality: if every stopping set `ψ ∈ Ψ` contains some cycle `O ∈ C`,
then `max_{ψ ∈ Ψ} (1 - ∑_{i ∈ ψ} x_i) ≤ max_{O ∈ C} (1 - ∑_{i ∈ O} x_i)` for any `x ≥ 0`. -/
theorem max_stoppingSet_le_max_cycle {n : ℕ}
    (Ψ : Finset (Finset (Fin n))) (hΨ : Ψ.Nonempty)
    (C : Finset (Finset (Fin n))) (hC : C.Nonempty)
    (hcov : ∀ ψ ∈ Ψ, ∃ O ∈ C, O ⊆ ψ)
    {x : Fin n → ℝ} (hx : ∀ i : Fin n, 0 ≤ x i) :
    Ψ.sup' hΨ (fun ψ ↦ 1 - ∑ i ∈ ψ, x i) ≤ C.sup' hC (fun O ↦ 1 - ∑ i ∈ O, x i) := by
  refine Finset.sup'_le hΨ _ fun ψ hψ ↦ ?_
  obtain ⟨O, hOC, hOψ⟩ := hcov ψ hψ
  exact (sub_le_sub_left (Finset.sum_le_sum_of_subset_of_nonneg hOψ fun i _ _ ↦ hx i) 1).trans
    (Finset.le_sup' (fun O' ↦ 1 - ∑ i ∈ O', x i) hOC)

/-- Finset of variable-node supports of all simple cycles in `tannerGraph H`. -/
noncomputable def cycleVNSets {ρ F : Type*} [Zero F] {n : ℕ}
    (H : Matrix ρ (Fin n) F) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun O : Finset (Fin n) ↦
    ∃ (a : Fin n ⊕ ρ) (w : (tannerGraph H).Walk a a),
      w.IsCycle ∧ ∀ v : Fin n, v ∈ O ↔ Sum.inl v ∈ w.support

theorem cycleVNSets_def {ρ F : Type*} [Zero F] {n : ℕ}
    (H : Matrix ρ (Fin n) F) :
    cycleVNSets H = by
      classical
      exact Finset.univ.filter fun O : Finset (Fin n) ↦
        ∃ (a : Fin n ⊕ ρ) (w : (tannerGraph H).Walk a a),
          w.IsCycle ∧ ∀ v : Fin n, v ∈ O ↔ Sum.inl v ∈ w.support := rfl

@[simp, grind =] theorem mem_cycleVNSets_iff {ρ F : Type*} [Zero F] {n : ℕ}
    (H : Matrix ρ (Fin n) F) (O : Finset (Fin n)) :
    O ∈ cycleVNSets H ↔
      ∃ (a : Fin n ⊕ ρ) (w : (tannerGraph H).Walk a a),
        w.IsCycle ∧ ∀ v : Fin n, v ∈ O ↔ Sum.inl v ∈ w.support := by
  classical
  rw [cycleVNSets_def, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ O)

/-- When every variable node has degree `≥ 2`, every stopping set of `H` contains the variable-node
support of some simple cycle in `cycleVNSets H`. -/
theorem exists_cycleVNSet_subset_of_isStoppingSet {ρ F : Type*} [Zero F] [DecidableEq F]
    [Fintype ρ] {n : ℕ} (H : Matrix ρ (Fin n) F)
    (hdeg : ∀ v : Fin n, 2 ≤ (tannerGraph H).degree (.inl v))
    {ψ : Finset (Fin n)} (hψ : IsStoppingSet H ψ) :
    ∃ O ∈ cycleVNSets H, O ⊆ ψ := by
  classical
  obtain ⟨a, w, hw, hsub⟩ := exists_cycle_subset_of_isStoppingSet H hψ (fun v _ ↦ hdeg v)
  let O : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ Sum.inl v ∈ w.support
  exact ⟨O, (mem_cycleVNSets_iff H O).mpr ⟨a, w, hw, fun v ↦ by simp [O]⟩,
    fun v hv ↦ hsub v (Finset.mem_filter.mp hv).2⟩

theorem exists_cycleVNSet_subset_of_mem_smallStoppingSets {ρ F : Type*} [Zero F] [DecidableEq F]
    [Fintype ρ] {n : ℕ} (H : Matrix ρ (Fin n) F)
    (hdeg : ∀ v : Fin n, 2 ≤ (tannerGraph H).degree (.inl v))
    (μ : ℕ) {ψ : Finset (Fin n)} (hψ : ψ ∈ smallStoppingSets H μ) :
    ∃ O ∈ cycleVNSets H, O ⊆ ψ :=
  exists_cycleVNSet_subset_of_isStoppingSet H hdeg ((mem_smallStoppingSets_iff H μ ψ).mp hψ).1

/-- Variable-to-cycle incidence matrix `C` of size `|L| × n` (`C_{k, i} = 1` iff `i ∈ O_k`). -/
def cycleIncidenceMatrix {n : ℕ} (L : Finset (Finset (Fin n))) : Matrix ↥L (Fin n) ℝ :=
  Matrix.of fun k i ↦ if i ∈ k.1 then 1 else 0

theorem cycleIncidenceMatrix_def {n : ℕ} (L : Finset (Finset (Fin n))) :
    cycleIncidenceMatrix L = Matrix.of fun k i ↦ if i ∈ k.1 then 1 else 0 := rfl

@[simp, grind =] theorem cycleIncidenceMatrix_apply {n : ℕ} (L : Finset (Finset (Fin n)))
    (k : ↥L) (i : Fin n) : cycleIncidenceMatrix L k i = if i ∈ k.1 then 1 else 0 := rfl

theorem cycleIncidenceMatrix_mulVec_apply {n : ℕ} (L : Finset (Finset (Fin n)))
    (x : Fin n → ℝ) (k : ↥L) :
    (cycleIncidenceMatrix L *ᵥ x) k = ∑ i ∈ k.1, x i := by
  rw [Matrix.mulVec, dotProduct]
  calc ∑ i : Fin n, cycleIncidenceMatrix L k i * x i
      = ∑ i : Fin n, if i ∈ k.1 then x i else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [cycleIncidenceMatrix_apply]; split_ifs <;> simp
    _ = ∑ i ∈ k.1, x i := by simp

/-- Objective function of the modified cycle-based LP:
`max(max_{O ∈ L} (1 - (C *ᵥ x)_O), θ * (1 - βL * μ))`. -/
noncomputable def cycleLPObj {n : ℕ} (L : Finset (Finset (Fin n))) (θ : ℝ) (μ : ℕ)
    (x : Fin n → ℝ) (βL : ℝ) : ℝ :=
  if h : L.Nonempty then
    max ((Finset.univ : Finset ↥L).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨_, h.choose_spec⟩⟩)
      (fun k ↦ 1 - (cycleIncidenceMatrix L *ᵥ x) k)) (θ * (1 - βL * (μ : ℝ)))
  else θ * (1 - βL * (μ : ℝ))

theorem cycleLPObj_def {n : ℕ} (L : Finset (Finset (Fin n))) (θ : ℝ) (μ : ℕ)
    (x : Fin n → ℝ) (βL : ℝ) :
    cycleLPObj L θ μ x βL =
      if h : L.Nonempty then
        max ((Finset.univ : Finset ↥L).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨_, h.choose_spec⟩⟩)
          (fun k ↦ 1 - (cycleIncidenceMatrix L *ᵥ x) k)) (θ * (1 - βL * (μ : ℝ)))
      else θ * (1 - βL * (μ : ℝ)) := rfl

theorem cycleLPObj_eq_of_nonempty {n : ℕ} (L : Finset (Finset (Fin n))) (θ : ℝ) (μ : ℕ)
    (x : Fin n → ℝ) (βL : ℝ) (hne : L.Nonempty) :
    cycleLPObj L θ μ x βL =
      max ((Finset.univ : Finset ↥L).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨_, hne.choose_spec⟩⟩)
        (fun k ↦ 1 - (cycleIncidenceMatrix L *ᵥ x) k)) (θ * (1 - βL * (μ : ℝ))) := by
  rw [cycleLPObj_def]; simp only [hne, ↓reduceDIte]

private lemma sup'_univ_subtype_eq {α : Type*} (S : Finset α) (h : S.Nonempty) (f : α → ℝ) :
    (Finset.univ : Finset ↥S).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨_, h.choose_spec⟩⟩)
      (fun k ↦ f k.1) = S.sup' h f :=
  le_antisymm (Finset.sup'_le _ _ fun k _ ↦ Finset.le_sup' f k.2)
    (Finset.sup'_le h f fun a ha ↦ Finset.le_sup' (fun k : ↥S ↦ f k.1) (Finset.mem_univ ⟨a, ha⟩))

/-- Cycle-to-stopping-set LP objective upper bound: when every variable node has degree `≥ 2`,
the base-layer LP objective `baseLPObj H μ θ x βL` is upper-bounded by
`cycleLPObj (cycleVNSets H) θ μ x βL` for every `x ≥ 0` and `βL`. -/
theorem baseLPObj_le_cycleLPObj {ρ F : Type*} [Zero F] [DecidableEq F] [Fintype ρ] {n : ℕ}
    (H : Matrix ρ (Fin n) F)
    (hdeg : ∀ v : Fin n, 2 ≤ (tannerGraph H).degree (.inl v))
    (μ : ℕ) (θ : ℝ) {x : Fin n → ℝ} (hx : ∀ i : Fin n, 0 ≤ x i) (βL : ℝ) :
    baseLPObj H μ θ x βL ≤ cycleLPObj (cycleVNSets H) θ μ x βL := by
  by_cases hΨ : (smallStoppingSets H μ).Nonempty
  · obtain ⟨O₀, hO₀, _⟩ :=
      exists_cycleVNSet_subset_of_mem_smallStoppingSets H hdeg μ hΨ.choose_spec
    have hC : (cycleVNSets H).Nonempty := ⟨O₀, hO₀⟩
    rw [baseLPObj_eq_of_nonempty H μ θ x βL hΨ, cycleLPObj_eq_of_nonempty _ θ μ x βL hC]
    refine max_le_max_right _ ?_
    have hΨ_eq : (Finset.univ : Finset ↥(smallStoppingSets H μ)).sup'
        (Finset.univ_nonempty_iff.mpr ⟨⟨_, hΨ.choose_spec⟩⟩)
        (fun k ↦ 1 - (stoppingSetMatrix H μ *ᵥ x) k) =
        (smallStoppingSets H μ).sup' hΨ (fun ψ ↦ 1 - ∑ i ∈ ψ, x i) := by
      simp_rw [stoppingSetMatrix_mulVec_apply]
      exact sup'_univ_subtype_eq (smallStoppingSets H μ) hΨ (fun ψ ↦ 1 - ∑ i ∈ ψ, x i)
    have hC_eq : (Finset.univ : Finset ↥(cycleVNSets H)).sup'
        (Finset.univ_nonempty_iff.mpr ⟨⟨_, hC.choose_spec⟩⟩)
        (fun k ↦ 1 - (cycleIncidenceMatrix (cycleVNSets H) *ᵥ x) k) =
        (cycleVNSets H).sup' hC (fun O ↦ 1 - ∑ i ∈ O, x i) := by
      simp_rw [cycleIncidenceMatrix_mulVec_apply]
      exact sup'_univ_subtype_eq (cycleVNSets H) hC (fun O ↦ 1 - ∑ i ∈ O, x i)
    rw [hΨ_eq, hC_eq]
    exact max_stoppingSet_le_max_cycle (smallStoppingSets H μ) hΨ (cycleVNSets H) hC
      (fun ψ hψ ↦ exists_cycleVNSet_subset_of_mem_smallStoppingSets H hdeg μ hψ) hx
  · rw [baseLPObj_def, dite_eq_right_iff.mpr fun h ↦ False.elim (hΨ h), cycleLPObj_def]
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl

/-- Pack `(x, β_l, t)` into `Fin n ⊕ Unit ⊕ Unit` for the modified cycle LP. -/
def cycleLPPack {n : ℕ} (x : Fin n → ℝ) (βL t : ℝ) : Fin n ⊕ Unit ⊕ Unit → ℝ :=
  Sum.elim x (Sum.elim (fun _ ↦ βL) (fun _ ↦ t))

theorem cycleLPPack_unpack {n : ℕ} (z : Fin n ⊕ Unit ⊕ Unit → ℝ) :
    cycleLPPack (fun i ↦ z (.inl i)) (z (.inr (.inl ()))) (z (.inr (.inr ()))) = z := by
  ext r; rcases r with i | (_ | _) <;> rfl

/-- Cost vector `(0, 0, 1)` selecting `t` in the modified cycle LP. -/
def cycleLPCost {n : ℕ} : Fin n ⊕ Unit ⊕ Unit → ℝ := Sum.elim 0 (Sum.elim 0 fun _ ↦ 1)

@[simp] theorem cycleLPCost_dotProduct {n : ℕ} (x : Fin n → ℝ) (βL t : ℝ) :
    cycleLPCost ⬝ᵥ cycleLPPack x βL t = t := by simp [dotProduct, cycleLPCost, cycleLPPack]

/-- Epigraph inequality matrix `A` for the modified cycle LP (`A *ᵥ z ≥ b`). -/
def cycleLPMatrix {n : ℕ} (L : Finset (Finset (Fin n))) (θ : ℝ) (μ : ℕ) :
    Matrix ((Fin n ⊕ Fin n) ⊕ (Unit ⊕ Unit ⊕ Unit) ⊕ (↥L ⊕ Unit))
      (Fin n ⊕ Unit ⊕ Unit) ℝ :=
  Matrix.of fun r c ↦ match r with
    | .inl (.inl i) => match c with
      | .inl j => if j = i then 1 else 0 | .inr (.inl ()) => -1 | .inr (.inr ()) => 0
    | .inl (.inr i) => match c with | .inl j => if j = i then -1 else 0 | .inr _ => 0
    | .inr (.inl (.inl ())) => match c with | .inr (.inl ()) => 1 | _ => 0
    | .inr (.inl (.inr (.inl ()))) => match c with | .inl _ => 1 | .inr _ => 0
    | .inr (.inl (.inr (.inr ()))) => match c with | .inl _ => -1 | .inr _ => 0
    | .inr (.inr (.inl k)) => match c with
      | .inl j => cycleIncidenceMatrix L k j | .inr (.inl ()) => 0 | .inr (.inr ()) => 1
    | .inr (.inr (.inr ())) => match c with
      | .inl _ => 0 | .inr (.inl ()) => θ * (μ : ℝ) | .inr (.inr ()) => 1

/-- Right-hand side vector `b` for the modified cycle LP (`A *ᵥ z ≥ b`). -/
def cycleLPRhs {n : ℕ} (L : Finset (Finset (Fin n))) (θ : ℝ) :
    (Fin n ⊕ Fin n) ⊕ (Unit ⊕ Unit ⊕ Unit) ⊕ (↥L ⊕ Unit) → ℝ
  | .inl (.inl _) => 0
  | .inl (.inr _) => -1
  | .inr (.inl (.inl ())) => 0
  | .inr (.inl (.inr (.inl ()))) => 1
  | .inr (.inl (.inr (.inr ()))) => -1
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr ())) => θ

private lemma cycleLPMatrix_mulVec_pack {n : ℕ} (L : Finset (Finset (Fin n))) (θ : ℝ) (μ : ℕ)
    (x : Fin n → ℝ) (βL t : ℝ) :
    (∀ i, (cycleLPMatrix L θ μ *ᵥ cycleLPPack x βL t) (.inl (.inl i)) = x i - βL) ∧
    (∀ i, (cycleLPMatrix L θ μ *ᵥ cycleLPPack x βL t) (.inl (.inr i)) = -x i) ∧
    ((cycleLPMatrix L θ μ *ᵥ cycleLPPack x βL t) (.inr (.inl (.inl ()))) = βL) ∧
    ((cycleLPMatrix L θ μ *ᵥ cycleLPPack x βL t) (.inr (.inl (.inr (.inl ())))) = ∑ i, x i) ∧
    ((cycleLPMatrix L θ μ *ᵥ cycleLPPack x βL t) (.inr (.inl (.inr (.inr ())))) = -∑ i, x i) ∧
    (∀ k, (cycleLPMatrix L θ μ *ᵥ cycleLPPack x βL t) (.inr (.inr (.inl k))) =
      (cycleIncidenceMatrix L *ᵥ x) k + t) ∧
    ((cycleLPMatrix L θ μ *ᵥ cycleLPPack x βL t) (.inr (.inr (.inr ()))) =
      θ * (μ : ℝ) * βL + t) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_, ?_, ?_, fun k ↦ ?_, ?_⟩ <;>
    simp [Matrix.mulVec, dotProduct, cycleLPMatrix, cycleLPPack, Fintype.sum_sum_type,
      Finset.sum_neg_distrib]
  ring

/-- Exact primal-feasibility equivalence for the modified cycle LP. -/
theorem cycleLP_isUnrestrictedIneqPrimalFeasible_iff {n : ℕ} (L : Finset (Finset (Fin n)))
    (θ : ℝ) (μ : ℕ) (x : Fin n → ℝ) (βL t : ℝ) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible (cycleLPMatrix L θ μ) (cycleLPRhs L θ)
        (cycleLPPack x βL t) ↔
      IsBaseSamplingStrategy x βL ∧ cycleLPObj L θ μ x βL ≤ t := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := cycleLPMatrix_mulVec_pack L θ μ x βL t
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, isBaseSamplingStrategy_iff,
    cycleLPObj_def]
  constructor
  · intro hfeas
    have hsum1 : 1 ≤ ∑ i, x i := by
      have hi := hfeas (.inr (.inl (.inr (.inl ())))); rw [h4, cycleLPRhs] at hi; exact hi
    have hsum2 : ∑ i, x i ≤ 1 := by
      have hi := hfeas (.inr (.inl (.inr (.inr ())))); rw [h5, cycleLPRhs] at hi; linarith
    have hstrong : θ * (1 - βL * (μ : ℝ)) ≤ t := by
      have hi := hfeas (.inr (.inr (.inr ()))); rw [h7, cycleLPRhs] at hi; linarith
    refine ⟨⟨fun i ↦ ⟨by have hi := hfeas (.inl (.inl i)); rw [h1, cycleLPRhs] at hi; linarith,
      by have hi := hfeas (.inl (.inr i)); rw [h2, cycleLPRhs] at hi; linarith⟩,
      by have hi := hfeas (.inr (.inl (.inl ()))); rw [h3, cycleLPRhs] at hi; exact hi,
      le_antisymm hsum2 hsum1⟩, ?_⟩
    split_ifs with hne
    · refine max_le (Finset.sup'_le _ _ fun k _ ↦ ?_) hstrong
      have hk := hfeas (.inr (.inr (.inl k))); rw [h6, cycleLPRhs] at hk; linarith
    · exact hstrong
  · rintro ⟨⟨hbounds, hβ, hsum⟩, hobj⟩ r
    have hstrong : θ * (1 - βL * (μ : ℝ)) ≤ t := by
      split_ifs at hobj
      · exact (le_max_right _ _).trans hobj
      · exact hobj
    rcases r with (i | i) | ((⟨⟩ | (⟨⟩ | ⟨⟩)) | (k | ⟨⟩))
    · rw [h1, cycleLPRhs]; linarith [(hbounds i).1]
    · rw [h2, cycleLPRhs]; linarith [(hbounds i).2]
    · rw [h3, cycleLPRhs]; exact hβ
    · rw [h4, cycleLPRhs]; exact hsum.ge
    · rw [h5, cycleLPRhs]; linarith
    · rw [h6, cycleLPRhs]
      have hne : L.Nonempty := ⟨k.1, k.2⟩; simp only [hne, ↓reduceDIte] at hobj
      have hk := (Finset.le_sup' (fun k' : ↥L ↦
        1 - (cycleIncidenceMatrix L *ᵥ x) k') (Finset.mem_univ k)).trans
        ((le_max_left _ _).trans hobj)
      linarith
    · rw [h7, cycleLPRhs]; linarith

private lemma cycleLP_feasible_and_bddBelow {n : ℕ} (hn : 0 < n) (L : Finset (Finset (Fin n)))
    (θ : ℝ) (μ : ℕ) :
    (∃ z, LinearProgramming.IsUnrestrictedIneqPrimalFeasible
        (cycleLPMatrix L θ μ) (cycleLPRhs L θ) z) ∧
      BddBelow ((cycleLPCost ⬝ᵥ ·) ''
        {z | LinearProgramming.IsUnrestrictedIneqPrimalFeasible
          (cycleLPMatrix L θ μ) (cycleLPRhs L θ) z}) := by
  let x₀ : Fin n → ℝ := fun _ ↦ (1 : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hx₀ : IsBaseSamplingStrategy x₀ 0 :=
    ⟨fun _ ↦ ⟨div_nonneg zero_le_one hn_pos.le,
      div_le_one_of_le₀ (by exact_mod_cast hn) hn_pos.le⟩, le_rfl, by simp [x₀, hn_pos.ne']⟩
  refine ⟨⟨cycleLPPack x₀ 0 (cycleLPObj L θ μ x₀ 0),
    (cycleLP_isUnrestrictedIneqPrimalFeasible_iff L θ μ x₀ 0 _).mpr ⟨hx₀, le_rfl⟩⟩,
    ⟨min θ (θ * (1 - (μ : ℝ))), ?_⟩⟩
  rintro _ ⟨z, hz, rfl⟩; rw [← cycleLPPack_unpack z] at hz ⊢
  obtain ⟨hxβ, hobj⟩ := (cycleLP_isUnrestrictedIneqPrimalFeasible_iff L θ μ _ _ _).mp hz
  have hstrong : θ * (1 - z (.inr (.inl ())) * (μ : ℝ)) ≤ cycleLPObj L θ μ
      (fun i ↦ z (.inl i)) (z (.inr (.inl ()))) := by
    rw [cycleLPObj_def]
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  have hβ_le := hxβ.beta_le_one hn; have hβ_ge := hxβ.nonneg_beta
  have hμ_ge : (0 : ℝ) ≤ (μ : ℝ) := Nat.cast_nonneg μ
  have hmin : min θ (θ * (1 - (μ : ℝ))) ≤ θ * (1 - z (.inr (.inl ())) * (μ : ℝ)) := by
    rcases le_total 0 θ with hθ | hθ
    · exact min_le_of_right_le (mul_le_mul_of_nonneg_left (by nlinarith) hθ)
    · refine min_le_of_left_le ?_
      have := mul_le_mul_of_nonpos_left (by nlinarith : 1 - z (.inr (.inl ())) * (μ : ℝ) ≤ 1) hθ
      linarith
  dsimp only; rw [cycleLPCost_dotProduct]; exact hmin.trans (hstrong.trans hobj)

/-- Existence and strong LP duality for the modified cycle LP. -/
theorem exists_cycleLP_optimal {n : ℕ} (hn : 0 < n) (L : Finset (Finset (Fin n)))
    (θ : ℝ) (μ : ℕ) :
    ∃ (x : Fin n → ℝ) (βL t : ℝ)
      (y : (Fin n ⊕ Fin n) ⊕ (Unit ⊕ Unit ⊕ Unit) ⊕ (↥L ⊕ Unit) → ℝ),
      IsBaseSamplingStrategy x βL ∧ t = cycleLPObj L θ μ x βL ∧
      (∀ x' βL', IsBaseSamplingStrategy x' βL' →
        cycleLPObj L θ μ x βL ≤ cycleLPObj L θ μ x' βL') ∧
      LinearProgramming.IsUnrestrictedIneqPrimalOptimal (cycleLPMatrix L θ μ)
        (cycleLPRhs L θ) cycleLPCost (cycleLPPack x βL t) ∧
      LinearProgramming.IsUnrestrictedIneqDualOptimal (cycleLPMatrix L θ μ)
        (cycleLPRhs L θ) cycleLPCost y ∧
      t = cycleLPRhs L θ ⬝ᵥ y := by
  obtain ⟨hfeas, hbdd⟩ := cycleLP_feasible_and_bddBelow hn L θ μ
  obtain ⟨z, y, hz_opt, hy_opt, hgap⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_bddBelow
      hfeas hbdd
  rw [← cycleLPPack_unpack z] at hz_opt hgap
  obtain ⟨hxβ, hobj_le⟩ := (cycleLP_isUnrestrictedIneqPrimalFeasible_iff L θ μ _ _ _).mp
    hz_opt.isUnrestrictedIneqPrimalFeasible
  have hle_obj :
      z (.inr (.inr ())) ≤ cycleLPObj L θ μ (fun i ↦ z (.inl i)) (z (.inr (.inl ()))) := by
    simpa [cycleLPCost_dotProduct] using hz_opt.le_dotProduct
      ((cycleLP_isUnrestrictedIneqPrimalFeasible_iff L θ μ _ _ _).mpr ⟨hxβ, le_rfl⟩)
  have ht_eq := le_antisymm hle_obj hobj_le
  rw [cycleLPCost_dotProduct] at hgap
  exact ⟨_, _, _, y, hxβ, ht_eq, fun x' βL' hxβ' ↦ by
    simpa [cycleLPCost_dotProduct, ← ht_eq] using hz_opt.le_dotProduct
      ((cycleLP_isUnrestrictedIneqPrimalFeasible_iff L θ μ x' βL' _).mpr ⟨hxβ', le_rfl⟩),
    hz_opt, hy_opt, hgap⟩

/-- Optimal value `LP-objective(L)` of the modified cycle LP. -/
noncomputable def lpObjectiveValue {n : ℕ} (L : Finset (Finset (Fin n))) (θ : ℝ) (μ : ℕ) : ℝ :=
  sInf ((cycleLPCost ⬝ᵥ ·) '' {z | LinearProgramming.IsUnrestrictedIneqPrimalFeasible
    (cycleLPMatrix L θ μ) (cycleLPRhs L θ) z})

theorem lpObjectiveValue_def {n : ℕ} (L : Finset (Finset (Fin n))) (θ : ℝ) (μ : ℕ) :
    lpObjectiveValue L θ μ = sInf ((cycleLPCost ⬝ᵥ ·) ''
      {z | LinearProgramming.IsUnrestrictedIneqPrimalFeasible
        (cycleLPMatrix L θ μ) (cycleLPRhs L θ) z}) := rfl

theorem lpObjectiveValue_eq_optimal {n : ℕ} (hn : 0 < n) (L : Finset (Finset (Fin n)))
    (θ : ℝ) (μ : ℕ) :
    ∃ x βL, IsBaseSamplingStrategy x βL ∧ lpObjectiveValue L θ μ = cycleLPObj L θ μ x βL ∧
      ∀ x' βL', IsBaseSamplingStrategy x' βL' →
        lpObjectiveValue L θ μ ≤ cycleLPObj L θ μ x' βL' := by
  obtain ⟨x, βL, t, _, hxβ, ht_eq, hmin, hz_opt, _, _⟩ := exists_cycleLP_optimal hn L θ μ
  have hsInf := hz_opt.dotProduct_eq_sInf
  rw [cycleLPCost_dotProduct, ← lpObjectiveValue_def] at hsInf
  refine ⟨x, βL, hxβ, hsInf.symm.trans ht_eq, fun x' βL' hxβ' ↦ ?_⟩
  rw [hsInf.symm, ht_eq]; exact hmin x' βL' hxβ'

theorem lpObjectiveValue_le {n : ℕ} (hn : 0 < n) (L : Finset (Finset (Fin n)))
    (θ : ℝ) (μ : ℕ) {x : Fin n → ℝ} {βL : ℝ} (hxβ : IsBaseSamplingStrategy x βL) :
    lpObjectiveValue L θ μ ≤ cycleLPObj L θ μ x βL := by
  obtain ⟨_, _, _, _, hmin⟩ := lpObjectiveValue_eq_optimal hn L θ μ; exact hmin x βL hxβ

theorem lpObjectiveValue_eq_dual_sSup {n : ℕ} (hn : 0 < n) (L : Finset (Finset (Fin n)))
    (θ : ℝ) (μ : ℕ) :
    lpObjectiveValue L θ μ = sSup ((cycleLPRhs L θ ⬝ᵥ ·) ''
      {y | LinearProgramming.IsUnrestrictedIneqDualFeasible
        (cycleLPMatrix L θ μ) cycleLPCost y}) := by
  obtain ⟨hfeas, hbdd⟩ := cycleLP_feasible_and_bddBelow hn L θ μ
  exact LinearProgramming.sInf_unrestrictedIneqPrimalObj_eq_sSup_unrestrictedIneqDualObj_of_bddBelow
    hfeas hbdd

theorem optimal_baseLPObj_le_lpObjectiveValue_cycleVNSets {ρ F : Type*} [Zero F] [DecidableEq F]
    [Fintype ρ] {n : ℕ} (hn : 0 < n) (H : Matrix ρ (Fin n) F)
    (hdeg : ∀ v : Fin n, 2 ≤ (tannerGraph H).degree (.inl v))
    (μ : ℕ) (θ : ℝ) :
    ∃ x_b β_b, IsBaseSamplingStrategy x_b β_b ∧
      baseLPObj H μ θ x_b β_b ≤ lpObjectiveValue (cycleVNSets H) θ μ := by
  obtain ⟨x_b, β_b, _, _, hxb_feas, _, hxb_min, _, _, _⟩ := exists_baseLP_optimal hn H μ θ
  obtain ⟨x_c, β_c, hxc_feas, hxc_eq, _⟩ := lpObjectiveValue_eq_optimal hn (cycleVNSets H) θ μ
  refine ⟨x_b, β_b, hxb_feas, ?_⟩; rw [hxc_eq]
  exact (hxb_min x_c β_c hxc_feas).trans
    (baseLPObj_le_cycleLPObj H hdeg μ θ hxc_feas.to_isBaseSamplingDist.nonneg β_c)

end CycleLP

/-! ### 3. Minimum-Cycle PEG (MC-PEG) and LP-Constrained PEG (LC-PEG) -/

section LCPEG

/-- Subset `K_mincycles` of check nodes in `K` minimizing the number of newly created `g`-cycles
when connected to `v`. -/
noncomputable def minNewCyclesCNs {m n : ℕ} (G : BipartiteTannerGraph m n)
    (v : Fin n) (g : ℕ) (K : Finset (Fin m)) : Finset (Fin m) :=
  if hK : K.Nonempty then
    let minC := K.inf' hK fun c ↦ (newCycles G v c g).card
    K.filter fun c ↦ (newCycles G v c g).card = minC
  else ∅

theorem minNewCyclesCNs_def {m n : ℕ} (G : BipartiteTannerGraph m n)
    (v : Fin n) (g : ℕ) (K : Finset (Fin m)) :
    minNewCyclesCNs G v g K = if hK : K.Nonempty then
      let minC := K.inf' hK fun c ↦ (newCycles G v c g).card
      K.filter fun c ↦ (newCycles G v c g).card = minC else ∅ := rfl

theorem minNewCyclesCNs_subset {m n : ℕ} (G : BipartiteTannerGraph m n)
    (v : Fin n) (g : ℕ) (K : Finset (Fin m)) :
    minNewCyclesCNs G v g K ⊆ K := by
  rw [minNewCyclesCNs_def]; split_ifs
  · exact Finset.filter_subset _ _
  · exact Finset.empty_subset _

theorem minNewCyclesCNs_nonempty {m n : ℕ} (G : BipartiteTannerGraph m n)
    (v : Fin n) (g : ℕ) {K : Finset (Fin m)} (hK : K.Nonempty) :
    (minNewCyclesCNs G v g K).Nonempty := by
  simp only [minNewCyclesCNs_def, hK, ↓reduceDIte]
  obtain ⟨c₀, hc₀K, hc₀min⟩ := Finset.exists_min_image K (fun c ↦ (newCycles G v c g).card) hK
  exact ⟨c₀, Finset.mem_filter.mpr ⟨hc₀K, le_antisymm
    ((Finset.le_inf'_iff hK (fun c ↦ (newCycles G v c g).card)).mpr fun c hc ↦ hc₀min c hc)
    (Finset.inf'_le (fun c ↦ (newCycles G v c g).card) hc₀K)⟩⟩

theorem card_newCycles_le_of_mem_minNewCyclesCNs {m n : ℕ} (G : BipartiteTannerGraph m n)
    (v : Fin n) (g : ℕ) {K : Finset (Fin m)} {c c' : Fin m}
    (hc : c ∈ minNewCyclesCNs G v g K) (hc' : c' ∈ K) :
    (newCycles G v c g).card ≤ (newCycles G v c' g).card := by
  have hK : K.Nonempty := ⟨c', hc'⟩
  simp only [minNewCyclesCNs_def, hK, ↓reduceDIte, Finset.mem_filter] at hc
  exact hc.2.le.trans (Finset.inf'_le (fun c'' ↦ (newCycles G v c'' g).card) hc')

/-- Extrinsic message degree (EMD) of a cycle edge set `E` in `G`. -/
noncomputable def cycleEMD {m n : ℕ} (G : BipartiteTannerGraph m n)
    (E : Finset (Sym2 (Fin n ⊕ Fin m))) : ℕ :=
  extrinsicMessageDegree (tannerMatrix G) (cycleVNs E)

theorem cycleEMD_def {m n : ℕ} (G : BipartiteTannerGraph m n)
    (E : Finset (Sym2 (Fin n ⊕ Fin m))) :
    cycleEMD G E = extrinsicMessageDegree (tannerMatrix G) (cycleVNs E) := rfl

theorem cycleEMD_eq_zero_iff_isStoppingSet {m n : ℕ} (G : BipartiteTannerGraph m n)
    {g : ℕ} {E : Finset (Sym2 (Fin n ⊕ Fin m))}
    (hE : E ∈ cyclesOfLength (tannerMatrix G) g) :
    cycleEMD G E = 0 ↔ IsStoppingSet (tannerMatrix G) (cycleVNs E) := by
  rw [cycleEMD_def, isStoppingSet_iff_nonempty_and_emd_eq_zero,
    and_iff_right (cycleVNs_nonempty_of_mem_cyclesOfLength hE)]

/-- Check-node selection rule of MC-PEG for variable node `v`. -/
noncomputable def mcPegSelectCN {m n : ℕ} (hm : 0 < m) (gMax : ℕ)
    (G : BipartiteTannerGraph m n) (v : Fin n) : Fin m :=
  let cand := pegCandidates G v
  let Kmin := minDegCNs G cand.1
  have hKmin : Kmin.Nonempty := minDegCNs_nonempty G (pegCandidates_nonempty hm G v)
  match cand.2 with
  | none => pegSelectMinDeg hm G v
  | some g =>
    if gMax ≤ g then pegSelectMinDeg hm G v
    else argminFinset (minNewCyclesCNs G v g Kmin)
      (minNewCyclesCNs_nonempty G v g hKmin) (cnDeg G)

private lemma mcPegSelectCN_mem_candidates {m n : ℕ} (hm : 0 < m) (gMax : ℕ)
    (G : BipartiteTannerGraph m n) (v : Fin n) :
    mcPegSelectCN hm gMax G v ∈ (pegCandidates G v).1 := by
  rcases h : (pegCandidates G v).2 with _ | g
  · simp only [mcPegSelectCN, h]; exact pegSelectMinDeg_mem_candidates hm G v
  · simp only [mcPegSelectCN, h]; by_cases hg : gMax ≤ g
    · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hg)]
      exact pegSelectMinDeg_mem_candidates hm G v
    · rw [ite_eq_right_iff.mpr fun hy ↦ False.elim (hg hy)]
      exact minDegCNs_subset G _
        (minNewCyclesCNs_subset G _ _ _ (argminFinset_mem _ _ (cnDeg G)))

/-- Single edge-addition step of MC-PEG for variable node `v`. -/
noncomputable def mcPegStep {m n : ℕ} (gMax : ℕ)
    (G : BipartiteTannerGraph m n) (v : Fin n) : BipartiteTannerGraph m n :=
  if hm : 0 < m then addEdge G (mcPegSelectCN hm gMax G v) v else G

/-- Inner `d_v`-edge loop of MC-PEG for variable node `v`. -/
noncomputable def mcPegInnerLoop {m n : ℕ} (d_v gMax : ℕ)
    (G : BipartiteTannerGraph m n) (v : Fin n) : BipartiteTannerGraph m n :=
  (fun G' ↦ mcPegStep gMax G' v)^[d_v] G

/-- Minimum-Cycle PEG (`MC-PEG`) Tanner-graph construction. -/
noncomputable def mcPegBuild (n m d_v gMax : ℕ) : BipartiteTannerGraph m n :=
  (List.finRange n).foldl (mcPegInnerLoop d_v gMax) (emptyTannerGraph m n)

/-- When `d_v ≤ m`, every variable node `v : Fin n` in `mcPegBuild n m d_v gMax` has exact degree
`d_v`. -/
theorem mcPegBuild_vnDeg {n m d_v gMax : ℕ} (hd : d_v ≤ m) (v : Fin n) :
    vnDeg (mcPegBuild n m d_v gMax) v = d_v := by
  refine finRange_foldl_vnDeg id (emptyTannerGraph m n) rfl (mcPegStep gMax)
    (fun G u hlt ↦ ?_) hd v
  have hm : 0 < m := by omega
  simpa [mcPegStep, hm] using vnDeg_addEdge_of_not_adj G
    (pegCandidates_not_adj G u hlt (mcPegSelectCN_mem_candidates hm gMax G u))

/-- Check-node selection rule of LC-PEG for variable node `v`. -/
noncomputable def lcPegSelectCN {m n : ℕ} (hm : 0 < m) (gMax : ℕ)
    (θ_hat : ℝ) (μ_hat : ℕ) (G : BipartiteTannerGraph m n)
    (L : Finset (Finset (Fin n))) (v : Fin n) : Fin m :=
  let cand := pegCandidates G v
  let Kmin := minDegCNs G cand.1
  have hKmin : Kmin.Nonempty := minDegCNs_nonempty G (pegCandidates_nonempty hm G v)
  match cand.2 with
  | none => pegSelectMinDeg hm G v
  | some g =>
    if gMax ≤ g then pegSelectMinDeg hm G v
    else argminFinset (minNewCyclesCNs G v g Kmin)
      (minNewCyclesCNs_nonempty G v g hKmin) fun c ↦
        lpObjectiveValue (L ∪ (newCycles G v c g).image cycleVNs) θ_hat μ_hat

private lemma lcPegSelectCN_mem_candidates {m n : ℕ} (hm : 0 < m) (gMax : ℕ)
    (θ_hat : ℝ) (μ_hat : ℕ) (G : BipartiteTannerGraph m n)
    (L : Finset (Finset (Fin n))) (v : Fin n) :
    lcPegSelectCN hm gMax θ_hat μ_hat G L v ∈ (pegCandidates G v).1 := by
  rcases h : (pegCandidates G v).2 with _ | g
  · simp only [lcPegSelectCN, h]; exact pegSelectMinDeg_mem_candidates hm G v
  · simp only [lcPegSelectCN, h]; by_cases hg : gMax ≤ g
    · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hg)]
      exact pegSelectMinDeg_mem_candidates hm G v
    · rw [ite_eq_right_iff.mpr fun hy ↦ False.elim (hg hy)]
      exact minDegCNs_subset G _ (minNewCyclesCNs_subset G _ _ _ (argminFinset_mem _ _ fun c ↦
        lpObjectiveValue (L ∪ (newCycles G v c g).image cycleVNs) θ_hat μ_hat))

/-- Single edge-addition step of LC-PEG updating both the Tanner graph `G` and the maintained
finset `L` of bad cycles (`EMD ≤ T_th`). -/
noncomputable def lcPegStep {m n : ℕ} (gMax T_th : ℕ) (θ_hat : ℝ) (μ_hat : ℕ)
    (state : BipartiteTannerGraph m n × Finset (Finset (Fin n))) (v : Fin n) :
    BipartiteTannerGraph m n × Finset (Finset (Fin n)) :=
  if hm : 0 < m then
    let cSel := lcPegSelectCN hm gMax θ_hat μ_hat state.1 state.2 v
    let G' := addEdge state.1 cSel v
    let L' := match (pegCandidates state.1 v).2 with
      | none => state.2
      | some g =>
        if gMax ≤ g then state.2
        else
          let badNew := @Finset.filter _ (fun E ↦ cycleEMD G' E ≤ T_th)
            (Classical.decPred _) (newCycles state.1 v cSel g)
          state.2 ∪ badNew.image cycleVNs
    (G', L')
  else state

/-- Inner `d_v`-edge loop of LC-PEG for variable node `v`. -/
noncomputable def lcPegInnerLoop {m n : ℕ} (d_v gMax T_th : ℕ) (θ_hat : ℝ) (μ_hat : ℕ)
    (state : BipartiteTannerGraph m n × Finset (Finset (Fin n))) (v : Fin n) :
    BipartiteTannerGraph m n × Finset (Finset (Fin n)) :=
  (fun st ↦ lcPegStep gMax T_th θ_hat μ_hat st v)^[d_v] state

/-- Linear-programming-Constrained PEG (`LC-PEG`) Tanner-graph construction with `n` variable
nodes, `m` check nodes, target variable degree `d_v`, cycle-length bound `gMax`, EMD threshold
`T_th`, trade-off parameter `θ_hat`, and stopping-set threshold `μ_hat`. -/
noncomputable def lcPegBuild (n m d_v gMax T_th : ℕ) (θ_hat : ℝ) (μ_hat : ℕ) :
    BipartiteTannerGraph m n :=
  ((List.finRange n).foldl (lcPegInnerLoop d_v gMax T_th θ_hat μ_hat)
    (emptyTannerGraph m n, ∅)).1

/-- When `d_v ≤ m`, every variable node `v : Fin n` in `lcPegBuild n m d_v gMax T_th θ_hat μ_hat`
has exact degree `d_v`. -/
theorem lcPegBuild_vnDeg {n m d_v gMax T_th : ℕ} {θ_hat : ℝ} {μ_hat : ℕ}
    (hd : d_v ≤ m) (v : Fin n) :
    vnDeg (lcPegBuild n m d_v gMax T_th θ_hat μ_hat) v = d_v := by
  refine finRange_foldl_vnDeg Prod.fst (emptyTannerGraph m n, ∅) rfl
    (lcPegStep gMax T_th θ_hat μ_hat) (fun st u hlt ↦ ?_) hd v
  have hm : 0 < m := by omega
  simpa [lcPegStep, hm] using vnDeg_addEdge_of_not_adj st.1
    (pegCandidates_not_adj st.1 u hlt
      (lcPegSelectCN_mem_candidates hm gMax θ_hat μ_hat st.1 st.2 u))

theorem lcPegBuild_tannerGraph_isBipartite (n m d_v gMax T_th : ℕ) (θ_hat : ℝ) (μ_hat : ℕ) :
    (tannerGraph (tannerMatrix (lcPegBuild n m d_v gMax T_th θ_hat μ_hat))).IsBipartite :=
  tannerGraph_isBipartite _

theorem lcPegBuild_tannerGraph_vnDegree {n m d_v gMax T_th : ℕ} {θ_hat : ℝ} {μ_hat : ℕ}
    (hd : d_v ≤ m) (v : Fin n) :
    (tannerGraph (tannerMatrix (lcPegBuild n m d_v gMax T_th θ_hat μ_hat))).degree
      (.inl v) = d_v := by
  rw [tannerGraph_degree_inl_eq_vnDeg, lcPegBuild_vnDeg hd v]

end LCPEG

/-! ### 4. Concrete Benchmark Witnesses -/

section Witnesses

private lemma exists_stoppingSet_pair_of_vnDeg_two_four_three (G : BipartiteTannerGraph 3 4)
    (hdeg : ∀ v : Fin 4, vnDeg G v = 2) :
    ∃ v₁ v₂ : Fin 4, v₁ ≠ v₂ ∧
      IsStoppingSet (tannerMatrix G) {v₁, v₂} ∧
      {v₁, v₂} ∈ smallStoppingSets (tannerMatrix G) 3 := by
  let nbrs : Fin 4 → Finset (Fin 3) := fun v ↦ Finset.univ.filter fun c : Fin 3 ↦ G c v = true
  let P2 : Finset (Finset (Fin 3)) := (Finset.univ : Finset (Fin 3)).powersetCard 2
  have hmaps : ∀ v ∈ (Finset.univ : Finset (Fin 4)), nbrs v ∈ P2 := fun v _ ↦ by
    rw [Finset.mem_powersetCard, ← vnDeg_def]; exact ⟨Finset.subset_univ _, hdeg v⟩
  obtain ⟨v₁, _, v₂, _, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp [P2, Finset.card_powersetCard] : P2.card < (Finset.univ : Finset (Fin 4)).card) hmaps
  have hstop : IsStoppingSet (tannerMatrix G) {v₁, v₂} := by
    rw [isStoppingSet_iff_forall_ne_one]
    refine ⟨⟨v₁, Finset.mem_insert_self _ _⟩, fun c hc1 ↦ ?_⟩
    rw [vnDegreeIn_def] at hc1
    obtain ⟨v, hv_filt⟩ := Finset.card_pos.mp
      (by omega : 0 < (({v₁, v₂} : Finset (Fin 4)).filter fun v ↦ tannerMatrix G c v ≠ 0).card)
    rw [Finset.mem_filter, tannerMatrix_ne_zero_iff] at hv_filt
    have hc_nbr : c ∈ nbrs v := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hv_filt.2⟩
    have hc1_v1 : G c v₁ = true := by
      rcases Finset.mem_insert.mp hv_filt.1 with rfl | hv2
      · exact hv_filt.2
      · rw [Finset.mem_singleton] at hv2; subst hv2
        exact (Finset.mem_filter.mp (heq.symm ▸ hc_nbr : c ∈ nbrs v₁)).2
    have hc1_v2 : G c v₂ = true :=
      (Finset.mem_filter.mp (heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc1_v1⟩ :
        c ∈ nbrs v₂)).2
    have hfilt_eq : ({v₁, v₂} : Finset (Fin 4)).filter (fun v ↦ tannerMatrix G c v ≠ 0) =
        {v₁, v₂} := by
      ext u; simp only [Finset.mem_filter, tannerMatrix_ne_zero_iff, and_iff_left_iff_imp]
      intro hu; rcases Finset.mem_insert.mp hu with rfl | hu2
      · exact hc1_v1
      · rw [Finset.mem_singleton] at hu2; subst hu2; exact hc1_v2
    rw [hfilt_eq, Finset.card_pair hne] at hc1; omega
  exact ⟨v₁, v₂, hne, hstop,
    (mem_smallStoppingSets_iff _ 3 _).mpr ⟨hstop, by rw [Finset.card_pair hne]; omega⟩⟩

private lemma exists_witness_of_vnDeg_two_four_three (G : BipartiteTannerGraph 3 4)
    (hdeg : ∀ v : Fin 4, vnDeg G v = 2) :
    (tannerGraph (tannerMatrix G)).IsBipartite ∧
    (smallStoppingSets (tannerMatrix G) 3).Nonempty ∧
    (cycleVNSets (tannerMatrix G)).Nonempty ∧
    ∃ (x : Fin 4 → ℝ) (βL t : ℝ),
      IsBaseSamplingStrategy x βL ∧
      t = cycleLPObj (cycleVNSets (tannerMatrix G)) 1 3 x βL ∧
      baseLPObj (tannerMatrix G) 3 1 x βL ≤ t := by
  have hdeg_graph : ∀ v : Fin 4, 2 ≤ (tannerGraph (tannerMatrix G)).degree (.inl v) :=
    fun v ↦ by rw [tannerGraph_degree_inl_eq_vnDeg, hdeg v]
  obtain ⟨v₁, v₂, _, _, hmem_ss⟩ := exists_stoppingSet_pair_of_vnDeg_two_four_three G hdeg
  obtain ⟨O, hO_mem, _⟩ := exists_cycleVNSet_subset_of_mem_smallStoppingSets _ hdeg_graph 3 hmem_ss
  obtain ⟨x, βL, t, _, hxβ, ht_eq, _, _, _, _⟩ :=
    exists_cycleLP_optimal (by omega) (cycleVNSets (tannerMatrix G)) 1 3
  refine ⟨tannerGraph_isBipartite _, ⟨_, hmem_ss⟩, ⟨O, hO_mem⟩,
    x, βL, t, hxβ, ht_eq, ?_⟩
  rw [ht_eq]
  exact baseLPObj_le_cycleLPObj (tannerMatrix G) hdeg_graph 3 1
    hxβ.to_isBaseSamplingDist.nonneg βL

/-- Concrete instantiation of `ecPegBuild` on `(n = 4, m = 3, d_v = 2, gMax = 8)`. -/
theorem exists_ecPegBuild_4x3_witness :
    let G := ecPegBuild 4 3 2 8
    (∀ v : Fin 4, vnDeg G v = 2) ∧
    (tannerGraph (tannerMatrix G)).IsBipartite ∧
    (smallStoppingSets (tannerMatrix G) 3).Nonempty ∧
    (cycleVNSets (tannerMatrix G)).Nonempty ∧
    ∃ (x : Fin 4 → ℝ) (βL t : ℝ),
      IsBaseSamplingStrategy x βL ∧
      t = cycleLPObj (cycleVNSets (tannerMatrix G)) 1 3 x βL ∧
      baseLPObj (tannerMatrix G) 3 1 x βL ≤ t :=
  ⟨ecPegBuild_vnDeg (by omega),
    exists_witness_of_vnDeg_two_four_three _ (ecPegBuild_vnDeg (by omega))⟩

/-- Concrete instantiation of `lcPegBuild` on `(n = 4, m = 3, d_v = 2, gMax = 8)`. -/
theorem exists_lcPegBuild_4x3_witness :
    let G := lcPegBuild 4 3 2 8 1 1 3
    (∀ v : Fin 4, vnDeg G v = 2) ∧
    (tannerGraph (tannerMatrix G)).IsBipartite ∧
    (smallStoppingSets (tannerMatrix G) 3).Nonempty ∧
    (cycleVNSets (tannerMatrix G)).Nonempty ∧
    ∃ (x : Fin 4 → ℝ) (βL t : ℝ),
      IsBaseSamplingStrategy x βL ∧
      t = cycleLPObj (cycleVNSets (tannerMatrix G)) 1 3 x βL ∧
      baseLPObj (tannerMatrix G) 3 1 x βL ≤ t :=
  ⟨lcPegBuild_vnDeg (by omega),
    exists_witness_of_vnDeg_two_four_three _ (lcPegBuild_vnDeg (by omega))⟩

/-- Concrete regular `d_v = 3` instantiation of `ecPegBuild` and `lcPegBuild` on
`(n = 6, m = 4, d_v = 3, gMax = 8)`. -/
theorem exists_regular_dv3_witness :
    let G_ec := ecPegBuild 6 4 3 8
    let G_lc := lcPegBuild 6 4 3 8 2 1 4
    (∀ v : Fin 6, vnDeg G_ec v = 3) ∧
    (∀ v : Fin 6, vnDeg G_lc v = 3) ∧
    (cycleVNSets (tannerMatrix G_ec)).Nonempty ∧
    (cycleVNSets (tannerMatrix G_lc)).Nonempty := by
  intro G_ec G_lc
  have hdeg_ec : ∀ v : Fin 6, vnDeg G_ec v = 3 := ecPegBuild_vnDeg (by omega)
  have hdeg_lc : ∀ v : Fin 6, vnDeg G_lc v = 3 := lcPegBuild_vnDeg (by omega)
  obtain ⟨S_ec, hS_ec⟩ := exists_isStoppingSet_of_card_lt (tannerMatrix G_ec)
    (by simp [Fintype.card_fin])
  obtain ⟨S_lc, hS_lc⟩ := exists_isStoppingSet_of_card_lt (tannerMatrix G_lc)
    (by simp [Fintype.card_fin])
  obtain ⟨O_ec, hO_ec, _⟩ := exists_cycleVNSet_subset_of_isStoppingSet (tannerMatrix G_ec)
    (fun v ↦ by rw [tannerGraph_degree_inl_eq_vnDeg, hdeg_ec v]; omega) hS_ec
  obtain ⟨O_lc, hO_lc, _⟩ := exists_cycleVNSet_subset_of_isStoppingSet (tannerMatrix G_lc)
    (fun v ↦ by rw [tannerGraph_degree_inl_eq_vnDeg, hdeg_lc v]; omega) hS_lc
  exact ⟨hdeg_ec, hdeg_lc, ⟨O_ec, hO_ec⟩, ⟨O_lc, hO_lc⟩⟩

end Witnesses

end Papers.arxiv_2108_13332
