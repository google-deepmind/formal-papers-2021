module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donniell E. Fishkind, Felix Parker,
   Hamilton Sawczuk, Lingyao Meng, Eric Bridgeford, Avanti Athreya, Carey E. Priebe, Vince
   Lyzinski, "The Phantom Alignment Strength Conjecture: Practical use of graph matching
   alignment strength to indicate a meaningful graph match", arXiv:2103.00624v2,
   https://arxiv.org/abs/2103.00624, DOI: https://doi.org/10.1007/s41109-021-00398-z. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Correlated Bernoulli Random Graphs

This module formalizes the correlated Bernoulli random graph model, its parameter functions, and
hierarchical `[0, 1]`-valued parameter mixtures on finite vertex sets `V` (under standard Lean
axioms):

1. **Model parameter functions**: `bernoulliMean`, `bernoulliVar`, `heterogeneityCorr`,
   `totalCorr`, and `graphTotalCorr`, with `[0, 1]` bounds, extremal characterizations at
   $\varrho_h = 0$ and $\varrho_h = 1$, and the unconditional off-diagonal edge-variance identity.
2. **Correlated Bernoulli random graph distribution**: `correlatedEdgeProb`,
   `correlatedBernoulliWeight`, `correlatedBernoulliMeasure`, mutual independence of off-diagonal
   edge-indicator pairs, `IsCorrelatedBernoulliPair` with Pearson correlation $\varrho_e$ and law
   uniqueness `isCorrelatedBernoulliPair_iff_map_eq`, marginals, $\varrho_e = 0$ product
   factorization, and almost-sure isomorphism at $\varrho_h = 1$.
3. **Hierarchical `[0, 1]`-distribution moments and mixtures**: `unitDistMean`, `unitDistVar`,
   `unitDistHeterogeneityCorr`, the unconditional second-moment identity, and
   `hierarchicalCorrelatedBernoulliMeasure`.

## Main declarations

- `Papers.«arxiv-2103.00624».bernoulliMean`, `Papers.«arxiv-2103.00624».bernoulliVar`,
  `Papers.«arxiv-2103.00624».heterogeneityCorr`, `Papers.«arxiv-2103.00624».totalCorr`,
  `Papers.«arxiv-2103.00624».graphTotalCorr`, `Papers.«arxiv-2103.00624».heterogeneityCorr_mem_Icc`,
  `Papers.«arxiv-2103.00624».heterogeneityCorr_eq_zero_iff`,
  `Papers.«arxiv-2103.00624».heterogeneityCorr_eq_one_iff`,
  `Papers.«arxiv-2103.00624».graphTotalCorr_const`,
  `Papers.«arxiv-2103.00624».sum_mul_one_sub_eq_choose_two_mul_one_sub_heterogeneityCorr`.
- `Papers.«arxiv-2103.00624».correlatedEdgeProb`,
  `Papers.«arxiv-2103.00624».correlatedBernoulliWeight`,
  `Papers.«arxiv-2103.00624».correlatedBernoulliMeasure`,
  `Papers.«arxiv-2103.00624».correlatedBernoulliMeasure_real_edgePair`,
  `Papers.«arxiv-2103.00624».iIndepFun_edgePair_correlatedBernoulliMeasure`,
  `Papers.«arxiv-2103.00624».IsCorrelatedBernoulliPair`,
  `Papers.«arxiv-2103.00624».pearsonCorr_edge_of_isCorrelatedBernoulliPair`,
  `Papers.«arxiv-2103.00624».isCorrelatedBernoulliPair_iff_map_eq`,
  `Papers.«arxiv-2103.00624».isCorrelatedBernoulliPair_fst_snd`,
  `Papers.«arxiv-2103.00624».map_fst_correlatedBernoulliMeasure`,
  `Papers.«arxiv-2103.00624».map_snd_correlatedBernoulliMeasure`,
  `Papers.«arxiv-2103.00624».correlatedBernoulliMeasure_zero_right`,
  `Papers.«arxiv-2103.00624».ae_nonempty_iso_of_heterogeneityCorr_eq_one`,
  `Papers.«arxiv-2103.00624».IsCorrelatedBernoulliPair.ae_eq_of_heterogeneityCorr_eq_one`,
  `Papers.«arxiv-2103.00624».IsCorrelatedBernoulliPair.ae_nonempty_iso_of_heterogeneityCorr_eq_one`.
- `Papers.«arxiv-2103.00624».unitDistMean`, `Papers.«arxiv-2103.00624».unitDistVar`,
  `Papers.«arxiv-2103.00624».unitDistHeterogeneityCorr`, `Papers.«arxiv-2103.00624».unitDistVar_eq`,
  `Papers.«arxiv-2103.00624».unitDistMean_sub_integral_sq`,
  `Papers.«arxiv-2103.00624».hierarchicalCorrelatedBernoulliMeasure`,
  `Papers.«arxiv-2103.00624».measurable_correlatedBernoulliMeasure`.

## Source correspondence

- `\label{sec:cbrg}`: `Papers.«arxiv-2103.00624».bernoulliMean`,
  `Papers.«arxiv-2103.00624».bernoulliVar`, `Papers.«arxiv-2103.00624».heterogeneityCorr`,
  `Papers.«arxiv-2103.00624».totalCorr`, `Papers.«arxiv-2103.00624».graphTotalCorr`,
  `Papers.«arxiv-2103.00624».correlatedEdgeProb`,
  `Papers.«arxiv-2103.00624».correlatedBernoulliMeasure`,
  `Papers.«arxiv-2103.00624».IsCorrelatedBernoulliPair`,
  `Papers.«arxiv-2103.00624».isCorrelatedBernoulliPair_iff_map_eq`,
  `Papers.«arxiv-2103.00624».ae_nonempty_iso_of_heterogeneityCorr_eq_one`,
  `Papers.«arxiv-2103.00624».IsCorrelatedBernoulliPair.ae_eq_of_heterogeneityCorr_eq_one`,
  `Papers.«arxiv-2103.00624».IsCorrelatedBernoulliPair.ae_nonempty_iso_of_heterogeneityCorr_eq_one`,
  `Papers.«arxiv-2103.00624».unitDistMean`, `Papers.«arxiv-2103.00624».unitDistVar`,
  `Papers.«arxiv-2103.00624».unitDistHeterogeneityCorr`,
  `Papers.«arxiv-2103.00624».hierarchicalCorrelatedBernoulliMeasure`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_00624

open MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory SimpleGraph

private lemma sum_bool_prod (f : Bool × Bool → ℝ) :
    (∑ b : Bool × Bool, f b) = (f (true, true) + f (true, false)) +
      (f (false, true) + f (false, false)) := by
  rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool]

private lemma measure_ext_singleton {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] {μ ν : Measure α} (h : ∀ x : α, μ {x} = ν {x}) : μ = ν := by
  ext A
  have hfin : A.Finite := Set.toFinite A
  rw [(Set.Finite.coe_toFinset hfin).symm, ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun x _ ↦ h x

private lemma measure_ext_real_singleton {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x : α, μ.real {x} = ν.real {x}) : μ = ν :=
  measure_ext_singleton fun x ↦ by rw [← ofReal_measureReal, h x, ofReal_measureReal]

private lemma measureReal_eq_sum_indicator_singleton {α : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (A : Set α) :
    μ.real A = ∑ x : α, A.indicator (fun x ↦ μ.real {x}) x := by
  rw [← integral_indicator_one (Set.toFinite A).measurableSet,
    integral_fintype (f := _) Integrable.of_finite]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx]

private lemma exists_nonDiag_edge_diff {V : Type*} {G₁ G₂ : SimpleGraph V} (hne : G₁ ≠ G₂) :
    ∃ e : Sym2 V, ¬ e.IsDiag ∧
      ((e ∈ G₁.edgeSet ∧ e ∉ G₂.edgeSet) ∨ (e ∉ G₁.edgeSet ∧ e ∈ G₂.edgeSet)) := by
  have hne_edge : G₁.edgeSet ≠ G₂.edgeSet := fun h ↦ hne (edgeSet_inj.mp h)
  have hex : ∃ e, (e ∈ G₁.edgeSet ∧ e ∉ G₂.edgeSet) ∨ (e ∉ G₁.edgeSet ∧ e ∈ G₂.edgeSet) := by
    by_contra hall; apply hne_edge; ext e; by_contra hiff; exact hall ⟨e, by tauto⟩
  obtain ⟨e, hdiff⟩ := hex
  refine ⟨e, ?_, hdiff⟩
  rcases hdiff with ⟨hm, _⟩ | ⟨_, hm⟩
  · exact G₁.not_isDiag_of_mem_edgeSet hm
  · exact G₂.not_isDiag_of_mem_edgeSet hm

/-! ### 1. Model parameter functions -/

section TotalCorr

/-- Total correlation $\varrho_T = 1 - (1 - \varrho_h)(1 - \varrho_e)$. -/
def totalCorr (ρh ρe : ℝ) : ℝ := 1 - (1 - ρh) * (1 - ρe)

theorem totalCorr_def (ρh ρe : ℝ) : totalCorr ρh ρe = 1 - (1 - ρh) * (1 - ρe) := rfl

@[simp]
theorem one_sub_totalCorr (ρh ρe : ℝ) : 1 - totalCorr ρh ρe = (1 - ρh) * (1 - ρe) := by
  rw [totalCorr_def]; ring

/-- Symmetry of `totalCorr` in heterogeneity correlation and edge correlation. -/
theorem totalCorr_comm (ρh ρe : ℝ) : totalCorr ρh ρe = totalCorr ρe ρh := by
  rw [totalCorr_def, totalCorr_def]; ring

/-- If $\varrho_h, \varrho_e \in [0, 1]$, then `totalCorr ρh ρe ∈ [0, 1]`. -/
theorem totalCorr_mem_Icc {ρh ρe : ℝ} (hρh : ρh ∈ Set.Icc 0 1) (hρe : ρe ∈ Set.Icc 0 1) :
    totalCorr ρh ρe ∈ Set.Icc 0 1 := by
  rw [totalCorr_def]
  have hle : (1 - ρh) * (1 - ρe) ≤ 1 * 1 :=
    mul_le_mul (by linarith [hρh.1]) (by linarith [hρe.1]) (by linarith [hρe.2]) zero_le_one
  have hge : 0 ≤ (1 - ρh) * (1 - ρe) := mul_nonneg (by linarith [hρh.2]) (by linarith [hρe.2])
  exact ⟨by linarith, by linarith⟩

end TotalCorr

section Parameters

variable {V : Type*} [Fintype V]

private lemma nonDiagSym2Finset_congr (d₁ d₂ : DecidableEq V) :
    @nonDiagSym2Finset V _ d₁ = @nonDiagSym2Finset V _ d₂ := by
  ext e; rw [@mem_nonDiagSym2Finset_iff V _ d₁, @mem_nonDiagSym2Finset_iff V _ d₂]

/-- Bernoulli mean $\mu = \binom{|V|}{2}^{-1} \sum_{\{u, v\} \in \binom{V}{2}} p_{\{u, v\}}$. -/
noncomputable def bernoulliMean (p : Sym2 V → unitInterval) : ℝ :=
  (@Finset.sum _ _ _ (@nonDiagSym2Finset V _ (Classical.decEq V)) fun e ↦ (p e : ℝ)) /
    ((Fintype.card V).choose 2 : ℝ)

theorem bernoulliMean_def [DecidableEq V] (p : Sym2 V → unitInterval) :
    bernoulliMean p =
      (∑ e ∈ nonDiagSym2Finset V, (p e : ℝ)) / ((Fintype.card V).choose 2 : ℝ) := by
  unfold bernoulliMean; rw [nonDiagSym2Finset_congr (Classical.decEq V) ‹DecidableEq V›]

/-- Bernoulli variance $\sigma^2 = \binom{|V|}{2}^{-1} \sum_{e \in \binom{V}{2}} (p_e - \mu)^2$. -/
noncomputable def bernoulliVar (p : Sym2 V → unitInterval) : ℝ :=
  (@Finset.sum _ _ _ (@nonDiagSym2Finset V _ (Classical.decEq V))
      fun e ↦ ((p e : ℝ) - bernoulliMean p) ^ 2) / ((Fintype.card V).choose 2 : ℝ)

theorem bernoulliVar_def [DecidableEq V] (p : Sym2 V → unitInterval) :
    bernoulliVar p =
      (∑ e ∈ nonDiagSym2Finset V, ((p e : ℝ) - bernoulliMean p) ^ 2) /
        ((Fintype.card V).choose 2 : ℝ) := by
  unfold bernoulliVar; rw [nonDiagSym2Finset_congr (Classical.decEq V) ‹DecidableEq V›]

/-- Heterogeneity correlation $\varrho_h = \sigma^2 / (\mu (1 - \mu))$ of `p`. -/
noncomputable def heterogeneityCorr (p : Sym2 V → unitInterval) : ℝ :=
  bernoulliVar p / (bernoulliMean p * (1 - bernoulliMean p))

theorem heterogeneityCorr_def (p : Sym2 V → unitInterval) :
    heterogeneityCorr p = bernoulliVar p / (bernoulliMean p * (1 - bernoulliMean p)) := rfl

/-- Graph total correlation combining `heterogeneityCorr p` and edge correlation `ρe`. -/
noncomputable def graphTotalCorr (p : Sym2 V → unitInterval) (ρe : unitInterval) : ℝ :=
  totalCorr (heterogeneityCorr p) (ρe : ℝ)

theorem graphTotalCorr_def (p : Sym2 V → unitInterval) (ρe : unitInterval) :
    graphTotalCorr p ρe = totalCorr (heterogeneityCorr p) (ρe : ℝ) := rfl

/-- The Bernoulli mean of any `unitInterval`-valued assignment lies in `[0, 1]`. -/
theorem bernoulliMean_mem_Icc (p : Sym2 V → unitInterval) : bernoulliMean p ∈ Set.Icc 0 1 := by
  classical
  rw [bernoulliMean_def]
  refine ⟨div_nonneg (Finset.sum_nonneg fun e _ ↦ (p e).2.1) (Nat.cast_nonneg _),
    div_le_one_of_le₀ ((Finset.sum_le_sum fun e _ ↦ (p e).2.2).trans_eq (by simp))
      (Nat.cast_nonneg _)⟩

/-- On a vertex set of size at least `2`, `bernoulliMean (fun _ ↦ q)` equals `q`. -/
theorem bernoulliMean_const (hcard : 2 ≤ Fintype.card V) (q : unitInterval) :
    bernoulliMean (fun _ : Sym2 V ↦ q) = (q : ℝ) := by
  classical
  have hpos : (0 : ℝ) < ((Fintype.card V).choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hcard)
  rw [bernoulliMean_def, Finset.sum_const, card_nonDiagSym2Finset, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hpos.ne']

/-- If `bernoulliMean p ≠ 0`, then `V` has at least two vertices. -/
theorem two_le_card_of_bernoulliMean_ne_zero {p : Sym2 V → unitInterval}
    (hμ0 : bernoulliMean p ≠ 0) : 2 ≤ Fintype.card V := by
  classical
  by_contra hlt
  exact hμ0 (by rw [bernoulliMean_def, Nat.choose_eq_zero_of_lt (lt_of_not_ge hlt)]; simp)

/-- The Bernoulli variance is always nonnegative. -/
theorem bernoulliVar_nonneg (p : Sym2 V → unitInterval) : 0 ≤ bernoulliVar p := by
  classical rw [bernoulliVar_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

@[simp]
theorem bernoulliVar_const (q : unitInterval) : bernoulliVar (fun _ : Sym2 V ↦ q) = 0 := by
  classical
  by_cases hcard : 2 ≤ Fintype.card V
  · rw [bernoulliVar_def, bernoulliMean_const hcard]; simp
  · rw [bernoulliVar_def, Nat.choose_eq_zero_of_lt (lt_of_not_ge hcard)]; simp

@[simp]
theorem heterogeneityCorr_const (q : unitInterval) :
    heterogeneityCorr (fun _ : Sym2 V ↦ q) = 0 := by
  rw [heterogeneityCorr_def, bernoulliVar_const, zero_div]

/-- Unconditional algebraic identity $\sigma^2 = \binom{|V|}{2}^{-1} \sum_e p_e^2 - \mu^2$. -/
theorem bernoulliVar_eq_mean_sq_sub_sq_mean [DecidableEq V] (p : Sym2 V → unitInterval) :
    bernoulliVar p = (∑ e ∈ nonDiagSym2Finset V, (p e : ℝ) ^ 2) /
      ((Fintype.card V).choose 2 : ℝ) - bernoulliMean p ^ 2 := by
  by_cases hcard : 2 ≤ Fintype.card V
  · rw [bernoulliVar_def]
    set C : ℝ := ((Fintype.card V).choose 2 : ℝ)
    have hC : 0 < C := Nat.cast_pos.mpr (Nat.choose_pos hcard)
    have hsum_p : ∑ e ∈ nonDiagSym2Finset V, (p e : ℝ) = C * bernoulliMean p := by
      rw [bernoulliMean_def, mul_div_cancel₀ _ hC.ne']
    have hcard_fin : ((nonDiagSym2Finset V).card : ℝ) = C := by rw [card_nonDiagSym2Finset]
    have hexpand : ∑ e ∈ nonDiagSym2Finset V, ((p e : ℝ) - bernoulliMean p) ^ 2 =
        (∑ e ∈ nonDiagSym2Finset V, (p e : ℝ) ^ 2) -
          2 * bernoulliMean p * (∑ e ∈ nonDiagSym2Finset V, (p e : ℝ)) +
          C * bernoulliMean p ^ 2 := by
      have hpt : ∀ e : Sym2 V, ((p e : ℝ) - bernoulliMean p) ^ 2 =
          (p e : ℝ) ^ 2 - 2 * bernoulliMean p * (p e : ℝ) + bernoulliMean p ^ 2 := fun _ ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, hcard_fin]
    rw [hexpand, hsum_p]; field_simp [hC.ne']; ring
  · rw [bernoulliVar_def, bernoulliMean_def, Nat.choose_eq_zero_of_lt (lt_of_not_ge hcard)]; simp

/-- Upper bound $\sigma^2 \le \mu (1 - \mu)$ for `unitInterval`-valued edge probabilities. -/
theorem bernoulliVar_le_mul_one_sub (p : Sym2 V → unitInterval) :
    bernoulliVar p ≤ bernoulliMean p * (1 - bernoulliMean p) := by
  classical
  rw [bernoulliVar_eq_mean_sq_sub_sq_mean, bernoulliMean_def]
  have hsq : ∑ e ∈ nonDiagSym2Finset V, (p e : ℝ) ^ 2 ≤ ∑ e ∈ nonDiagSym2Finset V, (p e : ℝ) :=
    Finset.sum_le_sum fun e _ ↦ by nlinarith [(p e).2.1, (p e).2.2]
  have hdiv := div_le_div_of_nonneg_right hsq (Nat.cast_nonneg ((Fintype.card V).choose 2))
  linarith [bernoulliMean_def p]

private lemma bernoulliMean_mul_one_sub_pos {p : Sym2 V → unitInterval}
    (hμ0 : bernoulliMean p ≠ 0) (hμ1 : bernoulliMean p ≠ 1) :
    0 < bernoulliMean p * (1 - bernoulliMean p) := by
  have hIcc := bernoulliMean_mem_Icc p
  exact mul_pos (lt_of_le_of_ne hIcc.1 (Ne.symm hμ0)) (sub_pos.mpr (lt_of_le_of_ne hIcc.2 hμ1))

/-- Whenever $\mu \notin \{0, 1\}$, `heterogeneityCorr p` lies in `[0, 1]`. -/
theorem heterogeneityCorr_mem_Icc {p : Sym2 V → unitInterval}
    (hμ0 : bernoulliMean p ≠ 0) (hμ1 : bernoulliMean p ≠ 1) :
    heterogeneityCorr p ∈ Set.Icc 0 1 := by
  have hd := bernoulliMean_mul_one_sub_pos hμ0 hμ1; rw [heterogeneityCorr_def]
  exact ⟨div_nonneg (bernoulliVar_nonneg p) hd.le,
    (div_le_one hd).mpr (bernoulliVar_le_mul_one_sub p)⟩

/-- Whenever $\mu \notin \{0, 1\}$, $\varrho_h = 0$ iff all off-diagonal edge parameters agree. -/
theorem heterogeneityCorr_eq_zero_iff {p : Sym2 V → unitInterval}
    (hμ0 : bernoulliMean p ≠ 0) (hμ1 : bernoulliMean p ≠ 1) :
    heterogeneityCorr p = 0 ↔ ∀ e₁ e₂ : Sym2 V, ¬ e₁.IsDiag → ¬ e₂.IsDiag → p e₁ = p e₂ := by
  classical
  have hd := bernoulliMean_mul_one_sub_pos hμ0 hμ1
  have hcard := two_le_card_of_bernoulliMean_ne_zero hμ0
  have hC : (0 : ℝ) < ((Fintype.card V).choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hcard)
  rw [heterogeneityCorr_def, div_eq_zero_iff, or_iff_left hd.ne', bernoulliVar_def,
    div_eq_zero_iff, or_iff_left hC.ne', Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun hall e₁ e₂ he₁ he₂ ↦ Subtype.ext <|
    (sub_eq_zero.mp (sq_eq_zero_iff.mp (hall e₁ (mem_nonDiagSym2Finset_iff.mpr he₁)))).trans
      (sub_eq_zero.mp (sq_eq_zero_iff.mp (hall e₂ (mem_nonDiagSym2Finset_iff.mpr he₂)))).symm,
    fun hconst e he ↦ ?_⟩
  obtain ⟨e₀, he₀⟩ : (nonDiagSym2Finset V).Nonempty := by
    rw [← Finset.card_pos, card_nonDiagSym2Finset]; exact Nat.choose_pos hcard
  have hp_eq : ∀ e' ∈ nonDiagSym2Finset V, (p e' : ℝ) = (p e₀ : ℝ) := fun e' he' ↦
    congrArg Subtype.val
      (hconst e' e₀ (mem_nonDiagSym2Finset_iff.mp he') (mem_nonDiagSym2Finset_iff.mp he₀))
  have hmean : bernoulliMean p = (p e₀ : ℝ) := by
    rw [bernoulliMean_def, Finset.sum_congr rfl hp_eq, Finset.sum_const, card_nonDiagSym2Finset,
      nsmul_eq_mul, mul_div_cancel_left₀ _ hC.ne']
  rw [hp_eq e he, hmean, sub_self, zero_pow two_ne_zero]

/-- Unconditional identity $\sum_{e \in \binom{V}{2}} p_e (1 - p_e) = \binom{|V|}{2} \mu (1 - \mu)
(1 - \varrho_h)$. -/
theorem sum_mul_one_sub_eq_choose_two_mul_one_sub_heterogeneityCorr [DecidableEq V]
    (p : Sym2 V → unitInterval) :
    ∑ e ∈ nonDiagSym2Finset V, (p e : ℝ) * (1 - (p e : ℝ)) =
      ((Fintype.card V).choose 2 : ℝ) * bernoulliMean p * (1 - bernoulliMean p) *
        (1 - heterogeneityCorr p) := by
  by_cases hcard : 2 ≤ Fintype.card V
  · have hvar := bernoulliVar_eq_mean_sq_sub_sq_mean p
    have hmean_def := bernoulliMean_def p
    set C : ℝ := ((Fintype.card V).choose 2 : ℝ)
    have hC : 0 < C := Nat.cast_pos.mpr (Nat.choose_pos hcard)
    have hsum_p : ∑ e ∈ nonDiagSym2Finset V, (p e : ℝ) = C * bernoulliMean p := by
      rw [hmean_def, mul_div_cancel₀ _ hC.ne']
    have hsum_sq : ∑ e ∈ nonDiagSym2Finset V, (p e : ℝ) ^ 2 =
        C * (bernoulliVar p + bernoulliMean p ^ 2) := by
      have h1 := (eq_sub_iff_add_eq.mp hvar).symm
      rw [← div_mul_cancel₀ (∑ e ∈ nonDiagSym2Finset V, (p e : ℝ) ^ 2) hC.ne', h1, mul_comm]
    have hpt : ∑ e ∈ nonDiagSym2Finset V, (p e : ℝ) * (1 - (p e : ℝ)) =
        (∑ e ∈ nonDiagSym2Finset V, (p e : ℝ)) - ∑ e ∈ nonDiagSym2Finset V, (p e : ℝ) ^ 2 := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpt, hsum_p, hsum_sq, heterogeneityCorr_def]
    by_cases hd : bernoulliMean p * (1 - bernoulliMean p) = 0
    · have hv0 : bernoulliVar p = 0 := by
        linarith [bernoulliVar_nonneg p, bernoulliVar_le_mul_one_sub p]
      calc C * bernoulliMean p - C * (bernoulliVar p + bernoulliMean p ^ 2)
          = C * (bernoulliMean p * (1 - bernoulliMean p)) - C * bernoulliVar p := by ring
        _ = C * bernoulliMean p * (1 - bernoulliMean p) *
            (1 - bernoulliVar p / (bernoulliMean p * (1 - bernoulliMean p))) := by
            rw [hv0, mul_assoc C, hd]; ring
    · have hdiv : bernoulliMean p * (1 - bernoulliMean p) *
          (1 - bernoulliVar p / (bernoulliMean p * (1 - bernoulliMean p))) =
          bernoulliMean p * (1 - bernoulliMean p) - bernoulliVar p := by
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hd]
      rw [mul_assoc C, mul_assoc C, hdiv]; ring
  · have h0 : (Fintype.card V).choose 2 = 0 := Nat.choose_eq_zero_of_lt (lt_of_not_ge hcard)
    have hemp : nonDiagSym2Finset V = ∅ := by
      rw [← Finset.card_eq_zero, card_nonDiagSym2Finset, h0]
    simp [hemp, h0]

/-- Whenever $\mu \notin \{0, 1\}$, $\varrho_h = 1$ iff every off-diagonal parameter is in
`{0, 1}`. -/
theorem heterogeneityCorr_eq_one_iff {p : Sym2 V → unitInterval}
    (hμ0 : bernoulliMean p ≠ 0) (hμ1 : bernoulliMean p ≠ 1) :
    heterogeneityCorr p = 1 ↔ ∀ e : Sym2 V, ¬ e.IsDiag → p e = 0 ∨ p e = 1 := by
  classical
  have hd := bernoulliMean_mul_one_sub_pos hμ0 hμ1
  have hC : (0 : ℝ) < ((Fintype.card V).choose 2 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (two_le_card_of_bernoulliMean_ne_zero hμ0))
  have hiff_sum : heterogeneityCorr p = 1 ↔
      ∑ e ∈ nonDiagSym2Finset V, (p e : ℝ) * (1 - (p e : ℝ)) = 0 := by
    rw [sum_mul_one_sub_eq_choose_two_mul_one_sub_heterogeneityCorr p,
      mul_assoc (((Fintype.card V).choose 2 : ℝ)), mul_eq_zero, mul_eq_zero,
      or_iff_right hC.ne', or_iff_right hd.ne', sub_eq_zero, eq_comm]
  rw [hiff_sum, Finset.sum_eq_zero_iff_of_nonneg
    (fun e _ ↦ mul_nonneg (p e).2.1 (sub_nonneg.mpr (p e).2.2))]
  refine ⟨fun hall e he ↦ ?_, fun hall e he ↦ ?_⟩
  · rcases mul_eq_zero.mp (hall e (mem_nonDiagSym2Finset_iff.mpr he)) with h0 | h1
    · exact Or.inl (Subtype.ext h0)
    · exact Or.inr (Subtype.ext (sub_eq_zero.mp h1).symm)
  · rcases hall e (mem_nonDiagSym2Finset_iff.mp he) with h0 | h1
    · simp [h0]
    · simp [h1]

@[simp]
theorem one_sub_graphTotalCorr (p : Sym2 V → unitInterval) (ρe : unitInterval) :
    1 - graphTotalCorr p ρe = (1 - heterogeneityCorr p) * (1 - (ρe : ℝ)) := by
  rw [graphTotalCorr_def, one_sub_totalCorr]

/-- Whenever $\mu \notin \{0, 1\}$, `graphTotalCorr p ρe` lies in `[0, 1]`. -/
theorem graphTotalCorr_mem_Icc {p : Sym2 V → unitInterval}
    (hμ0 : bernoulliMean p ≠ 0) (hμ1 : bernoulliMean p ≠ 1) (ρe : unitInterval) :
    graphTotalCorr p ρe ∈ Set.Icc 0 1 :=
  totalCorr_mem_Icc (heterogeneityCorr_mem_Icc hμ0 hμ1) ρe.2

@[simp]
theorem graphTotalCorr_const (q ρe : unitInterval) :
    graphTotalCorr (fun _ : Sym2 V ↦ q) ρe = (ρe : ℝ) := by
  rw [graphTotalCorr_def, heterogeneityCorr_const, totalCorr_def]; ring

end Parameters

/-! ### 2. Correlated Bernoulli random graph distribution -/

section EdgeProb

/-- Joint probability of edge-presence indicators `(b₁, b₂) : Bool × Bool` for a single unordered
pair with marginal Bernoulli parameter `p` and edge correlation `ρe`. -/
def correlatedEdgeProb (p ρe : unitInterval) (b₁ b₂ : Bool) : ℝ :=
  match b₁, b₂ with
  | true, true => (p : ℝ) ^ 2 + (ρe : ℝ) * (p : ℝ) * (1 - (p : ℝ))
  | true, false => (1 - (ρe : ℝ)) * (p : ℝ) * (1 - (p : ℝ))
  | false, true => (1 - (ρe : ℝ)) * (p : ℝ) * (1 - (p : ℝ))
  | false, false => (1 - (p : ℝ)) ^ 2 + (ρe : ℝ) * (p : ℝ) * (1 - (p : ℝ))

theorem correlatedEdgeProb_def (p ρe : unitInterval) (b₁ b₂ : Bool) :
    correlatedEdgeProb p ρe b₁ b₂ =
      match b₁, b₂ with
      | true, true => (p : ℝ) ^ 2 + (ρe : ℝ) * (p : ℝ) * (1 - (p : ℝ))
      | true, false => (1 - (ρe : ℝ)) * (p : ℝ) * (1 - (p : ℝ))
      | false, true => (1 - (ρe : ℝ)) * (p : ℝ) * (1 - (p : ℝ))
      | false, false => (1 - (p : ℝ)) ^ 2 + (ρe : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := rfl

@[simp, grind =]
theorem correlatedEdgeProb_true_true (p ρe : unitInterval) :
    correlatedEdgeProb p ρe true true = (p : ℝ) ^ 2 + (ρe : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := rfl

@[simp, grind =]
theorem correlatedEdgeProb_true_false (p ρe : unitInterval) :
    correlatedEdgeProb p ρe true false = (1 - (ρe : ℝ)) * (p : ℝ) * (1 - (p : ℝ)) := rfl

@[simp, grind =]
theorem correlatedEdgeProb_false_true (p ρe : unitInterval) :
    correlatedEdgeProb p ρe false true = (1 - (ρe : ℝ)) * (p : ℝ) * (1 - (p : ℝ)) := rfl

@[simp, grind =]
theorem correlatedEdgeProb_false_false (p ρe : unitInterval) :
    correlatedEdgeProb p ρe false false =
      (1 - (p : ℝ)) ^ 2 + (ρe : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := rfl

/-- Symmetry of `correlatedEdgeProb` in `(b₁, b₂)`. -/
theorem correlatedEdgeProb_symm (p ρe : unitInterval) (b₁ b₂ : Bool) :
    correlatedEdgeProb p ρe b₂ b₁ = correlatedEdgeProb p ρe b₁ b₂ := by
  cases b₁ <;> cases b₂ <;> rfl

/-- All four entries of `correlatedEdgeProb p ρe` are nonnegative. -/
theorem correlatedEdgeProb_nonneg (p ρe : unitInterval) (b₁ b₂ : Bool) :
    0 ≤ correlatedEdgeProb p ρe b₁ b₂ := by
  have hp0 : 0 ≤ (p : ℝ) := p.2.1; have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hρ0 : 0 ≤ (ρe : ℝ) := ρe.2.1; have hρ1 : 0 ≤ 1 - (ρe : ℝ) := sub_nonneg.mpr ρe.2.2
  cases b₁ <;> cases b₂ <;> simp only [correlatedEdgeProb_true_true, correlatedEdgeProb_true_false,
    correlatedEdgeProb_false_true, correlatedEdgeProb_false_false] <;> positivity

@[simp]
theorem sum_correlatedEdgeProb (p ρe : unitInterval) :
    ∑ b : Bool × Bool, correlatedEdgeProb p ρe b.1 b.2 = 1 := by
  rw [sum_bool_prod]; dsimp only [correlatedEdgeProb]; ring

/-- First-coordinate Bool marginal of `correlatedEdgeProb p ρe`. -/
theorem sum_correlatedEdgeProb_right (p ρe : unitInterval) (b₁ : Bool) :
    ∑ b₂ : Bool, correlatedEdgeProb p ρe b₁ b₂ = if b₁ then (p : ℝ) else 1 - (p : ℝ) := by
  cases b₁ <;> simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
    correlatedEdgeProb_true_true, correlatedEdgeProb_true_false, correlatedEdgeProb_false_true,
    correlatedEdgeProb_false_false] <;> ring

/-- Second-coordinate Bool marginal of `correlatedEdgeProb p ρe`. -/
theorem sum_correlatedEdgeProb_left (p ρe : unitInterval) (b₂ : Bool) :
    ∑ b₁ : Bool, correlatedEdgeProb p ρe b₁ b₂ = if b₂ then (p : ℝ) else 1 - (p : ℝ) := by
  cases b₂ <;> simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
    correlatedEdgeProb_true_true, correlatedEdgeProb_true_false, correlatedEdgeProb_false_true,
    correlatedEdgeProb_false_false] <;> ring

/-- Expectation of the product of `{0, 1}`-indicators under `correlatedEdgeProb p ρe`. -/
theorem sum_correlatedEdgeProb_mul_indicator (p ρe : unitInterval) :
    ∑ b : Bool × Bool, correlatedEdgeProb p ρe b.1 b.2 *
      ((if b.1 then (1 : ℝ) else 0) * (if b.2 then (1 : ℝ) else 0)) =
      (p : ℝ) ^ 2 + (ρe : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by rw [Fintype.sum_prod_type]; simp

/-- At `ρe = 0`, `correlatedEdgeProb` factors into independent `Ber(p)` marginals. -/
theorem correlatedEdgeProb_zero_right (p : unitInterval) (b₁ b₂ : Bool) :
    correlatedEdgeProb p 0 b₁ b₂ =
      (if b₁ then (p : ℝ) else 1 - (p : ℝ)) * (if b₂ then (p : ℝ) else 1 - (p : ℝ)) := by
  cases b₁ <;> cases b₂ <;> simp only [correlatedEdgeProb_true_true, correlatedEdgeProb_true_false,
    correlatedEdgeProb_false_true, correlatedEdgeProb_false_false, Set.Icc.coe_zero, ↓reduceIte,
    Bool.false_eq_true] <;> ring

end EdgeProb

section Distribution

variable {V : Type*} [Fintype V]

/-- Joint probability weight of `(G₁, G₂)` under `p` and edge correlation `ρe`. -/
noncomputable def correlatedBernoulliWeight (p : Sym2 V → unitInterval) (ρe : unitInterval)
    (G₁ G₂ : SimpleGraph V) : ℝ :=
  @Finset.prod _ _ _ (@nonDiagSym2Finset V _ (Classical.decEq V)) fun e ↦
    correlatedEdgeProb (p e) ρe (@decide (e ∈ G₁.edgeSet) (Classical.propDecidable _))
      (@decide (e ∈ G₂.edgeSet) (Classical.propDecidable _))

theorem correlatedBernoulliWeight_def [DecidableEq V] (p : Sym2 V → unitInterval)
    (ρe : unitInterval) (G₁ G₂ : SimpleGraph V)
    [DecidablePred (· ∈ G₁.edgeSet)] [DecidablePred (· ∈ G₂.edgeSet)] :
    correlatedBernoulliWeight p ρe G₁ G₂ = ∏ e ∈ nonDiagSym2Finset V,
      correlatedEdgeProb (p e) ρe (decide (e ∈ G₁.edgeSet)) (decide (e ∈ G₂.edgeSet)) := by
  unfold correlatedBernoulliWeight; rw [nonDiagSym2Finset_congr (Classical.decEq V) ‹DecidableEq V›]
  exact Finset.prod_congr rfl fun e _ ↦ by
    by_cases h1 : e ∈ G₁.edgeSet <;> by_cases h2 : e ∈ G₂.edgeSet <;> simp [h1, h2]

/-- Symmetry of `correlatedBernoulliWeight` in `(G₁, G₂)`. -/
theorem correlatedBernoulliWeight_symm (p : Sym2 V → unitInterval) (ρe : unitInterval)
    (G₁ G₂ : SimpleGraph V) :
    correlatedBernoulliWeight p ρe G₂ G₁ = correlatedBernoulliWeight p ρe G₁ G₂ := by
  classical rw [correlatedBernoulliWeight_def, correlatedBernoulliWeight_def]
  exact Finset.prod_congr rfl fun e _ ↦ correlatedEdgeProb_symm (p e) ρe _ _

/-- Every `correlatedBernoulliWeight` is nonnegative. -/
theorem correlatedBernoulliWeight_nonneg (p : Sym2 V → unitInterval) (ρe : unitInterval)
    (G₁ G₂ : SimpleGraph V) : 0 ≤ correlatedBernoulliWeight p ρe G₁ G₂ := by
  classical rw [correlatedBernoulliWeight_def]
  exact Finset.prod_nonneg fun e _ ↦ correlatedEdgeProb_nonneg (p e) ρe _ _

private noncomputable def simpleGraphEquivNonDiagBool [DecidableEq V] :
    SimpleGraph V ≃ (nonDiagSym2Finset V → Bool) where
  toFun G e := @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _)
  invFun f := fromEdgeSet {e : Sym2 V | ∃ he : e ∈ nonDiagSym2Finset V, f ⟨e, he⟩ = true}
  left_inv G := by
    ext u v; simp only [fromEdgeSet_adj, Set.mem_ofPred_eq, mem_nonDiagSym2Finset_iff,
      Sym2.mk_isDiag_iff, mem_edgeSet, decide_eq_true_eq, exists_prop]
    exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨G.ne_of_adj h, h⟩, G.ne_of_adj h⟩⟩
  right_inv f := by
    funext ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
    have hne : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using mem_nonDiagSym2Finset_iff.mp he
    have hmem : s(u, v) ∈ (fromEdgeSet
        {e' : Sym2 V | ∃ he' : e' ∈ nonDiagSym2Finset V, f ⟨e', he'⟩ = true}).edgeSet ↔
        f ⟨s(u, v), he⟩ = true := by
      simp only [mem_edgeSet, fromEdgeSet_adj, Set.mem_ofPred_eq]
      exact ⟨fun hm ↦ hm.1.choose_spec, fun hf ↦ ⟨⟨he, hf⟩, hne⟩⟩
    change @decide _ (Classical.propDecidable _) = f ⟨s(u, v), he⟩
    cases Classical.propDecidable (s(u, v) ∈ (fromEdgeSet
        {e' : Sym2 V | ∃ he' : e' ∈ nonDiagSym2Finset V, f ⟨e', he'⟩ = true}).edgeSet) with
    | isFalse hnot => exact (Bool.eq_false_iff.mpr (mt hmem.mpr hnot)).symm
    | isTrue hyes => exact (hmem.mp hyes).symm

private lemma sum_prod_edgeBool [DecidableEq V] (w : Sym2 V → Bool → ℝ) :
    ∑ G : SimpleGraph V, (∏ e ∈ nonDiagSym2Finset V,
      w e (@decide (e ∈ G.edgeSet) (Classical.propDecidable _))) =
      ∏ e ∈ nonDiagSym2Finset V, ∑ b : Bool, w e b := by
  simp_rw [← Finset.prod_coe_sort (nonDiagSym2Finset V)]
  refine (Fintype.sum_equiv (simpleGraphEquivNonDiagBool (V := V)) _
    (fun f : (nonDiagSym2Finset V → Bool) ↦ ∏ e : nonDiagSym2Finset V, w e.1 (f e))
    fun _ ↦ rfl).trans (Fintype.prod_sum fun (e : nonDiagSym2Finset V) (b : Bool) ↦ w e.1 b).symm

private lemma sum_prod_edgePair [DecidableEq V] (w : Sym2 V → Bool → Bool → ℝ) :
    ∑ x : SimpleGraph V × SimpleGraph V, (∏ e ∈ nonDiagSym2Finset V,
      w e (@decide (e ∈ x.1.edgeSet) (Classical.propDecidable _))
        (@decide (e ∈ x.2.edgeSet) (Classical.propDecidable _))) =
      ∏ e ∈ nonDiagSym2Finset V, ∑ b : Bool × Bool, w e b.1 b.2 := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ G₁ : SimpleGraph V, ∑ G₂ : SimpleGraph V, (∏ e ∈ nonDiagSym2Finset V,
        w e (@decide (e ∈ G₁.edgeSet) (Classical.propDecidable _))
          (@decide (e ∈ G₂.edgeSet) (Classical.propDecidable _))) =
      ∏ e ∈ nonDiagSym2Finset V, ∑ b₂ : Bool,
        w e (@decide (e ∈ G₁.edgeSet) (Classical.propDecidable _)) b₂ :=
    fun G₁ ↦ sum_prod_edgeBool (fun e b₂ ↦
      w e (@decide (e ∈ G₁.edgeSet) (Classical.propDecidable _)) b₂)
  simp_rw [h1]; rw [sum_prod_edgeBool (fun e b₁ ↦ ∑ b₂ : Bool, w e b₁ b₂)]
  exact Finset.prod_congr rfl fun e _ ↦
    (Fintype.sum_prod_type fun b : Bool × Bool ↦ w e b.1 b.2).symm

@[simp]
theorem sum_correlatedBernoulliWeight_eq_one [DecidableEq V] (p : Sym2 V → unitInterval)
    (ρe : unitInterval) :
    ∑ x : SimpleGraph V × SimpleGraph V, correlatedBernoulliWeight p ρe x.1 x.2 = 1 := by
  classical
  have h := sum_prod_edgePair (V := V) (fun e b₁ b₂ ↦ correlatedEdgeProb (p e) ρe b₁ b₂)
  simp_rw [sum_correlatedEdgeProb, Finset.prod_const_one] at h; rw [← h]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [correlatedBernoulliWeight_def]
  exact Finset.prod_congr rfl fun e _ ↦ by
    by_cases h1 : e ∈ x.1.edgeSet <;> by_cases h2 : e ∈ x.2.edgeSet <;> simp [h1, h2]

end Distribution

/-- Correlated Bernoulli random graph probability measure on `SimpleGraph V × SimpleGraph V`. -/
noncomputable def correlatedBernoulliMeasure (V : Type*) [Fintype V]
    (p : Sym2 V → unitInterval) (ρe : unitInterval) : Measure (SimpleGraph V × SimpleGraph V) :=
  let _ := Classical.decEq V
  ∑ x : SimpleGraph V × SimpleGraph V,
    ENNReal.ofReal (correlatedBernoulliWeight p ρe x.1 x.2) • Measure.dirac x

theorem correlatedBernoulliMeasure_def (V : Type*) [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (ρe : unitInterval) :
    correlatedBernoulliMeasure V p ρe = ∑ x : SimpleGraph V × SimpleGraph V,
      ENNReal.ofReal (correlatedBernoulliWeight p ρe x.1 x.2) • Measure.dirac x := by
  unfold correlatedBernoulliMeasure; exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl

section Distribution

variable {V : Type*} [Fintype V]

theorem correlatedBernoulliMeasure_apply [DecidableEq V] (p : Sym2 V → unitInterval)
    (ρe : unitInterval) (A : Set (SimpleGraph V × SimpleGraph V)) :
    correlatedBernoulliMeasure V p ρe A = ∑ x : SimpleGraph V × SimpleGraph V,
      A.indicator (fun x ↦ ENNReal.ofReal (correlatedBernoulliWeight p ρe x.1 x.2)) x := by
  rw [correlatedBernoulliMeasure_def, sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' x (Set.toFinite A).measurableSet]
  by_cases hx : x ∈ A <;> simp [hx]

@[simp]
theorem correlatedBernoulliMeasure_singleton (p : Sym2 V → unitInterval) (ρe : unitInterval)
    (x : SimpleGraph V × SimpleGraph V) :
    correlatedBernoulliMeasure V p ρe {x} =
      ENNReal.ofReal (correlatedBernoulliWeight p ρe x.1 x.2) := by
  classical rw [correlatedBernoulliMeasure_apply]; simp [Set.indicator_apply]

@[simp]
theorem correlatedBernoulliMeasure_real_singleton (p : Sym2 V → unitInterval) (ρe : unitInterval)
    (x : SimpleGraph V × SimpleGraph V) :
    (correlatedBernoulliMeasure V p ρe).real {x} = correlatedBernoulliWeight p ρe x.1 x.2 := by
  rw [measureReal_def, correlatedBernoulliMeasure_singleton,
    ENNReal.toReal_ofReal (correlatedBernoulliWeight_nonneg p ρe x.1 x.2)]

/-- `correlatedBernoulliMeasure V p ρe` is a probability measure. -/
instance instIsProbabilityMeasureCorrelatedBernoulliMeasure
    (p : Sym2 V → unitInterval) (ρe : unitInterval) :
    IsProbabilityMeasure (correlatedBernoulliMeasure V p ρe) := by
  classical
  refine ⟨?_⟩; rw [correlatedBernoulliMeasure_apply]; simp only [Set.indicator_univ]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ correlatedBernoulliWeight_nonneg p ρe x.1 x.2),
    sum_correlatedBernoulliWeight_eq_one, ENNReal.ofReal_one]

/-- Discrete expectation formula under `correlatedBernoulliMeasure V p ρe`. -/
theorem integral_correlatedBernoulliMeasure [DecidableEq V] (p : Sym2 V → unitInterval)
    (ρe : unitInterval) (f : SimpleGraph V × SimpleGraph V → ℝ) :
    ∫ x, f x ∂(correlatedBernoulliMeasure V p ρe) =
      ∑ x : SimpleGraph V × SimpleGraph V, correlatedBernoulliWeight p ρe x.1 x.2 * f x := by
  rw [integral_fintype (f := f) Integrable.of_finite]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [correlatedBernoulliMeasure_real_singleton, smul_eq_mul]

private lemma correlatedBernoulliMeasure_real_inter_preimage_classical
    (p : Sym2 V → unitInterval) (ρe : unitInterval) (S : Finset {e : Sym2 V // ¬ e.IsDiag})
    (sets : {e : Sym2 V // ¬ e.IsDiag} → Set (Bool × Bool)) :
    (correlatedBernoulliMeasure V p ρe).real
        (⋂ e ∈ S, (fun x : SimpleGraph V × SimpleGraph V ↦
          (@decide (e.1 ∈ x.1.edgeSet) (Classical.propDecidable _),
           @decide (e.1 ∈ x.2.edgeSet) (Classical.propDecidable _))) ⁻¹' sets e) =
      ∏ e ∈ S, ∑ b : Bool × Bool,
        (sets e).indicator (fun b ↦ correlatedEdgeProb (p e.1) ρe b.1 b.2) b := by
  classical
  set E : Set (SimpleGraph V × SimpleGraph V) :=
    ⋂ e ∈ S, (fun x : SimpleGraph V × SimpleGraph V ↦
      (@decide (e.1 ∈ x.1.edgeSet) (Classical.propDecidable _),
       @decide (e.1 ∈ x.2.edgeSet) (Classical.propDecidable _))) ⁻¹' sets e
  rw [measureReal_eq_sum_indicator_singleton]; simp_rw [correlatedBernoulliMeasure_real_singleton]
  let T : Sym2 V → Set (Bool × Bool) := fun e ↦
    if he : ¬ e.IsDiag then if ⟨e, he⟩ ∈ S then sets ⟨e, he⟩ else Set.univ else Set.univ
  let w : Sym2 V → Bool → Bool → ℝ := fun e b₁ b₂ ↦
    (T e).indicator (fun b ↦ correlatedEdgeProb (p e) ρe b.1 b.2) (b₁, b₂)
  have hterm : ∀ x : SimpleGraph V × SimpleGraph V,
      E.indicator (fun x ↦ correlatedBernoulliWeight p ρe x.1 x.2) x =
        ∏ e ∈ nonDiagSym2Finset V, w e (@decide (e ∈ x.1.edgeSet) (Classical.propDecidable _))
          (@decide (e ∈ x.2.edgeSet) (Classical.propDecidable _)) := fun x ↦ by
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, correlatedBernoulliWeight_def]
      refine Finset.prod_congr rfl fun e heU ↦ ?_
      have he : ¬ e.IsDiag := mem_nonDiagSym2Finset_iff.mp heU
      have hpair : correlatedEdgeProb (p e) ρe (decide (e ∈ x.1.edgeSet))
          (decide (e ∈ x.2.edgeSet)) =
          correlatedEdgeProb (p e) ρe (@decide (e ∈ x.1.edgeSet) (Classical.propDecidable _))
            (@decide (e ∈ x.2.edgeSet) (Classical.propDecidable _)) := by
        by_cases h1 : e ∈ x.1.edgeSet <;> by_cases h2 : e ∈ x.2.edgeSet <;> simp [h1, h2]
      rw [hpair]
      by_cases heS : (⟨e, he⟩ : {e : Sym2 V // ¬ e.IsDiag}) ∈ S
      · have hmem : (@decide (e ∈ x.1.edgeSet) (Classical.propDecidable _),
            @decide (e ∈ x.2.edgeSet) (Classical.propDecidable _)) ∈ sets ⟨e, he⟩ :=
          Set.mem_preimage.mp (Set.mem_iInter₂.mp hx ⟨e, he⟩ heS)
        dsimp only [w, T]; rw [dite_eq_left he, ite_eq_left heS, Set.indicator_of_mem hmem]
      · simp [w, T, he, heS]
    · rw [Set.indicator_of_notMem hx]
      have hfail : ∃ e ∈ S, (@decide (e.1 ∈ x.1.edgeSet) (Classical.propDecidable _),
          @decide (e.1 ∈ x.2.edgeSet) (Classical.propDecidable _)) ∉ sets e := by
        by_contra hall; push Not at hall; exact hx (Set.mem_iInter₂.mpr hall)
      obtain ⟨⟨e, he⟩, heS, hnot⟩ := hfail
      refine (Finset.prod_eq_zero (mem_nonDiagSym2Finset_iff.mpr he) ?_).symm
      dsimp only [w, T]; rw [dite_eq_left he, ite_eq_left heS, Set.indicator_of_notMem hnot]
  simp_rw [hterm]; rw [sum_prod_edgePair]
  let emb : {e : Sym2 V // ¬ e.IsDiag} ↪ Sym2 V := Function.Embedding.subtype _
  have hsub : S.map emb ⊆ nonDiagSym2Finset V := fun e he ↦ by
    rcases Finset.mem_map.mp he with ⟨⟨_, he'⟩, _, rfl⟩; exact mem_nonDiagSym2Finset_iff.mpr he'
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_map]; exact Finset.prod_congr rfl fun ⟨e, he⟩ heS ↦ by simp [emb, w, T, he, heS]
  · intro e heU heS
    have he : ¬ e.IsDiag := mem_nonDiagSym2Finset_iff.mp heU
    have heS' : (⟨e, he⟩ : {e : Sym2 V // ¬ e.IsDiag}) ∉ S := fun h ↦
      heS (Finset.mem_map.mpr ⟨⟨e, he⟩, h, rfl⟩)
    simp [w, T, he, heS']

/-- Joint marginal probability of `(decide (e ∈ x.1.edgeSet), decide (e ∈ x.2.edgeSet))` for any
non-diagonal pair `e` under `correlatedBernoulliMeasure V p ρe`. -/
theorem correlatedBernoulliMeasure_real_edgePair (p : Sym2 V → unitInterval) (ρe : unitInterval)
    {e : Sym2 V} (he : ¬ e.IsDiag) (b₁ b₂ : Bool) [∀ G : SimpleGraph V, Decidable (e ∈ G.edgeSet)] :
    (correlatedBernoulliMeasure V p ρe).real {x : SimpleGraph V × SimpleGraph V |
      decide (e ∈ x.1.edgeSet) = b₁ ∧ decide (e ∈ x.2.edgeSet) = b₂} =
      correlatedEdgeProb (p e) ρe b₁ b₂ := by
  have h := correlatedBernoulliMeasure_real_inter_preimage_classical (V := V) p ρe {⟨e, he⟩}
    (fun _ ↦ {(b₁, b₂)})
  have hset : {x : SimpleGraph V × SimpleGraph V |
        decide (e ∈ x.1.edgeSet) = b₁ ∧ decide (e ∈ x.2.edgeSet) = b₂} =
      (⋂ e' ∈ ({⟨e, he⟩} : Finset {e : Sym2 V // ¬ e.IsDiag}),
        (fun x : SimpleGraph V × SimpleGraph V ↦
          (@decide (e'.1 ∈ x.1.edgeSet) (Classical.propDecidable _),
           @decide (e'.1 ∈ x.2.edgeSet) (Classical.propDecidable _))) ⁻¹' {(b₁, b₂)}) := by
    ext x; by_cases h1 : e ∈ x.1.edgeSet <;> by_cases h2 : e ∈ x.2.edgeSet <;> simp [h1, h2]
  rw [congrArg (correlatedBernoulliMeasure V p ρe).real hset, h, Finset.prod_singleton]
  classical simp [Set.indicator_apply]

@[simp]
theorem correlatedBernoulliMeasure_real_mem_and_mem (p : Sym2 V → unitInterval)
    (ρe : unitInterval) {e : Sym2 V} (he : ¬ e.IsDiag) :
    (correlatedBernoulliMeasure V p ρe).real
      {x : SimpleGraph V × SimpleGraph V | e ∈ x.1.edgeSet ∧ e ∈ x.2.edgeSet} =
      (p e : ℝ) ^ 2 + (ρe : ℝ) * (p e : ℝ) * (1 - (p e : ℝ)) := by
  classical simpa using correlatedBernoulliMeasure_real_edgePair p ρe he true true

@[simp]
theorem correlatedBernoulliMeasure_real_mem_and_notMem (p : Sym2 V → unitInterval)
    (ρe : unitInterval) {e : Sym2 V} (he : ¬ e.IsDiag) :
    (correlatedBernoulliMeasure V p ρe).real
      {x : SimpleGraph V × SimpleGraph V | e ∈ x.1.edgeSet ∧ e ∉ x.2.edgeSet} =
      (1 - (ρe : ℝ)) * (p e : ℝ) * (1 - (p e : ℝ)) := by
  classical simpa using correlatedBernoulliMeasure_real_edgePair p ρe he true false

@[simp]
theorem correlatedBernoulliMeasure_real_notMem_and_mem (p : Sym2 V → unitInterval)
    (ρe : unitInterval) {e : Sym2 V} (he : ¬ e.IsDiag) :
    (correlatedBernoulliMeasure V p ρe).real
      {x : SimpleGraph V × SimpleGraph V | e ∉ x.1.edgeSet ∧ e ∈ x.2.edgeSet} =
      (1 - (ρe : ℝ)) * (p e : ℝ) * (1 - (p e : ℝ)) := by
  classical simpa using correlatedBernoulliMeasure_real_edgePair p ρe he false true

@[simp]
theorem correlatedBernoulliMeasure_real_notMem_and_notMem (p : Sym2 V → unitInterval)
    (ρe : unitInterval) {e : Sym2 V} (he : ¬ e.IsDiag) :
    (correlatedBernoulliMeasure V p ρe).real
      {x : SimpleGraph V × SimpleGraph V | e ∉ x.1.edgeSet ∧ e ∉ x.2.edgeSet} =
      (1 - (p e : ℝ)) ^ 2 + (ρe : ℝ) * (p e : ℝ) * (1 - (p e : ℝ)) := by
  classical simpa using correlatedBernoulliMeasure_real_edgePair p ρe he false false

/-- Mutual independence of off-diagonal edge-indicator pairs under
`correlatedBernoulliMeasure V p ρe`. -/
theorem iIndepFun_edgePair_correlatedBernoulliMeasure (p : Sym2 V → unitInterval)
    (ρe : unitInterval) [∀ (e : Sym2 V) (G : SimpleGraph V), Decidable (e ∈ G.edgeSet)] :
    ProbabilityTheory.iIndepFun
      (fun (e : {e : Sym2 V // ¬ e.IsDiag}) (x : SimpleGraph V × SimpleGraph V) ↦
        (decide (e.1 ∈ x.1.edgeSet), decide (e.1 ∈ x.2.edgeSet)))
      (correlatedBernoulliMeasure V p ρe) := by
  have hfun : (fun (e : {e : Sym2 V // ¬ e.IsDiag}) (x : SimpleGraph V × SimpleGraph V) ↦
      (decide (e.1 ∈ x.1.edgeSet), decide (e.1 ∈ x.2.edgeSet))) =
      fun e x ↦ (@decide (e.1 ∈ x.1.edgeSet) (Classical.propDecidable _),
        @decide (e.1 ∈ x.2.edgeSet) (Classical.propDecidable _)) := by
    funext e x
    by_cases h1 : e.1 ∈ x.1.edgeSet <;> by_cases h2 : e.1 ∈ x.2.edgeSet <;> simp [h1, h2]
  rw [hfun, ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _
  have hreal : (correlatedBernoulliMeasure V p ρe).real
      (⋂ e ∈ S, (fun x : SimpleGraph V × SimpleGraph V ↦
        (@decide (e.1 ∈ x.1.edgeSet) (Classical.propDecidable _),
         @decide (e.1 ∈ x.2.edgeSet) (Classical.propDecidable _))) ⁻¹' sets e) =
      ∏ e ∈ S, (correlatedBernoulliMeasure V p ρe).real
        ((fun x : SimpleGraph V × SimpleGraph V ↦
          (@decide (e.1 ∈ x.1.edgeSet) (Classical.propDecidable _),
           @decide (e.1 ∈ x.2.edgeSet) (Classical.propDecidable _))) ⁻¹' sets e) := by
    rw [correlatedBernoulliMeasure_real_inter_preimage_classical]
    exact Finset.prod_congr rfl fun e _ ↦
      by simpa using (correlatedBernoulliMeasure_real_inter_preimage_classical p ρe {e} sets).symm
  rw [← ofReal_measureReal (μ := correlatedBernoulliMeasure V p ρe), hreal,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
  exact Finset.prod_congr rfl fun _ _ ↦ ofReal_measureReal

@[simp]
theorem map_swap_correlatedBernoulliMeasure (p : Sym2 V → unitInterval) (ρe : unitInterval) :
    (correlatedBernoulliMeasure V p ρe).map Prod.swap = correlatedBernoulliMeasure V p ρe := by
  refine measure_ext_singleton fun ⟨G₁, G₂⟩ ↦ ?_
  rw [Measure.map_apply measurable_swap (measurableSet_singleton (G₁, G₂))]
  have hpre : Prod.swap ⁻¹' ({(G₁, G₂)} : Set (SimpleGraph V × SimpleGraph V)) = {(G₂, G₁)} := by
    ext ⟨H₁, H₂⟩; simp [and_comm]
  rw [hpre, correlatedBernoulliMeasure_singleton, correlatedBernoulliMeasure_singleton,
    correlatedBernoulliWeight_symm]

@[simp]
theorem map_fst_correlatedBernoulliMeasure (p : Sym2 V → unitInterval) (ρe : unitInterval) :
    (correlatedBernoulliMeasure V p ρe).map Prod.fst = inhomogeneousRandomMeasure V p := by
  classical
  have : IsProbabilityMeasure ((correlatedBernoulliMeasure V p ρe).map Prod.fst) :=
    ⟨by rw [Measure.map_apply measurable_fst .univ, Set.preimage_univ, measure_univ]⟩
  refine measure_ext_real_singleton fun G₁ ↦ ?_
  rw [map_measureReal_apply measurable_fst (measurableSet_singleton G₁),
    inhomogeneousRandomMeasure_real_singleton, measureReal_eq_sum_indicator_singleton,
    Fintype.sum_prod_type]; simp_rw [correlatedBernoulliMeasure_real_singleton]
  have hrow : ∀ H₁ : SimpleGraph V, (∑ G₂ : SimpleGraph V,
      (Prod.fst ⁻¹' ({G₁} : Set (SimpleGraph V))).indicator
        (fun x : SimpleGraph V × SimpleGraph V ↦ correlatedBernoulliWeight p ρe x.1 x.2) (H₁, G₂)) =
      if H₁ = G₁ then ∑ G₂ : SimpleGraph V, correlatedBernoulliWeight p ρe G₁ G₂ else 0 :=
    fun H₁ ↦ by by_cases h : H₁ = G₁ <;> simp [h]
  simp_rw [hrow]; rw [Finset.sum_ite_eq' Finset.univ G₁, ite_eq_left (Finset.mem_univ G₁)]
  have hw : ∑ G₂ : SimpleGraph V, correlatedBernoulliWeight p ρe G₁ G₂ =
      ∑ G₂ : SimpleGraph V, ∏ e ∈ nonDiagSym2Finset V,
        correlatedEdgeProb (p e) ρe (@decide (e ∈ G₁.edgeSet) (Classical.propDecidable _))
          (@decide (e ∈ G₂.edgeSet) (Classical.propDecidable _)) :=
    Finset.sum_congr rfl fun G₂ _ ↦ by
      rw [correlatedBernoulliWeight_def]; exact Finset.prod_congr rfl fun e _ ↦ by
        by_cases h1 : e ∈ G₁.edgeSet <;> by_cases h2 : e ∈ G₂.edgeSet <;> simp [h1, h2]
  rw [hw, sum_prod_edgeBool (fun e b₂ ↦
    correlatedEdgeProb (p e) ρe (@decide (e ∈ G₁.edgeSet) (Classical.propDecidable _)) b₂),
    inhomogeneousWeight_def]
  exact Finset.prod_congr rfl fun e _ ↦ by
    rw [sum_correlatedEdgeProb_right]; by_cases he : e ∈ G₁.edgeSet <;> simp [he]

@[simp]
theorem map_snd_correlatedBernoulliMeasure (p : Sym2 V → unitInterval) (ρe : unitInterval) :
    (correlatedBernoulliMeasure V p ρe).map Prod.snd = inhomogeneousRandomMeasure V p := by
  have hcomp : (Prod.snd : SimpleGraph V × SimpleGraph V → SimpleGraph V) = Prod.fst ∘ Prod.swap :=
    rfl
  rw [hcomp, ← Measure.map_map measurable_fst measurable_swap, map_swap_correlatedBernoulliMeasure,
    map_fst_correlatedBernoulliMeasure]

/-- For constant `q`, the first marginal of `correlatedBernoulliMeasure` is `G(V, q)`. -/
theorem map_fst_correlatedBernoulliMeasure_const (q ρe : unitInterval) :
    (correlatedBernoulliMeasure V (fun _ ↦ q) ρe).map Prod.fst = G(V, q) := by
  rw [map_fst_correlatedBernoulliMeasure, inhomogeneousRandomMeasure_const_eq_binomialRandom]

/-- For constant `q`, the second marginal of `correlatedBernoulliMeasure` is `G(V, q)`. -/
theorem map_snd_correlatedBernoulliMeasure_const (q ρe : unitInterval) :
    (correlatedBernoulliMeasure V (fun _ ↦ q) ρe).map Prod.snd = G(V, q) := by
  rw [map_snd_correlatedBernoulliMeasure, inhomogeneousRandomMeasure_const_eq_binomialRandom]

@[simp]
theorem correlatedBernoulliMeasure_zero_right (p : Sym2 V → unitInterval) :
    correlatedBernoulliMeasure V p 0 =
      (inhomogeneousRandomMeasure V p).prod (inhomogeneousRandomMeasure V p) := by
  classical
  refine measure_ext_singleton fun ⟨G₁, G₂⟩ ↦ ?_
  have hprod_sing : ({(G₁, G₂)} : Set (SimpleGraph V × SimpleGraph V)) = {G₁} ×ˢ {G₂} := by
    ext x; simp [Prod.ext_iff]
  rw [correlatedBernoulliMeasure_singleton, hprod_sing, Measure.prod_prod,
    inhomogeneousRandomMeasure_singleton, inhomogeneousRandomMeasure_singleton,
    ← ENNReal.ofReal_mul (inhomogeneousWeight_nonneg p G₁)]
  congr 1; rw [correlatedBernoulliWeight_def, inhomogeneousWeight_def, inhomogeneousWeight_def,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_; rw [correlatedEdgeProb_zero_right]
  by_cases h1 : e ∈ G₁.edgeSet <;> by_cases h2 : e ∈ G₂.edgeSet <;> simp [h1, h2]

/-- If $\mu \notin \{0, 1\}$ and `heterogeneityCorr p = 1`, then almost surely `x.1 = x.2` under
`correlatedBernoulliMeasure V p ρe`. -/
theorem ae_eq_of_heterogeneityCorr_eq_one {p : Sym2 V → unitInterval}
    (hμ0 : bernoulliMean p ≠ 0) (hμ1 : bernoulliMean p ≠ 1) (hρh : heterogeneityCorr p = 1)
    (ρe : unitInterval) : ∀ᵐ x ∂correlatedBernoulliMeasure V p ρe, x.1 = x.2 := by
  classical
  have hp01 := (heterogeneityCorr_eq_one_iff hμ0 hμ1).mp hρh
  rw [ae_iff, correlatedBernoulliMeasure_apply, Finset.sum_eq_zero_iff]
  intro ⟨G₁, G₂⟩ _
  by_cases hEq : G₁ = G₂
  · simp [hEq]
  · simp only [Set.mem_ofPred_eq, hEq, not_false_eq_true, Set.indicator_of_mem,
      ENNReal.ofReal_eq_zero]
    obtain ⟨e, hnd, he_diff⟩ := exists_nonDiag_edge_diff hEq; rw [correlatedBernoulliWeight_def]
    refine le_of_eq (Finset.prod_eq_zero (mem_nonDiagSym2Finset_iff.mpr hnd) ?_)
    rcases he_diff with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hp01 e hnd with hp0 | hp1
    · simp [h1, h2, hp0]
    · simp [h1, h2, hp1]
    · simp [h1, h2, hp0]
    · simp [h1, h2, hp1]

/-- If $\mu \notin \{0, 1\}$ and `heterogeneityCorr p = 1`, then almost surely `x.1` and `x.2` are
isomorphic under `correlatedBernoulliMeasure V p ρe`. -/
theorem ae_nonempty_iso_of_heterogeneityCorr_eq_one {p : Sym2 V → unitInterval}
    (hμ0 : bernoulliMean p ≠ 0) (hμ1 : bernoulliMean p ≠ 1) (hρh : heterogeneityCorr p = 1)
    (ρe : unitInterval) : ∀ᵐ x ∂correlatedBernoulliMeasure V p ρe, Nonempty (x.1 ≃g x.2) :=
  (ae_eq_of_heterogeneityCorr_eq_one hμ0 hμ1 hρh ρe).mono fun _ hx ↦ hx ▸ ⟨Iso.refl⟩

end Distribution

section PairCharacterization

private lemma measurableSet_mem_edgeSet_preimage {Ω : Type*} [MeasurableSpace Ω] {V : Type*}
    [Finite V] {G : Ω → SimpleGraph V} (hG : Measurable G) (e : Sym2 V) :
    MeasurableSet {ω | e ∈ (G ω).edgeSet} :=
  have : Countable V := Finite.to_countable
  (Set.toFinite {H : SimpleGraph V | e ∈ H.edgeSet}).measurableSet.preimage hG

private lemma memLp_edge_indicator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : Type*} [Finite V] {G : Ω → SimpleGraph V} (hG : Measurable G)
    (e : Sym2 V) [∀ ω, Decidable (e ∈ (G ω).edgeSet)] :
    MemLp (fun ω ↦ if e ∈ (G ω).edgeSet then (1 : ℝ) else 0) 2 P :=
  MemLp.of_bound (Measurable.ite (measurableSet_mem_edgeSet_preimage hG e)
    measurable_const measurable_const).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun _ ↦ by split_ifs <;> norm_num)

private lemma integral_edge_indicator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Type*} [Finite V] {G : Ω → SimpleGraph V} (hG : Measurable G)
    (e : Sym2 V) [∀ ω, Decidable (e ∈ (G ω).edgeSet)] :
    ∫ ω, (if e ∈ (G ω).edgeSet then (1 : ℝ) else 0) ∂P = P.real {ω | e ∈ (G ω).edgeSet} := by
  have hEq : (fun ω ↦ if e ∈ (G ω).edgeSet then (1 : ℝ) else 0) =
      ({ω | e ∈ (G ω).edgeSet}).indicator (1 : Ω → ℝ) := by
    ext ω; by_cases hω : e ∈ (G ω).edgeSet <;> simp [hω]
  rw [hEq, integral_indicator_one (measurableSet_mem_edgeSet_preimage hG e)]

private lemma variance_edge_indicator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : Type*} [Finite V] {G : Ω → SimpleGraph V} (hG : Measurable G)
    {e : Sym2 V} {q : ℝ} (hq : P.real {ω | e ∈ (G ω).edgeSet} = q)
    [∀ ω, Decidable (e ∈ (G ω).edgeSet)] :
    Var[fun ω ↦ if e ∈ (G ω).edgeSet then (1 : ℝ) else 0; P] = q * (1 - q) := by
  have hmLp := memLp_edge_indicator (P := P) hG e
  rw [← ProbabilityTheory.covariance_self hmLp.aemeasurable,
    ProbabilityTheory.covariance_eq_sub hmLp hmLp, integral_edge_indicator hG e, hq]
  have hsq : (fun ω ↦ if e ∈ (G ω).edgeSet then (1 : ℝ) else 0) *
      (fun ω ↦ if e ∈ (G ω).edgeSet then (1 : ℝ) else 0) =
      (fun ω ↦ if e ∈ (G ω).edgeSet then (1 : ℝ) else 0) := by
    ext ω; simp only [Pi.mul_apply]; split_ifs <;> ring
  rw [hsq, integral_edge_indicator hG e, hq]; ring

/-- Predicate characterizing random graph pairs `(G₁, G₂)` with the correlated Bernoulli random
graph distribution on `(Ω, P)`. -/
def IsCorrelatedBernoulliPair {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {V : Type*} (p : Sym2 V → unitInterval)
    (ρe : unitInterval) (G₁ G₂ : Ω → SimpleGraph V) : Prop :=
  Measurable G₁ ∧ Measurable G₂ ∧
    ProbabilityTheory.iIndepFun (fun (e : {e : Sym2 V // ¬ e.IsDiag}) ω ↦
      (@decide (e.1 ∈ (G₁ ω).edgeSet) (Classical.propDecidable _),
       @decide (e.1 ∈ (G₂ ω).edgeSet) (Classical.propDecidable _))) P ∧
    (∀ e : Sym2 V, ¬ e.IsDiag →
      P.real {ω | e ∈ (G₁ ω).edgeSet} = (p e : ℝ) ∧ P.real {ω | e ∈ (G₂ ω).edgeSet} = (p e : ℝ)) ∧
    (∀ e : Sym2 V, ¬ e.IsDiag → P.real {ω | e ∈ (G₁ ω).edgeSet ∧ e ∈ (G₂ ω).edgeSet} -
      (p e : ℝ) ^ 2 = (ρe : ℝ) * (p e : ℝ) * (1 - (p e : ℝ)))

/-- Definitional unfolding of `IsCorrelatedBernoulliPair`. -/
theorem isCorrelatedBernoulliPair_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {V : Type*} (p : Sym2 V → unitInterval)
    (ρe : unitInterval) (G₁ G₂ : Ω → SimpleGraph V) :
    IsCorrelatedBernoulliPair P p ρe G₁ G₂ ↔ Measurable G₁ ∧ Measurable G₂ ∧
      ProbabilityTheory.iIndepFun (fun (e : {e : Sym2 V // ¬ e.IsDiag}) ω ↦
        (@decide (e.1 ∈ (G₁ ω).edgeSet) (Classical.propDecidable _),
         @decide (e.1 ∈ (G₂ ω).edgeSet) (Classical.propDecidable _))) P ∧
      (∀ e : Sym2 V, ¬ e.IsDiag →
        P.real {ω | e ∈ (G₁ ω).edgeSet} = (p e : ℝ) ∧ P.real {ω | e ∈ (G₂ ω).edgeSet} = (p e : ℝ)) ∧
      (∀ e : Sym2 V, ¬ e.IsDiag → P.real {ω | e ∈ (G₁ ω).edgeSet ∧ e ∈ (G₂ ω).edgeSet} -
        (p e : ℝ) ^ 2 = (ρe : ℝ) * (p e : ℝ) * (1 - (p e : ℝ))) := Iff.rfl

/-- Coordinate projections `(Prod.fst, Prod.snd)` on `correlatedBernoulliMeasure V p ρe` satisfy
`IsCorrelatedBernoulliPair`. -/
theorem isCorrelatedBernoulliPair_fst_snd {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) (ρe : unitInterval) :
    IsCorrelatedBernoulliPair (correlatedBernoulliMeasure V p ρe) p ρe Prod.fst Prod.snd := by
  refine ⟨measurable_fst, measurable_snd, ?_, fun e he ↦ ⟨?_, ?_⟩, fun e he ↦ ?_⟩
  · let _ : ∀ (e' : Sym2 V) (G : SimpleGraph V), Decidable (e' ∈ G.edgeSet) :=
      fun _ _ ↦ Classical.propDecidable _
    exact iIndepFun_edgePair_correlatedBernoulliMeasure p ρe
  · change (correlatedBernoulliMeasure V p ρe).real (Prod.fst ⁻¹' {G | e ∈ G.edgeSet}) = _
    rw [← map_measureReal_apply measurable_fst (Set.toFinite _).measurableSet,
      map_fst_correlatedBernoulliMeasure, inhomogeneousRandomMeasure_real_edge_mem p he]
  · change (correlatedBernoulliMeasure V p ρe).real (Prod.snd ⁻¹' {G | e ∈ G.edgeSet}) = _
    rw [← map_measureReal_apply measurable_snd (Set.toFinite _).measurableSet,
      map_snd_correlatedBernoulliMeasure, inhomogeneousRandomMeasure_real_edge_mem p he]
  · rw [correlatedBernoulliMeasure_real_mem_and_mem p ρe he]; ring

section FiniteMoments
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {V : Type*} [Finite V] {p : Sym2 V → unitInterval} {ρe : unitInterval} {G₁ G₂ : Ω → SimpleGraph V}

/-- Exact covariance of `{0, 1}` edge indicators under `IsCorrelatedBernoulliPair`. -/
theorem covariance_edge_of_isCorrelatedBernoulliPair (h : IsCorrelatedBernoulliPair P p ρe G₁ G₂)
    {e : Sym2 V} (he : ¬ e.IsDiag)
    [∀ ω, Decidable (e ∈ (G₁ ω).edgeSet)] [∀ ω, Decidable (e ∈ (G₂ ω).edgeSet)] :
    cov[fun ω ↦ if e ∈ (G₁ ω).edgeSet then (1 : ℝ) else 0,
        fun ω ↦ if e ∈ (G₂ ω).edgeSet then (1 : ℝ) else 0; P] =
      (ρe : ℝ) * (p e : ℝ) * (1 - (p e : ℝ)) := by
  rcases h with ⟨hG₁, hG₂, _, hmarg, hcov⟩
  rw [ProbabilityTheory.covariance_eq_sub (memLp_edge_indicator hG₁ e)
    (memLp_edge_indicator hG₂ e), integral_edge_indicator hG₁ e, integral_edge_indicator hG₂ e,
    (hmarg e he).1, (hmarg e he).2, ← sq]
  have hprod : (fun ω ↦ if e ∈ (G₁ ω).edgeSet then (1 : ℝ) else 0) *
      (fun ω ↦ if e ∈ (G₂ ω).edgeSet then (1 : ℝ) else 0) =
      ({ω | e ∈ (G₁ ω).edgeSet} ∩ {ω | e ∈ (G₂ ω).edgeSet}).indicator (1 : Ω → ℝ) := by
    ext ω; by_cases h1 : e ∈ (G₁ ω).edgeSet <;> by_cases h2 : e ∈ (G₂ ω).edgeSet <;> simp [h1, h2]
  rw [hprod, integral_indicator_one ((measurableSet_mem_edgeSet_preimage hG₁ e).inter
    (measurableSet_mem_edgeSet_preimage hG₂ e))]; exact hcov e he

/-- For any non-diagonal pair `e` with `0 < (p e : ℝ)` and `(p e : ℝ) < 1`, the Pearson correlation
of the `{0, 1}` edge indicators in `G₁` and `G₂` equals `(ρe : ℝ)`. -/
theorem pearsonCorr_edge_of_isCorrelatedBernoulliPair (h : IsCorrelatedBernoulliPair P p ρe G₁ G₂)
    {e : Sym2 V} (he : ¬ e.IsDiag) (hp0 : 0 < (p e : ℝ)) (hp1 : (p e : ℝ) < 1)
    [∀ ω, Decidable (e ∈ (G₁ ω).edgeSet)] [∀ ω, Decidable (e ∈ (G₂ ω).edgeSet)] :
    cov[fun ω ↦ if e ∈ (G₁ ω).edgeSet then (1 : ℝ) else 0,
        fun ω ↦ if e ∈ (G₂ ω).edgeSet then (1 : ℝ) else 0; P] /
      Real.sqrt (Var[fun ω ↦ if e ∈ (G₁ ω).edgeSet then (1 : ℝ) else 0; P] *
        Var[fun ω ↦ if e ∈ (G₂ ω).edgeSet then (1 : ℝ) else 0; P]) = (ρe : ℝ) := by
  have hv : 0 < (p e : ℝ) * (1 - (p e : ℝ)) := mul_pos hp0 (sub_pos.mpr hp1)
  rw [covariance_edge_of_isCorrelatedBernoulliPair h he,
    variance_edge_indicator h.1 (h.2.2.2.1 e he).1,
    variance_edge_indicator h.2.1 (h.2.2.2.1 e he).2,
    Real.sqrt_mul_self hv.le, mul_assoc (ρe : ℝ), mul_div_cancel_right₀ _ hv.ne']

private lemma real_edgePair_of_isCorrelatedBernoulliPair
    (h : IsCorrelatedBernoulliPair P p ρe G₁ G₂) {e : Sym2 V} (he : ¬ e.IsDiag) (b₁ b₂ : Bool) :
    P.real {ω | @decide (e ∈ (G₁ ω).edgeSet) (Classical.propDecidable _) = b₁ ∧
      @decide (e ∈ (G₂ ω).edgeSet) (Classical.propDecidable _) = b₂} =
      correlatedEdgeProb (p e) ρe b₁ b₂ := by
  rcases h with ⟨hG₁, hG₂, _, hmarg, hcov⟩
  set A₁ : Set Ω := {ω | e ∈ (G₁ ω).edgeSet}; set A₂ : Set Ω := {ω | e ∈ (G₂ ω).edgeSet}
  have hm₁ := measurableSet_mem_edgeSet_preimage hG₁ e
  have hm₂ := measurableSet_mem_edgeSet_preimage hG₂ e
  have hsplit : ∀ S T : Set Ω, MeasurableSet T → P.real (S ∩ T) + P.real (S \ T) = P.real S :=
    fun S T hT ↦ by
      rw [measureReal_def, measureReal_def, measureReal_def,
        ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
        measure_inter_add_sdiff S hT]
  have htt : P.real (A₁ ∩ A₂) = (p e : ℝ) ^ 2 + (ρe : ℝ) * (p e : ℝ) * (1 - (p e : ℝ)) := by
    have hc := hcov e he; change P.real (A₁ ∩ A₂) - (p e : ℝ) ^ 2 = _ at hc; linarith
  have htf : P.real (A₁ \ A₂) = (1 - (ρe : ℝ)) * (p e : ℝ) * (1 - (p e : ℝ)) := by
    have hm1 := (hmarg e he).1; change P.real A₁ = (p e : ℝ) at hm1; linarith [hsplit A₁ A₂ hm₂]
  have hft : P.real (A₂ \ A₁) = (1 - (ρe : ℝ)) * (p e : ℝ) * (1 - (p e : ℝ)) := by
    have hm2 := (hmarg e he).2; change P.real A₂ = (p e : ℝ) at hm2
    linarith [hsplit A₂ A₁ hm₁, congrArg P.real (Set.inter_comm A₂ A₁)]
  have hff : P.real ((Set.univ \ A₁) \ A₂) =
      (1 - (p e : ℝ)) ^ 2 + (ρe : ℝ) * (p e : ℝ) * (1 - (p e : ℝ)) := by
    have hu := hsplit Set.univ A₁ hm₁; rw [Set.univ_inter, probReal_univ] at hu
    have hm1 := (hmarg e he).1; change P.real A₁ = (p e : ℝ) at hm1
    have hcomm : (Set.univ \ A₁) ∩ A₂ = A₂ \ A₁ := by ext ω; simp [and_comm]
    linarith [hsplit (Set.univ \ A₁) A₂ hm₂, congrArg P.real hcomm]
  cases b₁ <;> cases b₂
  · rw [correlatedEdgeProb_false_false, ← hff]; congr 1; ext ω; simp [A₁, A₂]
  · rw [correlatedEdgeProb_false_true, ← hft]; congr 1; ext ω; simp [A₁, A₂, and_comm]
  · rw [correlatedEdgeProb_true_false, ← htf]; congr 1; ext ω; simp [A₁, A₂]
  · rw [correlatedEdgeProb_true_true, ← htt]; congr 1; ext ω; simp [A₁, A₂]

end FiniteMoments

/-- **Distribution-uniqueness equivalence**: `(G₁, G₂)` satisfies `IsCorrelatedBernoulliPair` iff
`G₁` and `G₂` are measurable and their joint law equals `correlatedBernoulliMeasure V p ρe`. -/
theorem isCorrelatedBernoulliPair_iff_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : Type*} [Fintype V] {p : Sym2 V → unitInterval} {ρe : unitInterval}
    {G₁ G₂ : Ω → SimpleGraph V} :
    IsCorrelatedBernoulliPair P p ρe G₁ G₂ ↔
      Measurable G₁ ∧ Measurable G₂ ∧
        P.map (fun ω ↦ (G₁ ω, G₂ ω)) = correlatedBernoulliMeasure V p ρe := by
  classical
  constructor
  · intro h
    refine ⟨h.1, h.2.1, measure_ext_singleton fun ⟨H₁, H₂⟩ ↦ ?_⟩
    rw [Measure.map_apply (h.1.prodMk h.2.1) (measurableSet_singleton (H₁, H₂)),
      correlatedBernoulliMeasure_singleton]
    let X : {e : Sym2 V // ¬ e.IsDiag} → Ω → Bool × Bool := fun e ω ↦
      (@decide (e.1 ∈ (G₁ ω).edgeSet) (Classical.propDecidable _),
       @decide (e.1 ∈ (G₂ ω).edgeSet) (Classical.propDecidable _))
    let bH : {e : Sym2 V // ¬ e.IsDiag} → Bool × Bool := fun e ↦
      (@decide (e.1 ∈ H₁.edgeSet) (Classical.propDecidable _),
       @decide (e.1 ∈ H₂.edgeSet) (Classical.propDecidable _))
    have hpre : (fun ω ↦ (G₁ ω, G₂ ω)) ⁻¹' {(H₁, H₂)} =
        ⋂ e ∈ (Finset.univ : Finset {e : Sym2 V // ¬ e.IsDiag}), X e ⁻¹' {bH e} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_iInter,
        Finset.mem_univ, forall_true_left]
      refine ⟨fun ⟨h1, h2⟩ e ↦ by simp [X, bH, h1, h2], fun hall ↦ ?_⟩
      rw [← edgeSet_inj, ← edgeSet_inj]
      refine ⟨Set.ext fun e ↦ ?_, Set.ext fun e ↦ ?_⟩
      · by_cases he : e.IsDiag
        · exact iff_of_false (fun hm ↦ (G₁ ω).not_isDiag_of_mem_edgeSet hm he)
            (fun hm ↦ H₁.not_isDiag_of_mem_edgeSet hm he)
        · exact decide_eq_decide.mp (Prod.mk.inj (hall ⟨e, he⟩)).1
      · by_cases he : e.IsDiag
        · exact iff_of_false (fun hm ↦ (G₂ ω).not_isDiag_of_mem_edgeSet hm he)
            (fun hm ↦ H₂.not_isDiag_of_mem_edgeSet hm he)
        · exact decide_eq_decide.mp (Prod.mk.inj (hall ⟨e, he⟩)).2
    rw [hpre, h.2.2.1.measure_inter_preimage_eq_mul Finset.univ
      (fun _ _ ↦ measurableSet_singleton _)]
    have hfac : ∀ e : {e : Sym2 V // ¬ e.IsDiag}, P (X e ⁻¹' {bH e}) =
        ENNReal.ofReal (correlatedEdgeProb (p e.1) ρe (bH e).1 (bH e).2) := fun e ↦ by
      rw [← ofReal_measureReal]; congr 1
      have hpre_e : X e ⁻¹' {bH e} =
          {ω | @decide (e.1 ∈ (G₁ ω).edgeSet) (Classical.propDecidable _) = (bH e).1 ∧
            @decide (e.1 ∈ (G₂ ω).edgeSet) (Classical.propDecidable _) = (bH e).2} := by
        ext ω; simp [X, Prod.ext_iff]
      rw [hpre_e]; exact real_edgePair_of_isCorrelatedBernoulliPair h e.2 (bH e).1 (bH e).2
    rw [Finset.prod_congr rfl fun e _ ↦ hfac e,
      ← ENNReal.ofReal_prod_of_nonneg (fun e _ ↦ correlatedEdgeProb_nonneg (p e.1) ρe _ _)]
    congr 1; rw [correlatedBernoulliWeight_def,
      Finset.prod_subtype (nonDiagSym2Finset V) (fun _ ↦ mem_nonDiagSym2Finset_iff)]
    exact Finset.prod_congr rfl fun e _ ↦ by
      dsimp only [bH]
      by_cases h1 : e.1 ∈ H₁.edgeSet <;> by_cases h2 : e.1 ∈ H₂.edgeSet <;>
        simp only [h1, h2, decide_true, decide_false]
  · rintro ⟨hG₁, hG₂, hmap⟩
    set Φ : Ω → SimpleGraph V × SimpleGraph V := fun ω ↦ (G₁ ω, G₂ ω)
    have hΦ : Measurable Φ := hG₁.prodMk hG₂
    have hcanon := isCorrelatedBernoulliPair_fst_snd (V := V) p ρe
    refine ⟨hG₁, hG₂, ?_, fun e he ↦ ⟨?_, ?_⟩, fun e he ↦ ?_⟩
    · rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S sets hsets
      let Y : {e : Sym2 V // ¬ e.IsDiag} → SimpleGraph V × SimpleGraph V → Bool × Bool :=
        fun e x ↦ (@decide (e.1 ∈ x.1.edgeSet) (Classical.propDecidable _),
          @decide (e.1 ∈ x.2.edgeSet) (Classical.propDecidable _))
      have hpre : (⋂ e ∈ S, (fun ω ↦ Y e (Φ ω)) ⁻¹' sets e) = Φ ⁻¹' (⋂ e ∈ S, Y e ⁻¹' sets e) := by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage]
      change P (⋂ e ∈ S, (fun ω ↦ Y e (Φ ω)) ⁻¹' sets e) =
        ∏ e ∈ S, P ((fun ω ↦ Y e (Φ ω)) ⁻¹' sets e)
      rw [hpre, ← Measure.map_apply hΦ (Set.toFinite _).measurableSet, hmap,
        hcanon.2.2.1.measure_inter_preimage_eq_mul S hsets]
      exact Finset.prod_congr rfl fun e _ ↦ by
        rw [← hmap, Measure.map_apply hΦ (Set.toFinite _).measurableSet]; rfl
    · have := (hcanon.2.2.2.1 e he).1
      rwa [← hmap, map_measureReal_apply hΦ (Set.toFinite _).measurableSet] at this
    · have := (hcanon.2.2.2.1 e he).2
      rwa [← hmap, map_measureReal_apply hΦ (Set.toFinite _).measurableSet] at this
    · have := hcanon.2.2.2.2 e he
      rwa [← hmap, map_measureReal_apply hΦ (Set.toFinite _).measurableSet] at this

/-- If `(G₁, G₂)` satisfies `IsCorrelatedBernoulliPair P p ρe G₁ G₂`, $\mu \notin \{0, 1\}$, and
`heterogeneityCorr p = 1`, then almost surely `G₁ ω = G₂ ω` under `P`. -/
theorem IsCorrelatedBernoulliPair.ae_eq_of_heterogeneityCorr_eq_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Type*} [Fintype V] {p : Sym2 V → unitInterval} {ρe : unitInterval}
    {G₁ G₂ : Ω → SimpleGraph V} (h : IsCorrelatedBernoulliPair P p ρe G₁ G₂)
    (hμ0 : bernoulliMean p ≠ 0) (hμ1 : bernoulliMean p ≠ 1) (hρh : heterogeneityCorr p = 1) :
    ∀ᵐ ω ∂P, G₁ ω = G₂ ω := by
  obtain ⟨hG₁, hG₂, hmap⟩ := isCorrelatedBernoulliPair_iff_map_eq.mp h
  have hae : ∀ᵐ x ∂P.map (fun ω ↦ (G₁ ω, G₂ ω)), x.1 = x.2 := by
    rw [hmap]; exact Papers.arxiv_2103_00624.ae_eq_of_heterogeneityCorr_eq_one hμ0 hμ1 hρh ρe
  exact ae_of_ae_map (hG₁.prodMk hG₂).aemeasurable hae

/-- If `(G₁, G₂)` satisfies `IsCorrelatedBernoulliPair P p ρe G₁ G₂`, $\mu \notin \{0, 1\}$, and
`heterogeneityCorr p = 1`, then almost surely `G₁ ω` and `G₂ ω` are isomorphic under `P`. -/
theorem IsCorrelatedBernoulliPair.ae_nonempty_iso_of_heterogeneityCorr_eq_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Type*} [Fintype V] {p : Sym2 V → unitInterval} {ρe : unitInterval}
    {G₁ G₂ : Ω → SimpleGraph V} (h : IsCorrelatedBernoulliPair P p ρe G₁ G₂)
    (hμ0 : bernoulliMean p ≠ 0) (hμ1 : bernoulliMean p ≠ 1) (hρh : heterogeneityCorr p = 1) :
    ∀ᵐ ω ∂P, Nonempty (G₁ ω ≃g G₂ ω) :=
  (h.ae_eq_of_heterogeneityCorr_eq_one hμ0 hμ1 hρh).mono fun _ hx ↦ hx ▸ ⟨Iso.refl⟩

end PairCharacterization

/-! ### 3. Hierarchical `[0, 1]`-distribution moments and mixtures -/

section Hierarchical

/-- Mean $\mu_F = \int_{[0, 1]} x \, dF(x)$ of a measure `F` on `unitInterval`. -/
noncomputable def unitDistMean (F : Measure unitInterval) : ℝ := ∫ x, (x : ℝ) ∂F

theorem unitDistMean_def (F : Measure unitInterval) : unitDistMean F = ∫ x, (x : ℝ) ∂F := rfl

/-- Variance $\sigma_F^2 = \int_{[0, 1]} (x - \mu_F)^2 \, dF(x)$ of `F` on `unitInterval`. -/
noncomputable def unitDistVar (F : Measure unitInterval) : ℝ :=
  ∫ x, ((x : ℝ) - unitDistMean F) ^ 2 ∂F

theorem unitDistVar_def (F : Measure unitInterval) :
    unitDistVar F = ∫ x, ((x : ℝ) - unitDistMean F) ^ 2 ∂F := rfl

/-- Heterogeneity correlation $\varrho_F = \sigma_F^2 / (\mu_F (1 - \mu_F))$ of `F`. -/
noncomputable def unitDistHeterogeneityCorr (F : Measure unitInterval) : ℝ :=
  unitDistVar F / (unitDistMean F * (1 - unitDistMean F))

theorem unitDistHeterogeneityCorr_def (F : Measure unitInterval) :
    unitDistHeterogeneityCorr F = unitDistVar F / (unitDistMean F * (1 - unitDistMean F)) := rfl

private lemma integrable_of_continuous_unitInterval {F : Measure unitInterval}
    [IsFiniteMeasure F] {g : unitInterval → ℝ} (hg : Continuous g) : Integrable g F :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

/-- For any probability measure `F` on `unitInterval`, `unitDistMean F ∈ [0, 1]`. -/
theorem unitDistMean_mem_Icc (F : Measure unitInterval) [IsProbabilityMeasure F] :
    unitDistMean F ∈ Set.Icc 0 1 := by
  rw [unitDistMean_def]; exact ⟨integral_nonneg fun x ↦ x.2.1, (integral_mono
    (integrable_of_continuous_unitInterval continuous_subtype_val) (integrable_const 1)
    fun x ↦ x.2.2).trans_eq (by simp)⟩

/-- `unitDistVar F` is always nonnegative. -/
theorem unitDistVar_nonneg (F : Measure unitInterval) : 0 ≤ unitDistVar F :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Second-moment identity $\int_{[0, 1]} x^2 \, dF(x) - \mu_F^2 = \sigma_F^2$. -/
theorem unitDistVar_eq (F : Measure unitInterval) [IsProbabilityMeasure F] :
    ∫ x, (x : ℝ) ^ 2 ∂F - (unitDistMean F) ^ 2 = unitDistVar F := by
  rw [unitDistVar_def]; simp_rw [sub_sq]
  rw [integral_add (integrable_of_continuous_unitInterval (g := fun x : unitInterval ↦
      (x : ℝ) ^ 2 - 2 * (x : ℝ) * unitDistMean F) (by fun_prop)) (integrable_const _),
    integral_sub (integrable_of_continuous_unitInterval (g := fun x : unitInterval ↦ (x : ℝ) ^ 2)
      (by fun_prop)) (integrable_of_continuous_unitInterval (g := fun x : unitInterval ↦
      2 * (x : ℝ) * unitDistMean F) (by fun_prop))]
  have hlin : (fun x : unitInterval ↦ 2 * (x : ℝ) * unitDistMean F) =
      fun x : unitInterval ↦ (2 * unitDistMean F) * (x : ℝ) := funext fun _ ↦ by ring
  rw [hlin, integral_const_mul, integral_const, probReal_univ, one_smul, ← unitDistMean_def]; ring

/-- Upper bound $\sigma_F^2 \le \mu_F (1 - \mu_F)$ on `unitInterval`. -/
theorem unitDistVar_le_mul_one_sub (F : Measure unitInterval) [IsProbabilityMeasure F] :
    unitDistVar F ≤ unitDistMean F * (1 - unitDistMean F) := by
  linarith [unitDistVar_eq F, unitDistMean_def F, integral_mono
    (integrable_of_continuous_unitInterval (F := F) (g := fun x : unitInterval ↦ (x : ℝ) ^ 2)
      (by fun_prop))
    (integrable_of_continuous_unitInterval (F := F) continuous_subtype_val)
    fun x ↦ by nlinarith [x.2.1, x.2.2]]

/-- Whenever $\mu_F \notin \{0, 1\}$, `unitDistHeterogeneityCorr F` lies in `[0, 1]`. -/
theorem unitDistHeterogeneityCorr_mem_Icc {F : Measure unitInterval} [IsProbabilityMeasure F]
    (hμ0 : unitDistMean F ≠ 0) (hμ1 : unitDistMean F ≠ 1) :
    unitDistHeterogeneityCorr F ∈ Set.Icc 0 1 := by
  have hIcc := unitDistMean_mem_Icc F
  have hd : 0 < unitDistMean F * (1 - unitDistMean F) :=
    mul_pos (lt_of_le_of_ne hIcc.1 (Ne.symm hμ0)) (sub_pos.mpr (lt_of_le_of_ne hIcc.2 hμ1))
  rw [unitDistHeterogeneityCorr_def]
  exact ⟨div_nonneg (unitDistVar_nonneg F) hd.le,
    (div_le_one hd).mpr (unitDistVar_le_mul_one_sub F)⟩

/-- Unconditional identity $\mu_F - \int x^2 \, dF = \mu_F (1 - \mu_F)(1 - \varrho_F)$ valid for
every probability measure `F` on `unitInterval` (including when $\mu_F \in \{0, 1\}$). -/
theorem unitDistMean_sub_integral_sq (F : Measure unitInterval) [IsProbabilityMeasure F] :
    unitDistMean F - ∫ x, (x : ℝ) ^ 2 ∂F =
      unitDistMean F * (1 - unitDistMean F) * (1 - unitDistHeterogeneityCorr F) := by
  have h1 : unitDistMean F - ∫ x, (x : ℝ) ^ 2 ∂F =
      unitDistMean F * (1 - unitDistMean F) - unitDistVar F := by
    linarith [unitDistVar_eq F,
      show unitDistMean F * (1 - unitDistMean F) = unitDistMean F - unitDistMean F ^ 2 by ring]
  rw [h1, unitDistHeterogeneityCorr_def]; set d : ℝ := unitDistMean F * (1 - unitDistMean F)
  by_cases hd : d = 0
  · have hv0 : unitDistVar F = 0 := by linarith [unitDistVar_nonneg F, unitDistVar_le_mul_one_sub F]
    rw [hd, hv0]; ring
  · rw [mul_sub, mul_one, mul_div_cancel₀ _ hd]

private lemma measurable_correlatedBernoulliWeight {V : Type*} [Fintype V] (ρe : unitInterval)
    (G₁ G₂ : SimpleGraph V) :
    Measurable (fun p : Sym2 V → unitInterval ↦ correlatedBernoulliWeight p ρe G₁ G₂) := by
  classical
  have hw : (fun p : Sym2 V → unitInterval ↦ correlatedBernoulliWeight p ρe G₁ G₂) = fun p ↦
      ∏ e ∈ nonDiagSym2Finset V,
        correlatedEdgeProb (p e) ρe (decide (e ∈ G₁.edgeSet)) (decide (e ∈ G₂.edgeSet)) :=
    funext fun p ↦ correlatedBernoulliWeight_def p ρe G₁ G₂
  rw [hw]; refine Finset.measurable_prod (nonDiagSym2Finset V) fun e _ ↦ ?_
  have hm : Measurable (fun q : unitInterval ↦
      correlatedEdgeProb q ρe (decide (e ∈ G₁.edgeSet)) (decide (e ∈ G₂.edgeSet))) := by
    cases decide (e ∈ G₁.edgeSet) <;> cases decide (e ∈ G₂.edgeSet) <;>
      simp only [correlatedEdgeProb_true_true, correlatedEdgeProb_true_false,
        correlatedEdgeProb_false_true, correlatedEdgeProb_false_false] <;> fun_prop
  exact hm.comp (measurable_pi_apply e)

/-- Measurability of the parameter-to-measure kernel `p ↦ correlatedBernoulliMeasure V p ρe`. -/
@[fun_prop]
theorem measurable_correlatedBernoulliMeasure (V : Type*) [Fintype V] (ρe : unitInterval) :
    Measurable (fun p : Sym2 V → unitInterval ↦ correlatedBernoulliMeasure V p ρe) := by
  classical
  have hEq : (fun p : Sym2 V → unitInterval ↦ correlatedBernoulliMeasure V p ρe) = fun p ↦
      ∑ x : SimpleGraph V × SimpleGraph V,
        ENNReal.ofReal (correlatedBernoulliWeight p ρe x.1 x.2) • Measure.dirac x :=
    funext fun p ↦ correlatedBernoulliMeasure_def V p ρe
  rw [hEq]; exact Finset.measurable_fun_sum Finset.univ fun x _ ↦ Measurable.smul_measure
    (ENNReal.measurable_ofReal.comp (measurable_correlatedBernoulliWeight ρe x.1 x.2)) _

/-- Hierarchical correlated Bernoulli random graph measure induced by independent `[0, 1]`-valued
edge-parameter priors `F : Sym2 V → Measure unitInterval` and edge correlation `ρe`. -/
noncomputable def hierarchicalCorrelatedBernoulliMeasure (V : Type*) [Fintype V]
    (F : Sym2 V → Measure unitInterval) (ρe : unitInterval) :
    Measure (SimpleGraph V × SimpleGraph V) :=
  (Measure.pi F).bind (fun p ↦ correlatedBernoulliMeasure V p ρe)

theorem hierarchicalCorrelatedBernoulliMeasure_def (V : Type*) [Fintype V]
    (F : Sym2 V → Measure unitInterval) (ρe : unitInterval) :
    hierarchicalCorrelatedBernoulliMeasure V F ρe =
      (Measure.pi F).bind (fun p ↦ correlatedBernoulliMeasure V p ρe) := rfl

theorem hierarchicalCorrelatedBernoulliMeasure_apply {V : Type*} [Fintype V]
    (F : Sym2 V → Measure unitInterval) (ρe : unitInterval)
    (A : Set (SimpleGraph V × SimpleGraph V)) :
    hierarchicalCorrelatedBernoulliMeasure V F ρe A =
      ∫⁻ p, correlatedBernoulliMeasure V p ρe A ∂(Measure.pi F) := by
  rw [hierarchicalCorrelatedBernoulliMeasure_def, Measure.bind_apply (Set.toFinite A).measurableSet
    (measurable_correlatedBernoulliMeasure V ρe).aemeasurable]

/-- `hierarchicalCorrelatedBernoulliMeasure V F ρe` is a probability measure when every `F e` is. -/
instance instIsProbabilityMeasureHierarchicalCorrelatedBernoulliMeasure (V : Type*) [Fintype V]
    (F : Sym2 V → Measure unitInterval) [∀ e, IsProbabilityMeasure (F e)] (ρe : unitInterval) :
    IsProbabilityMeasure (hierarchicalCorrelatedBernoulliMeasure V F ρe) := by
  refine ⟨?_⟩; rw [hierarchicalCorrelatedBernoulliMeasure_apply]; simp

/-- Singleton real probability under `hierarchicalCorrelatedBernoulliMeasure V F ρe` as an
expectation of `correlatedBernoulliWeight` under `Measure.pi F`. -/
theorem hierarchicalCorrelatedBernoulliMeasure_real_singleton {V : Type*} [Fintype V]
    (F : Sym2 V → Measure unitInterval) (ρe : unitInterval)
    (x : SimpleGraph V × SimpleGraph V) :
    (hierarchicalCorrelatedBernoulliMeasure V F ρe).real {x} =
      ∫ p, correlatedBernoulliWeight p ρe x.1 x.2 ∂(Measure.pi F) := by
  rw [measureReal_def, hierarchicalCorrelatedBernoulliMeasure_apply]
  simp_rw [correlatedBernoulliMeasure_singleton]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun p ↦ correlatedBernoulliWeight_nonneg p ρe x.1 x.2)
    (measurable_correlatedBernoulliWeight ρe x.1 x.2).aestronglyMeasurable).symm

end Hierarchical

end Papers.arxiv_2103_00624
