module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lyuben Lichev, "The giant component after
   percolation of product graphs", arXiv:2103.07325v3, https://arxiv.org/abs/2103.07325, DOI:
   https://doi.org/10.1002/jgt.22758. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07325.SubcriticalShells

import Papers.arxiv_2103_07325.ExplorationDomination
import Papers.arxiv_2103_07325.SlicePercolation

/-!
# Subcritical Largest-Component Upper Bound for Percolation on Product Graphs

Completion of the subcritical bond percolation proof for Cartesian box products of bounded-degree
graphs (`main.tex`, Theorem 1.1(a) and Section 3), proved under
standard Lean axioms.

## Main declarations

- `tendsto_bondMeasure_ncard_bondClusterClosure_subcritical`: exponential decay of high-degree
  open-cluster closure size at `p = (1 - ε) / d̄`.
- `tendsto_bondMeasure_largestComponentOrder_subcritical_of_maxDegree_le`: subcritical
  largest-component upper bound under bounded factor maximum degrees and connectedness.
- `tendsto_bondMeasure_largestComponentOrder_subcritical`: subcritical largest-component theorem
  under bounded factor maximum degrees and polynomial edge-isoperimetric lower bounds.
- `tendsto_bondMeasure_largestComponentOrder_subcritical_hypercubeFactors`,
  `tendsto_bondMeasure_largestComponentOrder_subcritical_heterogeneousFactors`,
  `tendsto_bondMeasure_largestComponentOrder_subcritical_boundedPathFactors`: specializations to the
  binary hypercube `Q_n`, general heterogeneous path products, and bounded-length path products.

## Source correspondence

`main.tex` (`arXiv:2103.07325v3`): Section 1.2 Theorem 1.1(a)
(lines 154–160) and Section 3 (lines 271–308).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_07325

open Filter MeasureTheory ProbabilityTheory Set
open scoped Finset ENNReal

private lemma discreteMeasurableSpace_pi_bool (α : Type*) [Finite α] :
    DiscreteMeasurableSpace (α → Bool) :=
  ⟨fun _ ↦ measurableSpace_pi_bool_eq_top (ι := α) ▸ trivial⟩

private lemma measureReal_lt_le_div_integral {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : ∀ ω, 0 ≤ f ω) {T : ℝ} (hT : 0 < T) :
    P.real {ω | T < f ω} ≤ (∫ ω, f ω ∂P) / T := by
  classical
  rw [le_div_iff₀ hT]
  let E : Set Ω := {ω | T < f ω}
  have hpt : ∀ ω, E.indicator (fun _ ↦ T) ω ≤ f ω := fun ω ↦ by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]; exact (hω : T < f ω).le
    · rw [Set.indicator_of_notMem hω]; exact hf ω
  have hint : (∫ ω, E.indicator (fun _ ↦ T) ω ∂P) ≤ ∫ ω, f ω ∂P :=
    integral_mono Integrable.of_finite Integrable.of_finite hpt
  rwa [integral_indicator_const _ .of_discrete, smul_eq_mul] at hint

private lemma tendsto_linear_mul_exp_neg_zero {A B a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (A + B * (n : ℝ)) * Real.exp (-a * (n : ℝ))) atTop (nhds 0) := by
  have hupper : ∀ᶠ n : ℕ in atTop,
      |(A + B * (n : ℝ)) * Real.exp (-a * (n : ℝ))| ≤ (4 * (|A| + |B|) / a ^ 2) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hexp_ge : (a * (n : ℝ)) ^ 2 / 4 ≤ Real.exp (a * (n : ℝ)) := by
      have h2 := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (a * (n : ℝ) / 2)) 2
      have h3 : Real.exp (a * (n : ℝ) / 2) ^ 2 = Real.exp (a * (n : ℝ)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      nlinarith [sq_nonneg (a * (n : ℝ) / 2)]
    have hexp_le : Real.exp (-a * (n : ℝ)) ≤ 4 / (a ^ 2 * (n : ℝ) ^ 2) := by
      rw [show -a * (n : ℝ) = -(a * (n : ℝ)) by ring, Real.exp_neg]
      exact (inv_anti₀ (by positivity) hexp_ge).trans_eq (by field_simp [ha.ne', hn_pos.ne'])
    have habs_lin : |A + B * (n : ℝ)| ≤ (|A| + |B|) * (n : ℝ) :=
      (abs_add_le A (B * (n : ℝ))).trans
        (by rw [abs_mul, abs_of_pos hn_pos, add_mul]; nlinarith [abs_nonneg A])
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul habs_lin hexp_le (Real.exp_pos _).le (by positivity)).trans_eq
      (by field_simp [ha.ne', hn_pos.ne'])
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (by simpa only [Real.norm_eq_abs] using hupper)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))

/-- Asymptotic concentration of the high-degree open-cluster closure `bondClusterClosure`:
as `n → ∞`, the probability that `|(SimpleGraph.piBoxProd (G n)).bondClusterClosure U ω|` exceeds
`exp (-ε ^ 2 * n / (9 * C ^ 2)) * |V(G_n)|` tends to `0`. -/
theorem tendsto_bondMeasure_ncard_bondClusterClosure_subcritical
    {C : ℕ} {V : ∀ n : ℕ, Fin n → Type*}
    [∀ n j, Fintype (V n j)] [∀ n j, DecidableEq (V n j)]
    (G : ∀ n : ℕ, ∀ j : Fin n, SimpleGraph (V n j))
    [∀ n j, DecidableRel (G n j).Adj]
    (hconn : ∀ n j, (G n j).Connected)
    (hedge : ∀ n j, (G n j).edgeSet.Nonempty)
    (hmax : ∀ n j, (G n j).maxDegree ≤ C)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n : ℕ ↦
      let H := SimpleGraph.piBoxProd (G n)
      let p := clampedUnitProb ((1 - ε) / H.averageDegree)
      let U : Set (∀ j : Fin n, V n j) := {v | (1 + ε / 2) * H.averageDegree ≤ (H.degree v : ℝ)}
      (H.bondMeasure p).real
        {ω | Real.exp (-ε ^ 2 * (n : ℝ) / (9 * (C : ℝ) ^ 2)) *
            (Fintype.card (∀ j : Fin n, V n j) : ℝ) <
          ((bondClusterClosure H U ω).ncard : ℝ)})
      atTop (nhds 0) := by
  have hC_pos : (0 : ℝ) < (C : ℝ) :=
    Nat.cast_pos.mpr (one_le_of_maxDegree_le (n := 1) le_rfl (hedge 1) (hmax 1))
  let a : ℝ := ε ^ 2 / (72 * (C : ℝ) ^ 2)
  have hbound : ∀ᶠ n : ℕ in atTop,
      (let H := SimpleGraph.piBoxProd (G n)
       let p := clampedUnitProb ((1 - ε) / H.averageDegree)
       let U : Set (∀ j : Fin n, V n j) := {v | (1 + ε / 2) * H.averageDegree ≤ (H.degree v : ℝ)}
       (H.bondMeasure p).real
         {ω | Real.exp (-ε ^ 2 * (n : ℝ) / (9 * (C : ℝ) ^ 2)) *
             (Fintype.card (∀ j : Fin n, V n j) : ℝ) <
           ((bondClusterClosure H U ω).ncard : ℝ)}) ≤
        (1 + (2 * (C : ℝ) / ε) * (n : ℝ)) * Real.exp (-a * (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only
    let H := SimpleGraph.piBoxProd (G n)
    let p := clampedUnitProb ((1 - ε) / H.averageDegree)
    let U : Set (∀ j : Fin n, V n j) := {v | (1 + ε / 2) * H.averageDegree ≤ (H.degree v : ℝ)}
    have _ : DiscreteMeasurableSpace (H.edgeSet → Bool) :=
      discreteMeasurableSpace_pi_bool H.edgeSet
    let N : ℝ := (Fintype.card (∀ j : Fin n, V n j) : ℝ)
    have hN_pos : 0 < N := lt_of_lt_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ n) <| by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        (Nat.cast_le (α := ℝ)).mpr (two_pow_le_card_pi_of_edgeSet_nonempty (hedge n))
    let T : ℝ := Real.exp (-ε ^ 2 * (n : ℝ) / (9 * (C : ℝ) ^ 2)) * N
    have hT_pos : 0 < T := mul_pos (Real.exp_pos _) hN_pos
    have hU_card : (U.ncard : ℝ) ≤ Real.exp (-ε ^ 2 * (n : ℝ) / (8 * (C : ℝ) ^ 2)) * N := by
      have hfilt : U.ncard = #(Finset.univ.filter fun v : ∀ j : Fin n, V n j ↦
          (1 + ε / 2) * H.averageDegree ≤ (H.degree v : ℝ)) := by
        classical
        rw [Set.ncard_eq_toFinset_card']; congr 1; ext v; simp [U]
      rw [hfilt]
      exact card_filter_degree_piBoxProd_ge_add_half_le_exp hn (G n) (hconn n) (hedge n)
        (hmax n) hε0.le
    have hexp_div :
        Real.exp (-ε ^ 2 * (n : ℝ) / (8 * (C : ℝ) ^ 2)) * N / T = Real.exp (-a * (n : ℝ)) := by
      dsimp only [T, a]
      rw [mul_div_mul_right _ _ hN_pos.ne', ← Real.exp_sub]
      congr 1; field_simp [hC_pos.ne']; ring
    refine (measureReal_lt_le_div_integral (H.bondMeasure p)
      (fun ω ↦ Nat.cast_nonneg ((bondClusterClosure H U ω).ncard)) hT_pos).trans ?_
    rw [div_le_iff₀ hT_pos]
    calc
      (∫ ω, ((bondClusterClosure H U ω).ncard : ℝ) ∂H.bondMeasure p)
        ≤ (1 + 2 * (C : ℝ) * (n : ℝ) / ε) *
            (Real.exp (-ε ^ 2 * (n : ℝ) / (8 * (C : ℝ) ^ 2)) * N) :=
          (integral_ncard_bondClusterClosure_piBoxProd_subcritical_le
            (G n) (hconn n) (hedge n) (hmax n) hε0 hε1).trans
            (mul_le_mul_of_nonneg_left hU_card (by positivity))
      _ = (1 + (2 * (C : ℝ) / ε) * (n : ℝ)) * Real.exp (-a * (n : ℝ)) * T := by
          rw [← hexp_div, mul_assoc _ _ T, div_mul_cancel₀ _ hT_pos.ne']; ring
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound
    (tendsto_linear_mul_exp_neg_zero (by positivity))

private lemma largestComponentOrder_dichotomy {W : Type*} [Finite W] [Nonempty W]
    (H : SimpleGraph W) (U : Set W) (ω : H.edgeSet → Bool) :
    (H.bondOpenGraph ω).largestComponentOrder ≤ (bondClusterClosure H U ω).ncard ∨
      ∃ v ∉ U, Disjoint (H.bondCluster ω v) U ∧
        (H.bondOpenGraph ω).largestComponentOrder = (H.bondCluster ω v).ncard := by
  obtain ⟨c, hc⟩ := (H.bondOpenGraph ω).exists_connectedComponent_ncard_eq_largestComponentOrder
  induction c using SimpleGraph.ConnectedComponent.ind with | h v =>
  have hsupp : ((H.bondOpenGraph ω).connectedComponentMk v).supp = H.bondCluster ω v := by
    ext x
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
      SimpleGraph.mem_bondCluster]
    exact ⟨SimpleGraph.Reachable.symm, SimpleGraph.Reachable.symm⟩
  rw [hsupp] at hc
  by_cases hdisj : Disjoint (H.bondCluster ω v) U
  · exact Or.inr ⟨v, fun hvU ↦ Set.disjoint_left.mp hdisj (H.self_mem_bondCluster ω v) hvU,
      hdisj, hc.symm⟩
  · obtain ⟨u, huv, huU⟩ := Set.not_disjoint_iff.mp hdisj
    exact Or.inl (hc ▸ Set.ncard_le_ncard
      (bondCluster_subset_bondClusterClosure huU huv) (Set.toFinite _))

private lemma sqrt_le_exp_subcritical {C n : ℕ} (hC1 : 1 ≤ C) {Nn : ℝ} (h2pow : (2 : ℝ) ^ n ≤ Nn)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Real.sqrt Nn ≤ Real.exp (-ε ^ 2 * (n : ℝ) / (9 * (C : ℝ) ^ 2)) * Nn := by
  have hNn_pos : 0 < Nn := lt_of_lt_of_le (by positivity) h2pow
  set s : ℝ := Real.sqrt Nn
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hNn_pos
  have hs_sq : s * s = Nn := Real.mul_self_sqrt hNn_pos.le
  let epos : ℝ := Real.exp ((Real.log 2 / 2) * (n : ℝ))
  have hepos_le_s : epos ≤ s := (mul_self_le_mul_self_iff (Real.exp_pos _).le hs_pos.le).mpr <| by
    rwa [show epos * epos = (2 : ℝ) ^ n by
      dsimp only [epos]; rw [← Real.exp_add, show (Real.log 2 / 2) * (n : ℝ) +
        (Real.log 2 / 2) * (n : ℝ) = (n : ℝ) * Real.log 2 by ring, Real.exp_nat_mul,
        Real.exp_log zero_lt_two], hs_sq]
  have hs_le_exp2 : s ≤ Real.exp (-(Real.log 2 / 2) * (n : ℝ)) * Nn := by
    have hprod_one : Real.exp (-(Real.log 2 / 2) * (n : ℝ)) * epos = 1 := by
      dsimp only [epos]; rw [← Real.exp_add]; simp
    calc
      s = Real.exp (-(Real.log 2 / 2) * (n : ℝ)) * (epos * s) := by
          rw [← mul_assoc, hprod_one, one_mul]
      _ ≤ Real.exp (-(Real.log 2 / 2) * (n : ℝ)) * Nn := by
          rw [← hs_sq]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hepos_le_s hs_pos.le) (Real.exp_pos _).le
  refine hs_le_exp2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hNn_pos.le)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.add_one_le_exp (-Real.log 2)
    rw [Real.exp_neg, Real.exp_log zero_lt_two] at h; linarith
  have hC_ge : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC1
  have hfrac : ε ^ 2 / (9 * (C : ℝ) ^ 2) ≤ 1 / 9 :=
    (div_le_div_of_nonneg_right (by nlinarith : ε ^ 2 ≤ 1) (by positivity)).trans
      (one_div_le_one_div_of_le (by positivity) (by nlinarith : (9 : ℝ) ≤ 9 * (C : ℝ) ^ 2))
  have hmul := mul_le_mul_of_nonneg_right
    (by linarith : ε ^ 2 / (9 * (C : ℝ) ^ 2) ≤ Real.log 2 / 2) (Nat.cast_nonneg n)
  linarith [show -ε ^ 2 * (n : ℝ) / (9 * (C : ℝ) ^ 2) = -(ε ^ 2 / (9 * (C : ℝ) ^ 2) * (n : ℝ)) by
    ring, show -(Real.log 2 / 2) * (n : ℝ) = -(Real.log 2 / 2 * (n : ℝ)) by ring]

private lemma lowDegree_threshold_eventually_le {C : ℕ} (hC1 : 1 ≤ C)
    {N : ℕ → ℕ} (hN2 : ∀ n, 2 ^ n ≤ N n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let φ₂ : ℝ := binSubcritRate (ε / 2)
    ∀ᶠ n : ℕ in atTop,
      ((max 2 ⌈4 * Real.log (N n : ℝ) / φ₂⌉₊ : ℕ) : ℝ) ≤
        Real.exp (-ε ^ 2 * (n : ℝ) / (9 * (C : ℝ) ^ 2)) * (N n : ℝ) := by
  intro φ₂
  have hφ₂ : 0 < φ₂ := binSubcritRate_pos (by linarith) (by linarith)
  let M₀ : ℝ := max 4 (2 * (1 - 8 * Real.log (φ₂ / 16) / φ₂))
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop (M₀ ^ 2)]
    with n hn_M₀
  set Nn : ℝ := (N n : ℝ)
  have h2pow : (2 : ℝ) ^ n ≤ Nn := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr (hN2 n)
  have hNn_pos : 0 < Nn := lt_of_lt_of_le (by positivity) h2pow
  set s : ℝ := Real.sqrt Nn
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hNn_pos
  have hs_sq : s * s = Nn := Real.mul_self_sqrt hNn_pos.le
  have hs_ge_M₀ : M₀ ≤ s := (mul_self_le_mul_self_iff
    (le_trans (by norm_num) (le_max_left 4 _)) hs_pos.le).mpr (by nlinarith [hn_M₀, h2pow])
  refine (?_ : ((max 2 ⌈4 * Real.log Nn / φ₂⌉₊ : ℕ) : ℝ) ≤ s).trans
    (sqrt_le_exp_subcritical hC1 h2pow hε0 hε1)
  rw [Nat.cast_max, Nat.cast_ofNat]
  refine max_le (le_trans (by norm_num) ((le_max_left 4 _).trans hs_ge_M₀)) ?_
  have hlog_Nn : Real.log Nn = 2 * Real.log s := by
    rw [← hs_sq, Real.log_mul hs_pos.ne' hs_pos.ne']; ring
  have hlog_s : Real.log s ≤ (φ₂ / 16) * s - Real.log (φ₂ / 16) := by
    have h1 := Real.log_le_sub_one_of_pos (mul_pos (by positivity : 0 < φ₂ / 16) hs_pos)
    rw [Real.log_mul (by positivity) hs_pos.ne'] at h1; linarith
  rcases le_or_gt (4 * Real.log Nn / φ₂) 0 with hle | hgt
  · rw [Nat.ceil_eq_zero.mpr hle, Nat.cast_zero]; exact hs_pos.le
  · refine (Nat.ceil_lt_add_one hgt.le).le.trans ?_
    rw [hlog_Nn, show 4 * (2 * Real.log s) / φ₂ = 8 * Real.log s / φ₂ by ring]
    have hm := mul_le_mul_of_nonneg_left hlog_s (by positivity : 0 ≤ 8 / φ₂)
    have hsimp : (8 / φ₂) * ((φ₂ / 16) * s - Real.log (φ₂ / 16)) =
        s / 2 - 8 * Real.log (φ₂ / 16) / φ₂ := by field_simp [hφ₂.ne']; ring
    rw [hsimp] at hm
    linarith [(le_max_right 4 _).trans hs_ge_M₀,
      show 8 * Real.log s / φ₂ = (8 / φ₂) * Real.log s by ring]

private lemma bondMeasure_real_exists_disjoint_subcritical_le {n : ℕ}
    {V : Fin n → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (hconn : ∀ j, (G j).Connected) (hedge : ∀ j, (G j).edgeSet.Nonempty)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let H := SimpleGraph.piBoxProd G
    let p := clampedUnitProb ((1 - ε) / H.averageDegree)
    let U : Set (∀ j, V j) := {v | (1 + ε / 2) * H.averageDegree ≤ (H.degree v : ℝ)}
    let k₀ : ℕ := max 2 ⌈4 * Real.log (Fintype.card (∀ j, V j) : ℝ) / binSubcritRate (ε / 2)⌉₊
    (H.bondMeasure p).real {ω | ∃ v ∉ U, Disjoint (H.bondCluster ω v) U ∧
      k₀ ≤ (H.bondCluster ω v).ncard} ≤ (1 / 2 : ℝ) ^ n := by
  dsimp only
  let p := clampedUnitProb ((1 - ε) / (SimpleGraph.piBoxProd G).averageDegree)
  let U : Set (∀ j, V j) :=
    {v | (1 + ε / 2) * (SimpleGraph.piBoxProd G).averageDegree ≤
      ((SimpleGraph.piBoxProd G).degree v : ℝ)}
  let φ₂ : ℝ := binSubcritRate (ε / 2)
  have hφ₂_pos : 0 < φ₂ := binSubcritRate_pos (by linarith) (by linarith)
  let N : ℝ := (Fintype.card (∀ j, V j) : ℝ)
  let k₀ : ℕ := max 2 ⌈4 * Real.log N / φ₂⌉₊
  let D : ℕ := ⌊(1 + ε / 2) * (SimpleGraph.piBoxProd G).averageDegree⌋₊
  have hdeg_D : ∀ v ∉ U,
      @SimpleGraph.degree _ (SimpleGraph.piBoxProd G) v (Subtype.fintype _) ≤ D := fun v hv ↦ by
    have hnc := @SimpleGraph.ncard_neighborSet _ (SimpleGraph.piBoxProd G) v (Subtype.fintype _)
    have hv' : ¬ (1 + ε / 2) * (SimpleGraph.piBoxProd G).averageDegree ≤
        (((SimpleGraph.piBoxProd G).neighborSet v).ncard : ℝ) := by
      simpa only [U, Set.mem_ofPred_eq, ← (SimpleGraph.piBoxProd G).ncard_neighborSet v] using hv
    rw [← hnc]; exact Nat.le_floor (le_of_not_ge hv')
  have hpD_le : (p : ℝ) * (D : ℝ) ≤ 1 - ε / 2 := by
    have hD_le := Nat.floor_le (mul_nonneg (by linarith : 0 ≤ 1 + ε / 2)
      (SimpleGraph.piBoxProd G).averageDegree_nonneg)
    have hpdbar := subcritical_prob_mul_averageDegree_le G hconn hedge hε0 hε1
    have h1 : (p : ℝ) * (D : ℝ) ≤ (1 - ε) * (1 + ε / 2) :=
      (by linarith [mul_le_mul_of_nonneg_left hD_le p.2.1] :
        (p : ℝ) * (D : ℝ) ≤ ((p : ℝ) * (SimpleGraph.piBoxProd G).averageDegree) *
          (1 + ε / 2)).trans (mul_le_mul_of_nonneg_right hpdbar (by linarith))
    nlinarith [sq_nonneg ε]
  have hdom :=
    bondMeasure_real_exists_disjoint_ncard_bondCluster_le (SimpleGraph.piBoxProd G) p hdeg_D k₀
  have hbgw := gwTreeMeasure_real_le_gwTotalProgeny_binomial_le_exp_div_two
    (ε := ε / 2) (k := k₀) (by linarith) (by linarith) hpD_le (le_max_left 2 _)
  have h2pow : (2 : ℝ) ^ n ≤ N := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ)).mpr (two_pow_le_card_pi_of_edgeSet_nonempty hedge)
  have hN_pos : 0 < N := lt_of_lt_of_le (by positivity) h2pow
  have hexp_le : Real.exp (-(k₀ : ℝ) * φ₂ / 2) ≤ (N ^ 2)⁻¹ := by
    have hk_ge : 4 * Real.log N / φ₂ ≤ (k₀ : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 2 _))
    have hm := mul_le_mul_of_nonneg_right hk_ge (by positivity : 0 ≤ φ₂ / 2)
    have hsimp : (4 * Real.log N / φ₂) * (φ₂ / 2) = 2 * Real.log N := by
      field_simp [hφ₂_pos.ne']; ring
    have hexp_2log : Real.exp (-(2 * Real.log N)) = (N ^ 2)⁻¹ := by
      rw [Real.exp_neg, show (2 : ℝ) * Real.log N = ((2 : ℕ) : ℝ) * Real.log N by norm_num,
        Real.exp_nat_mul, Real.exp_log hN_pos]
    exact (Real.exp_le_exp.mpr (by linarith)).trans_eq hexp_2log
  have hUc_le : (Uᶜ.ncard : ℝ) ≤ N := Nat.cast_le.mpr
    (by simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ Uᶜ) (Set.toFinite _))
  exact (hdom.trans (mul_le_mul hUc_le (hbgw.trans hexp_le) measureReal_nonneg hN_pos.le)).trans <|
    (by field_simp [hN_pos.ne'] : N * (N ^ 2)⁻¹ = N⁻¹).le.trans <|
      (inv_anti₀ (by positivity) h2pow).trans_eq (by rw [one_div, inv_pow])

/-- **Subcritical largest-component bound for Cartesian box products under bounded maximum
degrees**: for any sequence of finite connected graphs `G n j` (`j : Fin n`) with nonempty edge
sets and maximum degree at most `C`, and any `ε ∈ (0, 1)`, at percolation probability
`p_n = clampedUnitProb ((1 - ε) / d̄)` the largest open connected component of
`SimpleGraph.piBoxProd (G n)` has order at most `exp (-ε ^ 2 * n / (9 * C ^ 2)) * |V(G_n)|`
asymptotically almost surely as `n → ∞`. -/
theorem tendsto_bondMeasure_largestComponentOrder_subcritical_of_maxDegree_le
    {C : ℕ} {V : ∀ n : ℕ, Fin n → Type*}
    [∀ n j, Fintype (V n j)] [∀ n j, DecidableEq (V n j)]
    (G : ∀ n : ℕ, ∀ j : Fin n, SimpleGraph (V n j))
    [∀ n j, DecidableRel (G n j).Adj]
    (hconn : ∀ n j, (G n j).Connected)
    (hedge : ∀ n j, (G n j).edgeSet.Nonempty)
    (hmax : ∀ n j, (G n j).maxDegree ≤ C)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Filter.Tendsto (fun n : ℕ ↦
      ((SimpleGraph.piBoxProd (G n)).bondMeasure
        (clampedUnitProb ((1 - ε) / (SimpleGraph.piBoxProd (G n)).averageDegree))).real
        {ω | (((SimpleGraph.piBoxProd (G n)).bondOpenGraph ω).largestComponentOrder : ℝ) ≤
          Real.exp (-ε ^ 2 * (n : ℝ) / (9 * (C : ℝ) ^ 2)) *
            (Fintype.card (∀ j : Fin n, V n j) : ℝ)})
      Filter.atTop (nhds 1) := by
  have hC1 : 1 ≤ C := one_le_of_maxDegree_le (n := 1) le_rfl (hedge 1) (hmax 1)
  have hk₀_le := lowDegree_threshold_eventually_le hC1
    (fun n ↦ two_pow_le_card_pi_of_edgeSet_nonempty (hedge n)) hε0 hε1
  let eHigh : ℕ → ℝ := fun n ↦
    let H := SimpleGraph.piBoxProd (G n)
    let p := clampedUnitProb ((1 - ε) / H.averageDegree)
    let U : Set (∀ j : Fin n, V n j) := {v | (1 + ε / 2) * H.averageDegree ≤ (H.degree v : ℝ)}
    (H.bondMeasure p).real
      {ω | Real.exp (-ε ^ 2 * (n : ℝ) / (9 * (C : ℝ) ^ 2)) *
          (Fintype.card (∀ j : Fin n, V n j) : ℝ) < ((bondClusterClosure H U ω).ncard : ℝ)}
  have htend_high : Tendsto eHigh atTop (nhds 0) :=
    tendsto_bondMeasure_ncard_bondClusterClosure_subcritical G hconn hedge hmax hε0 hε1
  have htend_low : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hlower : ∀ᶠ n : ℕ in atTop,
      1 - (eHigh n + (1 / 2 : ℝ) ^ n) ≤
        ((SimpleGraph.piBoxProd (G n)).bondMeasure
          (clampedUnitProb ((1 - ε) / (SimpleGraph.piBoxProd (G n)).averageDegree))).real
          {ω | (((SimpleGraph.piBoxProd (G n)).bondOpenGraph ω).largestComponentOrder : ℝ) ≤
            Real.exp (-ε ^ 2 * (n : ℝ) / (9 * (C : ℝ) ^ 2)) *
              (Fintype.card (∀ j : Fin n, V n j) : ℝ)} := by
    filter_upwards [hk₀_le] with n hk₀_n
    let H := SimpleGraph.piBoxProd (G n)
    let p := clampedUnitProb ((1 - ε) / H.averageDegree)
    let U : Set (∀ j : Fin n, V n j) := {v | (1 + ε / 2) * H.averageDegree ≤ (H.degree v : ℝ)}
    let k₀ : ℕ := max 2 ⌈4 * Real.log (Fintype.card (∀ j : Fin n, V n j) : ℝ) /
      binSubcritRate (ε / 2)⌉₊
    have _ : DiscreteMeasurableSpace (H.edgeSet → Bool) :=
      discreteMeasurableSpace_pi_bool H.edgeSet
    have _ : Nonempty (∀ j : Fin n, V n j) := ⟨fun j ↦ Classical.choice (hconn n j).nonempty⟩
    let T : ℝ := Real.exp (-ε ^ 2 * (n : ℝ) / (9 * (C : ℝ) ^ 2)) *
      (Fintype.card (∀ j : Fin n, V n j) : ℝ)
    let Good : Set (H.edgeSet → Bool) :=
      {ω | ((H.bondOpenGraph ω).largestComponentOrder : ℝ) ≤ T}
    let BadL : Set (H.edgeSet → Bool) :=
      {ω | ∃ v ∉ U, Disjoint (H.bondCluster ω v) U ∧ k₀ ≤ (H.bondCluster ω v).ncard}
    have hcompl_sub : Goodᶜ ⊆ {ω | T < ((bondClusterClosure H U ω).ncard : ℝ)} ∪ BadL :=
      fun ω hω ↦ by
        simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
        exact (largestComponentOrder_dichotomy H U ω).imp
          (fun hcl ↦ hω.trans_le (Nat.cast_le.mpr hcl))
          (fun ⟨v, hvU, hdisj, hcard⟩ ↦
            ⟨v, hvU, hdisj, (Nat.cast_lt.mp (hk₀_n.trans_lt (hcard ▸ hω))).le⟩)
    have hcompl_prob : (H.bondMeasure p).real Goodᶜ ≤ eHigh n + (1 / 2 : ℝ) ^ n :=
      ((measureReal_mono hcompl_sub).trans (measureReal_union_le _ BadL)).trans
        (add_le_add le_rfl
          (bondMeasure_real_exists_disjoint_subcritical_le (G n) (hconn n) (hedge n) hε0 hε1))
    have hcompl_eq : (H.bondMeasure p).real Goodᶜ = 1 - (H.bondMeasure p).real Good := by
      rw [measureReal_compl .of_discrete, (probReal_univ : (H.bondMeasure p).real Set.univ = 1)]
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub (htend_high.add htend_low)) tendsto_const_nhds hlower
    (Eventually.of_forall fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)

/-- **Subcritical largest-component bound under the bounded-degree and polynomial isoperimetric
factor setup**: if each finite graph `G n j` (`j : Fin n`) has nonempty edge set, maximum degree at
most `C`, and edge-isoperimetric constant at least `n ^ (-γ)`, then for every `ε ∈ (0, 1)` and
`p_n = clampedUnitProb ((1 - ε) / d̄)`, `L_1(G_p) ≤ exp (-ε ^ 2 * n / (9 * C ^ 2)) * |V(G_n)|`
asymptotically almost surely as `n → ∞`. -/
theorem tendsto_bondMeasure_largestComponentOrder_subcritical
    {C : ℕ} {γ : ℝ} {V : ∀ n : ℕ, Fin n → Type*}
    [∀ n j, Fintype (V n j)] [∀ n j, DecidableEq (V n j)]
    (G : ∀ n : ℕ, ∀ j : Fin n, SimpleGraph (V n j))
    [∀ n j, DecidableRel (G n j).Adj]
    (hedge : ∀ n j, (G n j).edgeSet.Nonempty)
    (hmax : ∀ n j, (G n j).maxDegree ≤ C)
    (hiso : ∀ n : ℕ, ∀ j : Fin n, (n : ℝ) ^ (-γ) ≤ (G n j).edgeIsoperimetricConst)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Filter.Tendsto (fun n : ℕ ↦
      ((SimpleGraph.piBoxProd (G n)).bondMeasure
        (clampedUnitProb ((1 - ε) / (SimpleGraph.piBoxProd (G n)).averageDegree))).real
        {ω | (((SimpleGraph.piBoxProd (G n)).bondOpenGraph ω).largestComponentOrder : ℝ) ≤
          Real.exp (-ε ^ 2 * (n : ℝ) / (9 * (C : ℝ) ^ 2)) *
            (Fintype.card (∀ j : Fin n, V n j) : ℝ)})
      Filter.atTop (nhds 1) := by
  have hconn : ∀ n j, (G n j).Connected := fun n j ↦ by
    have _ : Nontrivial (V n j) := nontrivial_of_edgeSet_nonempty (hedge n j)
    exact (G n j).edgeIsoperimetricConst_pos_iff_connected.mp
      ((Real.rpow_pos_of_pos (Nat.cast_pos.mpr j.pos) (-γ)).trans_le (hiso n j))
  exact tendsto_bondMeasure_largestComponentOrder_subcritical_of_maxDegree_le
    G hconn hedge hmax hε0 hε1

/-- **Subcritical largest-component bound on the $n$-dimensional binary hypercube**
(`hypercubeFactors n`): for every `ε ∈ (0, 1)`, bond percolation at density `(1 - ε) / n` on the
$n$-dimensional hypercube leaves every open connected component of order at most
`exp (-ε ^ 2 * n / 9) * 2 ^ n` asymptotically almost surely as `n → ∞`. -/
theorem tendsto_bondMeasure_largestComponentOrder_subcritical_hypercubeFactors
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Filter.Tendsto (fun n : ℕ ↦
      ((SimpleGraph.piBoxProd (hypercubeFactors n)).bondMeasure
        (clampedUnitProb ((1 - ε) / (n : ℝ)))).real
        {ω | (((SimpleGraph.piBoxProd (hypercubeFactors n)).bondOpenGraph ω).largestComponentOrder :
            ℝ) ≤
          Real.exp (-ε ^ 2 * (n : ℝ) / 9) * (2 : ℝ) ^ n})
      Filter.atTop (nhds 1) := by
  classical
  have hmain := tendsto_bondMeasure_largestComponentOrder_subcritical_of_maxDegree_le
    (C := 1) hypercubeFactors connected_hypercubeFactors edgeSet_nonempty_hypercubeFactors
    (fun n j ↦ (maxDegree_hypercubeFactors n j).le) hε0 hε1
  refine hmain.congr fun n ↦ ?_
  have hdbar : (SimpleGraph.piBoxProd (hypercubeFactors n)).averageDegree = (n : ℝ) := by
    apply le_antisymm
    · simpa using averageDegree_piBoxProd_le_mul (hypercubeFactors n)
        (connected_hypercubeFactors n) (fun j ↦ (maxDegree_hypercubeFactors n j).le)
    · exact natCast_le_averageDegree_piBoxProd (hypercubeFactors n)
        (connected_hypercubeFactors n) (edgeSet_nonempty_hypercubeFactors n)
  have hcard : (Fintype.card (Fin n → Fin 2) : ℝ) = (2 : ℝ) ^ n := by simp
  have hexp : -ε ^ 2 * (n : ℝ) / (9 * ((1 : ℕ) : ℝ) ^ 2) = -ε ^ 2 * (n : ℝ) / 9 := by norm_num
  rw [hdbar, hcard, hexp]

/-- **Subcritical largest-component bound on non-regular path-product graphs**
(`heterogeneousFactors`): for any sequence of path-length profiles `m : ∀ n : ℕ, Fin n → ℕ` and
`ε ∈ (0, 1)`, subcritical bond percolation at density `(1 - ε) / d̄` on
`SimpleGraph.piBoxProd (heterogeneousFactors (m n))` leaves every open connected component of order
at most `exp (-ε ^ 2 * n / 36) * |V(G_n)|` asymptotically almost surely as `n → ∞`. -/
theorem tendsto_bondMeasure_largestComponentOrder_subcritical_heterogeneousFactors
    (m : ∀ n : ℕ, Fin n → ℕ)
    [∀ n j, DecidableRel (heterogeneousFactors (m n) j).Adj]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Filter.Tendsto (fun n : ℕ ↦
      ((SimpleGraph.piBoxProd (heterogeneousFactors (m n))).bondMeasure
        (clampedUnitProb
          ((1 - ε) / (SimpleGraph.piBoxProd (heterogeneousFactors (m n))).averageDegree))).real
        {ω | (((SimpleGraph.piBoxProd (heterogeneousFactors (m n))).bondOpenGraph
            ω).largestComponentOrder : ℝ) ≤
          Real.exp (-ε ^ 2 * (n : ℝ) / 36) *
            (Fintype.card (∀ j : Fin n, Fin (m n j + 2)) : ℝ)})
      Filter.atTop (nhds 1) := by
  have hmain := tendsto_bondMeasure_largestComponentOrder_subcritical_of_maxDegree_le
    (C := 2) (fun n ↦ heterogeneousFactors (m n))
    (fun n ↦ connected_heterogeneousFactors (m n))
    (fun n ↦ edgeSet_nonempty_heterogeneousFactors (m n))
    (fun n j ↦ maxDegree_heterogeneousFactors_le (m n) j) hε0 hε1
  refine hmain.congr fun n ↦ ?_
  have hexp : -ε ^ 2 * (n : ℝ) / (9 * ((2 : ℕ) : ℝ) ^ 2) = -ε ^ 2 * (n : ℝ) / 36 := by norm_num
  rw [hexp]

/-- **Subcritical largest-component bound on bounded-length heterogeneous path-product graphs**:
for any profile `m : ∀ n : ℕ, Fin n → ℕ` satisfying `m n j + 2 ≤ n` for all `n ≥ 2` and
`j : Fin n`, applying `tendsto_bondMeasure_largestComponentOrder_subcritical` with `C = 2` and
`γ = 1` shows that subcritical bond percolation at density `(1 - ε) / d̄` on
`SimpleGraph.piBoxProd (heterogeneousFactors (m n))` leaves every open connected component of order
at most `exp (-ε ^ 2 * n / 36) * |V(G_n)|` asymptotically almost surely as `n → ∞`. -/
theorem tendsto_bondMeasure_largestComponentOrder_subcritical_boundedPathFactors
    (m : ∀ n : ℕ, Fin n → ℕ)
    (hm : ∀ n : ℕ, 2 ≤ n → ∀ j : Fin n, m n j + 2 ≤ n)
    [∀ n j, DecidableRel (heterogeneousFactors (m n) j).Adj]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Filter.Tendsto (fun n : ℕ ↦
      ((SimpleGraph.piBoxProd (heterogeneousFactors (m n))).bondMeasure
        (clampedUnitProb
          ((1 - ε) / (SimpleGraph.piBoxProd (heterogeneousFactors (m n))).averageDegree))).real
        {ω | (((SimpleGraph.piBoxProd (heterogeneousFactors (m n))).bondOpenGraph
            ω).largestComponentOrder : ℝ) ≤
          Real.exp (-ε ^ 2 * (n : ℝ) / 36) *
            (Fintype.card (∀ j : Fin n, Fin (m n j + 2)) : ℝ)})
      Filter.atTop (nhds 1) := by
  classical
  let m' : ∀ n : ℕ, Fin n → ℕ := fun n ↦ if 2 ≤ n then m n else fun _ ↦ 0
  have hiso : ∀ n : ℕ, ∀ j : Fin n,
      (n : ℝ) ^ (-(1 : ℝ)) ≤ (heterogeneousFactors (m' n) j).edgeIsoperimetricConst :=
    fun n j ↦ by
    rw [Real.rpow_neg_one]; by_cases hn2 : 2 ≤ n
    · have hmn : m' n j + 2 ≤ n := by simp only [m', hn2, ↓reduceIte]; exact hm n hn2 j
      exact (inv_anti₀ (by positivity) (by exact_mod_cast hmn)).trans
        (edgeIsoperimetricConst_heterogeneousFactors_ge (m' n) j)
    · have hm0 : m' n j = 0 := by simp [m', hn2]
      rw [heterogeneousFactors_apply, hm0, zero_add, SimpleGraph.pathGraph_two_eq_top,
        SimpleGraph.edgeIsoperimetricConst_top_fin_two]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast j.pos)
  have hmain := tendsto_bondMeasure_largestComponentOrder_subcritical (C := 2) (γ := 1)
    (fun n ↦ heterogeneousFactors (m' n))
    (fun n ↦ edgeSet_nonempty_heterogeneousFactors (m' n))
    (fun n j ↦ maxDegree_heterogeneousFactors_le (m' n) j) hiso hε0 hε1
  have hexp : ∀ n : ℕ,
      -ε ^ 2 * (n : ℝ) / (9 * ((2 : ℕ) : ℝ) ^ 2) = -ε ^ 2 * (n : ℝ) / 36 := fun _ ↦ by norm_num
  simp_rw [hexp] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn2
  let term (f : Fin n → ℕ) [∀ j, DecidableEq (Fin (f j + 2))]
      [∀ j, DecidableRel (heterogeneousFactors f j).Adj] : ℝ :=
    ((SimpleGraph.piBoxProd (heterogeneousFactors f)).bondMeasure
      (clampedUnitProb
        ((1 - ε) / (SimpleGraph.piBoxProd (heterogeneousFactors f)).averageDegree))).real
      {ω | (((SimpleGraph.piBoxProd (heterogeneousFactors f)).bondOpenGraph
          ω).largestComponentOrder : ℝ) ≤
        Real.exp (-ε ^ 2 * (n : ℝ) / 36) * (Fintype.card (∀ j : Fin n, Fin (f j + 2)) : ℝ)}
  have hcongr : ∀ {f g : Fin n → ℕ}
      [decf : ∀ j, DecidableEq (Fin (f j + 2))] [decg : ∀ j, DecidableEq (Fin (g j + 2))]
      [instf : ∀ j, DecidableRel (heterogeneousFactors f j).Adj]
      [instg : ∀ j, DecidableRel (heterogeneousFactors g j).Adj],
      f = g → term f = term g := by
    rintro f g decf decg instf instg rfl
    obtain rfl := Subsingleton.elim decf decg
    obtain rfl := Subsingleton.elim instf instg
    rfl
  exact hcongr (ite_eq_left_iff.mpr fun h ↦ absurd hn2 h)

end Papers.arxiv_2103_07325

end
