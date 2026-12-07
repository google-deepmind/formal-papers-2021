module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lyuben Lichev, "The giant component after
   percolation of product graphs", arXiv:2103.07325v3, https://arxiv.org/abs/2103.07325, DOI:
   https://doi.org/10.1002/jgt.22758. Original paper copyright (c) 2021 Lyuben Lichev, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07325.PolynomialCells
public import Papers.arxiv_2103_07325.Subcritical

/-!
# Supercritical Giant Component and Main Sharp-Threshold Theorem for Product Graphs

Completion of the supercritical bond-percolation proof (`main.tex`
lines 504–538, Theorem 1.1(b)) and combined sharp-threshold Theorem 1.1 (`main.tex`
lines 154–160) of Lyuben Lichev, *The giant component after percolation of product graphs*
(`arXiv:2103.07325v3`), proved under standard Lean axioms.

## Main declarations

- `tendsto_bondMeasure_largestComponentOrder_supercritical`: Theorem 1.1(b),
  existence of $c_1(\varepsilon, \gamma, C) > 0$ such that $L_1(G_p) \ge c_1 |V(G)|$ a.a.s. at
  $p = (1 + \varepsilon) / \overline{d}$.
- `main_theorem`: full Theorem 1.1, combining parts (a) and (b).
- `tendsto_bondMeasure_largestComponentOrder_supercritical_hypercubeFactors`,
  `main_theorem_hypercubeFactors`: Ajtai–Komlós–Szemerédi (1982) hypercube specialization.
- `tendsto_bondMeasure_largestComponentOrder_supercritical_boundedPathFactors`,
  `main_theorem_boundedPathFactors`, `alternatingPathProfile`,
  `exists_nonregular_product_sharp_threshold`: non-regular heterogeneous path-product
  specializations and concrete joint non-vacuity witness.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_07325

open SimpleGraph Filter MeasureTheory ProbabilityTheory Set
open scoped Finset ENNReal unitInterval

/-! ### 1. Combinatorial and Asymptotic Helpers for Balanced-Cut Merging -/

section SupercriticalHelpers

private lemma discreteMeasurableSpace_pi_bool (α : Type*) [Finite α] :
    DiscreteMeasurableSpace (α → Bool) :=
  ⟨fun _ ↦ measurableSpace_pi_bool_eq_top (ι := α) ▸ trivial⟩

private lemma measureReal_lt_le_div_integral' {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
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
  have hint := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite hpt
  rwa [integral_indicator_const _ .of_discrete, smul_eq_mul] at hint

private lemma ncard_neighborSet_piBoxProd_le' {n : ℕ} {V : Fin n → Type*}
    [∀ j, Fintype (V j)] (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    {C : ℕ} (hmax : ∀ j, (G j).maxDegree ≤ C) (v : ∀ j, V j) :
    ((piBoxProd G).neighborSet v).ncard ≤ C * n := by
  rw [ncard_neighborSet_piBoxProd]
  calc ∑ i : Fin n, ((G i).neighborSet (v i)).ncard
      = ∑ i : Fin n, (G i).degree (v i) := by simp only [ncard_neighborSet]
    _ ≤ ∑ _i : Fin n, C :=
        Finset.sum_le_sum fun i _ ↦ ((G i).degree_le_maxDegree (v i)).trans (hmax i)
    _ = C * n := by simp [mul_comm]

private lemma ncard_bipartite_double_count {W : Type*} [Finite W] (H : SimpleGraph W)
    {S U : Set W} {M D : ℕ}
    (hS : ∀ v ∈ S, M ≤ (H.neighborSet v ∩ U).ncard)
    (hD : ∀ u ∈ U, (H.neighborSet u).ncard ≤ D) :
    S.ncard * M ≤ D * U.ncard := by
  classical
  let _ := Fintype.ofFinite W
  let Sf := S.toFinset; let Uf := U.toFinset
  let P := (Sf ×ˢ Uf).filter fun p ↦ H.Adj p.1 p.2
  have hrow : Sf.card * M ≤ P.card := by
    have heq : P = Sf.biUnion fun v ↦ (Uf.filter (H.Adj v)).image (Prod.mk v) := by
      ext ⟨v, u⟩; simp [P, and_assoc]
    rw [heq, Finset.card_biUnion fun v₁ _ v₂ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, heq'⟩
      exact hne (Prod.mk.inj heq').1.symm]
    calc Sf.card * M = ∑ _v ∈ Sf, M := by simp
      _ ≤ ∑ v ∈ Sf, ((Uf.filter (H.Adj v)).image (Prod.mk v)).card :=
        Finset.sum_le_sum fun v hv ↦ by
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
          have hfilt : Uf.filter (H.Adj v) = (H.neighborSet v ∩ U).toFinset := by
            ext u; simp [Uf, H.mem_neighborSet, and_comm]
          rw [hfilt, ← Set.ncard_eq_toFinset_card']
          exact hS v (Set.mem_toFinset.mp hv)
  have hcol : P.card ≤ D * Uf.card := by
    have heq : P = Uf.biUnion fun u ↦ (Sf.filter fun v ↦ H.Adj v u).image (fun v ↦ (v, u)) := by
      ext ⟨v, u⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
        Prod.mk.injEq]
      exact ⟨fun ⟨⟨hv, hu⟩, hadj⟩ ↦ ⟨u, hu, v, ⟨hv, hadj⟩, rfl, rfl⟩,
        fun ⟨_, hu, _, ⟨hv, hadj⟩, rfl, rfl⟩ ↦ ⟨⟨hv, hu⟩, hadj⟩⟩
    rw [heq]
    calc (Uf.biUnion fun u ↦ (Sf.filter fun v ↦ H.Adj v u).image (fun v ↦ (v, u))).card
        ≤ ∑ u ∈ Uf, ((Sf.filter fun v ↦ H.Adj v u).image (fun v ↦ (v, u))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ u ∈ Uf, (H.neighborSet u).toFinset.card := Finset.sum_le_sum fun u _ ↦
          Finset.card_image_le.trans (Finset.card_le_card fun v hv ↦ by
            rw [Set.mem_toFinset, H.mem_neighborSet]; exact (Finset.mem_filter.mp hv).2.symm)
      _ ≤ ∑ _u ∈ Uf, D := Finset.sum_le_sum fun u hu ↦ by
          rw [← Set.ncard_eq_toFinset_card']; exact hD u (Set.mem_toFinset.mp hu)
      _ = D * Uf.card := by simp [mul_comm]
  simpa only [Sf, Uf, ← Set.ncard_eq_toFinset_card'] using hrow.trans hcol

private lemma ncard_edges_touching_set_le {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] {D : ℕ} (hmax : H.maxDegree ≤ D) (T : Set W) :
    {e : H.edgeSet | ∃ z ∈ T, z ∈ (e : Sym2 W)}.ncard ≤ D * T.ncard := by
  classical
  let Tf := T.toFinset
  let B : Finset (Sym2 W) := Tf.biUnion fun z ↦ (H.neighborFinset z).image fun w ↦ s(z, w)
  have hsub : Subtype.val '' {e : H.edgeSet | ∃ z ∈ T, z ∈ (e : Sym2 W)} ⊆ (B : Set (Sym2 W)) := by
    rintro _ ⟨⟨e, he⟩, ⟨z, hzT, hze⟩, rfl⟩
    refine Sym2.ind (fun a b hab hmem ↦ ?_) e he hze
    rw [H.mem_edgeSet] at hab
    simp only [B, Tf, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image,
      Finset.mem_coe, Set.mem_toFinset, mem_neighborFinset]
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · exact ⟨z, hzT, b, hab, rfl⟩
    · exact ⟨z, hzT, a, hab.symm, Sym2.eq_swap⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  calc (Subtype.val '' {e : H.edgeSet | ∃ z ∈ T, z ∈ (e : Sym2 W)}).ncard
      ≤ (B : Set (Sym2 W)).ncard := Set.ncard_le_ncard hsub B.finite_toSet
    _ = B.card := Set.ncard_coe_finset B
    _ ≤ ∑ z ∈ Tf, ((H.neighborFinset z).image fun w ↦ s(z, w)).card := Finset.card_biUnion_le
    _ ≤ ∑ z ∈ Tf, (H.neighborFinset z).card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ ≤ ∑ _z ∈ Tf, D := Finset.sum_le_sum fun z _ ↦ by
        rw [card_neighborFinset_eq_degree]; exact (H.degree_le_maxDegree z).trans hmax
    _ = D * T.ncard := by simp [Tf, mul_comm, Set.ncard_eq_toFinset_card']

private lemma ncard_edgeSet_boundary_eq {W : Type*} (H : SimpleGraph W) (U : Set W) :
    {e : H.edgeSet | (e : Sym2 W) ∈ H.edgeBoundarySet U}.ncard =
      (H.edgeBoundarySet U).ncard := by
  have himg : Subtype.val '' {e : H.edgeSet | (e : Sym2 W) ∈ H.edgeBoundarySet U} =
      H.edgeBoundarySet U := by
    ext e; refine ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ hx, fun he ↦ ?_⟩
    have hedge : e ∈ H.edgeSet := by
      refine Sym2.ind (fun u v huv ↦ ?_) e he
      rw [mem_edgeBoundarySet_mk] at huv; exact H.mem_edgeSet.mpr huv.1
    exact ⟨⟨e, hedge⟩, he, rfl⟩
  conv_rhs => rw [← himg]
  exact (Set.ncard_image_of_injective _ Subtype.val_injective).symm

private lemma one_sub_pow_le_exp_neg {x : ℝ} (hx1 : x ≤ 1) (m : ℕ) :
    (1 - x) ^ m ≤ Real.exp (-(x * (m : ℝ))) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by have := Real.add_one_le_exp (-x); linarith
  exact (pow_le_pow_left₀ (by linarith) h1 m).trans_eq
    (by rw [← Real.exp_nat_mul]; congr 1; ring)

private lemma tendsto_pow_mul_exp_neg_zero (m : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ m * Real.exp (-c * (n : ℝ))) atTop (nhds 0) := by
  let K : ℝ := ((m + 1).factorial : ℝ) / c ^ (m + 1)
  have hbound : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ m * Real.exp (-c * (n : ℝ)) ≤ K / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hser := Real.pow_div_factorial_le_exp (c * (n : ℝ)) (by positivity) (m + 1)
    have hexp_le : Real.exp (-c * (n : ℝ)) ≤ K / (n : ℝ) ^ (m + 1) := by
      rw [show -c * (n : ℝ) = -(c * (n : ℝ)) by ring, Real.exp_neg]
      have h1 : (n : ℝ) ^ (m + 1) / K ≤ Real.exp (c * (n : ℝ)) :=
        (by dsimp [K]; rw [div_div_eq_mul_div, mul_comm, ← mul_pow] :
          (n : ℝ) ^ (m + 1) / K = (c * (n : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ)).trans_le hser
      exact (inv_anti₀ (by dsimp [K]; positivity) h1).trans_eq
        (by dsimp [K]; field_simp [hc.ne', hn_pos.ne'])
    exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq
      (by rw [pow_succ']; field_simp [hn_pos.ne'])
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) hbound
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

private lemma eventually_le_of_tendsto_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (nhds 0))
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, f n ≤ δ :=
  ((tendsto_order.mp hf).2 δ hδ).mono fun _ h ↦ h.le

private lemma tendsto_exp_neg_exp_over_pow {c : ℝ} (hc : 0 < c) (m : ℕ) :
    Tendsto (fun n : ℕ ↦ Real.exp (-c * ((2 : ℝ) ^ n / (n : ℝ) ^ m))) atTop (nhds 0) := by
  let L₂ := Real.log 2
  have hL₂ : 0 < L₂ := Real.log_pos one_lt_two
  let c' := c * (L₂ ^ (m + 1) / ((m + 1).factorial : ℝ))
  have hc' : 0 < c' := by positivity
  have hbound : ∀ᶠ n : ℕ in atTop,
      Real.exp (-c * ((2 : ℝ) ^ n / (n : ℝ) ^ m)) ≤ Real.exp (-c' * (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h2pow : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * L₂) := by
      rw [Real.exp_nat_mul, Real.exp_log zero_lt_two]
    have hser := Real.pow_div_factorial_le_exp ((n : ℝ) * L₂) (by positivity) (m + 1)
    have hdiv : (L₂ ^ (m + 1) / ((m + 1).factorial : ℝ)) * (n : ℝ) ≤
        (2 : ℝ) ^ n / (n : ℝ) ^ m := by
      rw [h2pow, le_div_iff₀ (pow_pos hn_pos m)]
      exact (by rw [mul_pow, pow_succ']; ring :
        (L₂ ^ (m + 1) / ((m + 1).factorial : ℝ)) * (n : ℝ) * (n : ℝ) ^ m =
          ((n : ℝ) * L₂) ^ (m + 1) / ((m + 1).factorial : ℝ)).trans_le hser
    exact Real.exp_le_exp.mpr (by
      have hm := mul_le_mul_of_nonneg_left hdiv hc.le
      dsimp [c']; linarith only [hm])
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hbound
    (by
      simpa only [pow_zero, one_mul] using tendsto_pow_mul_exp_neg_zero 0 hc')

end SupercriticalHelpers

/-! ### 2. Balanced-Partition Conditional Failure Bound (Cases 1 and 2) -/

section BalancedPartitionMerger

private lemma inv_pow_div_two_le_edgeIsoperimetricConst {n g : ℕ} (hn : 1 ≤ n)
    {V : Fin n → Type*} [∀ j, Finite (V j)] (G : ∀ j, SimpleGraph (V j))
    (hedge : ∀ j, (G j).edgeSet.Nonempty)
    (hiso : ∀ j : Fin n, ((n : ℝ) ^ g)⁻¹ ≤ (G j).edgeIsoperimetricConst) :
    ((n : ℝ) ^ g)⁻¹ / 2 ≤ (piBoxProd G).edgeIsoperimetricConst := by
  have hpow : (n : ℝ) ^ (-(g : ℝ)) = ((n : ℝ) ^ g)⁻¹ := by
    rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_natCast]
  exact hpow ▸ rpow_neg_div_two_le_edgeIsoperimetricConst_piBoxProd_of_edgeSet_nonempty
    hn G hedge fun j ↦ hpow.symm ▸ hiso j

private noncomputable abbrev balancedCutRate (ε C'k : ℝ) (C : ℕ) : ℝ :=
  min (ε ^ 2 * C'k / (384 * (C : ℝ) ^ 2)) (ε ^ 3 * C'k ^ 3 / (3072 * (C : ℝ) ^ 5))

private abbrev notReachableEvent {W : Type*} (H : SimpleGraph W) (ω₁ : H.edgeSet → Bool)
    (V₁ V₂ : Set W) : Set (H.edgeSet → Bool) :=
  {ω₂ | ¬ ∃ x ∈ V₁, ∃ y ∈ V₂, (H.bondOpenGraph (bondUnion ω₁ ω₂)).Reachable x y}

private lemma two_pow_le_fintype_card_cast {n : ℕ} {V : Fin n → Type*} [∀ j, Fintype (V j)]
    {G : ∀ j, SimpleGraph (V j)} (hedge : ∀ j, (G j).edgeSet.Nonempty) :
    (2 : ℝ) ^ n ≤ (Fintype.card (∀ j, V j) : ℝ) := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    (Nat.cast_le (α := ℝ)).mpr (two_pow_le_card_pi_of_edgeSet_nonempty hedge)

private lemma balanced_cut_case1_le {n C g : ℕ} (hC1 : 1 ≤ C) (hn2 : 2 ≤ n)
    {V : Fin n → Type*} [∀ j, Fintype (V j)]
    (G : ∀ j, SimpleGraph (V j)) (hedge : ∀ j, (G j).edgeSet.Nonempty)
    {ε C'k c_bad : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    (hC'k0 : 0 < C'k) (hC'k1 : C'k ≤ 1)
    (hn_M : ⌈4 / C'k⌉₊ ≤ n)
    (hn_2pow : 8 * (n : ℝ) ^ (g + 2) ≤ (2 : ℝ) ^ n)
    (hn_bad1 : (n : ℝ) ^ (g + 2) * Real.exp (-c_bad * (n : ℝ)) ≤ 1 / 4)
    (ω₁ : (piBoxProd G).edgeSet → Bool) {p₂ : unitInterval}
    (hp₂_ge : ε / (2 * (C : ℝ) * (n : ℝ)) ≤ (p₂ : ℝ))
    {BadVerts V₁ V₂ : Set (∀ j, V j)} (hdisj : Disjoint V₁ V₂)
    (hBad_card : (BadVerts.ncard : ℝ) ≤
      2 * Real.exp (-c_bad * (n : ℝ)) * (Fintype.card (∀ j, V j) : ℝ))
    (hGood_deg : ∀ w ∉ BadVerts,
      ⌈C'k * (n : ℝ)⌉₊ ≤ ((piBoxProd G).neighborSet w ∩ (V₁ ∪ V₂)).ncard)
    (hcase : (Fintype.card (∀ j, V j) : ℝ) / (n : ℝ) ^ (g + 2) ≤
      (((piBoxProd G).setClosedNeighborSet V₁ ∩
        (piBoxProd G).setClosedNeighborSet V₂).ncard : ℝ)) :
    ((piBoxProd G).bondMeasure p₂).real (notReachableEvent (piBoxProd G) ω₁ V₁ V₂) ≤
      Real.exp (-balancedCutRate ε C'k C *
        ((Fintype.card (∀ j, V j) : ℝ) / (n : ℝ) ^ (g + 3))) := by
  classical
  let H := piBoxProd G
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC1
  have hC1_r : (1 : ℝ) ≤ (C : ℝ) := Nat.one_le_cast.mpr hC1
  have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let N : ℝ := (Fintype.card (∀ j, V j) : ℝ)
  have h2pow_N : (2 : ℝ) ^ n ≤ N := two_pow_le_fintype_card_cast hedge
  have hN_pos : 0 < N := lt_of_lt_of_le (by positivity) h2pow_N
  let M_nbr : ℕ := ⌈C'k * (n : ℝ)⌉₊
  have hC'kn_ge4 : 4 ≤ C'k * (n : ℝ) := (div_le_iff₀' hC'k0).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn_M))
  have hM_half_ge : C'k / 4 * (n : ℝ) ≤ ((M_nbr / 2 : ℕ) : ℝ) := by
    have hnat : M_nbr ≤ 2 * (M_nbr / 2) + 1 := by omega
    have hdiv2 : C'k * (n : ℝ) ≤ 2 * ((M_nbr / 2 : ℕ) : ℝ) + 1 :=
      (Nat.le_ceil _).trans (by exact_mod_cast hnat)
    linarith only [hdiv2, hC'kn_ge4]
  let c₁_cut := ε ^ 2 * C'k / (384 * (C : ℝ) ^ 2)
  let c₂_cut := ε ^ 3 * C'k ^ 3 / (3072 * (C : ℝ) ^ 5)
  let c_cut := min c₁_cut c₂_cut
  let Inter := H.setClosedNeighborSet V₁ ∩ H.setClosedNeighborSet V₂
  let S := Inter \ BadVerts
  have h1 := bondMeasure_real_not_reachable_case1_le H ω₁ p₂ hdisj Set.sdiff_subset
    (M := M_nbr) fun w hw ↦ hGood_deg w hw.1.2
  have hr_ge : ε * C'k / (16 * (C : ℝ)) ≤ 1 - (1 - (p₂ : ℝ)) ^ (M_nbr / 2) := by
    have hp := one_sub_pow_ge_of_prob_ge (p := p₂) (p₀ := ε / (2 * (C : ℝ) * (n : ℝ)))
      (a := C'k / 4 * (n : ℝ)) (by positivity)
      ((div_le_one (by positivity)).mpr (by nlinarith only [hε1, hC1_r, hn2_r])) hp₂_ge
      (by positivity) ((by
        have hle : C'k / 4 * (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by nlinarith only [hC'k1, hn2_r]
        exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans
          ((by field_simp [hn_pos.ne'] : ε / (2 * (C : ℝ) * (n : ℝ)) * (2 * (n : ℝ)) =
            ε / (C : ℝ)).trans_le ((div_le_one hC_pos).mpr (by linarith only [hε1, hC1_r])))))
      hM_half_ge
    exact (by field_simp [hC_pos.ne', hn_pos.ne']; ring :
      ε * C'k / (16 * (C : ℝ)) =
        ε / (2 * (C : ℝ) * (n : ℝ)) * (C'k / 4 * (n : ℝ)) / 2).trans_le hp
  set q₁ := (1 - (1 - (p₂ : ℝ)) ^ (M_nbr / 2)) * (p₂ : ℝ)
  have hq₁_le1 : q₁ ≤ 1 :=
    (mul_le_of_le_one_left (unitInterval.nonneg p₂)
      (sub_le_self 1 (pow_nonneg (unitInterval.one_sub_nonneg p₂) _))).trans
      (unitInterval.le_one p₂)
  have hq₁_ge : (ε ^ 2 * C'k / (32 * (C : ℝ) ^ 2)) / (n : ℝ) ≤ q₁ :=
    (by field_simp [hC_pos.ne', hn_pos.ne']; ring :
      (ε ^ 2 * C'k / (32 * (C : ℝ) ^ 2)) / (n : ℝ) =
        (ε * C'k / (16 * (C : ℝ))) * (ε / (2 * (C : ℝ) * (n : ℝ)))).trans_le
      (mul_le_mul hr_ge hp₂_ge (by positivity)
        ((by positivity : 0 ≤ ε * C'k / (16 * (C : ℝ))).trans hr_ge))
  have hS_ge : N / (2 * (n : ℝ) ^ (g + 2)) ≤ (S.ncard : ℝ) := by
    have hdiff_nat : Inter.ncard ≤ S.ncard + BadVerts.ncard :=
      (Set.ncard_le_ncard (fun x hx ↦ if h : x ∈ BadVerts then Or.inr h else Or.inl ⟨hx, h⟩)
        (Set.toFinite _)).trans (Set.ncard_union_le S BadVerts)
    have hbad_half : (BadVerts.ncard : ℝ) ≤ N / (2 * (n : ℝ) ^ (g + 2)) := by
      rw [le_div_iff₀ (by positivity)]
      have hm := mul_le_mul_of_nonneg_right hBad_card (by positivity :
        0 ≤ 2 * (n : ℝ) ^ (g + 2))
      have hrhs : 2 * Real.exp (-c_bad * (n : ℝ)) * N * (2 * (n : ℝ) ^ (g + 2)) ≤ N :=
        (by ring : 2 * Real.exp (-c_bad * (n : ℝ)) * N * (2 * (n : ℝ) ^ (g + 2)) =
          4 * ((n : ℝ) ^ (g + 2) * Real.exp (-c_bad * (n : ℝ))) * N).trans_le
          ((mul_le_mul_of_nonneg_right (by linarith only [hn_bad1]) hN_pos.le).trans_eq
            (one_mul N))
      exact hm.trans hrhs
    have hdiff_r : (Inter.ncard : ℝ) ≤ (S.ncard : ℝ) + (BadVerts.ncard : ℝ) :=
      by exact_mod_cast hdiff_nat
    linarith only [hcase, hdiff_r, hbad_half,
      show N / (n : ℝ) ^ (g + 2) = 2 * (N / (2 * (n : ℝ) ^ (g + 2))) by
        field_simp [hn_pos.ne']]
  have hS3_ge : N / (12 * (n : ℝ) ^ (g + 2)) ≤ ((S.ncard / 3 : ℕ) : ℝ) := by
    have h4_le : 4 ≤ N / (2 * (n : ℝ) ^ (g + 2)) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hn_2pow, h2pow_N]
    have hnat : S.ncard ≤ 3 * (S.ncard / 3) + 2 := by omega
    have hcast : (S.ncard : ℝ) ≤ 3 * ((S.ncard / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast hnat
    linarith only [hS_ge, h4_le, hcast,
      show N / (2 * (n : ℝ) ^ (g + 2)) = 6 * (N / (12 * (n : ℝ) ^ (g + 2))) by
        field_simp [hn_pos.ne']; ring]
  refine (h1.trans (one_sub_pow_le_exp_neg hq₁_le1 (S.ncard / 3))).trans (Real.exp_le_exp.mpr ?_)
  have hprod := mul_le_mul hq₁_ge hS3_ge (by positivity)
    ((by positivity : 0 ≤ (ε ^ 2 * C'k / (32 * (C : ℝ) ^ 2)) / (n : ℝ)).trans hq₁_ge)
  have hiden : (ε ^ 2 * C'k / (32 * (C : ℝ) ^ 2)) / (n : ℝ) *
      (N / (12 * (n : ℝ) ^ (g + 2))) = c₁_cut * (N / (n : ℝ) ^ (g + 3)) := by
    dsimp [c₁_cut]; rw [pow_succ (n : ℝ) (g + 2)]; field_simp [hC_pos.ne', hn_pos.ne']; ring
  have hmin_le : c_cut * (N / (n : ℝ) ^ (g + 3)) ≤ c₁_cut * (N / (n : ℝ) ^ (g + 3)) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  linarith only [hprod, hiden, hmin_le]

private lemma balanced_cut_case2_le {n C g : ℕ} (hC1 : 1 ≤ C) (hn2 : 2 ≤ n)
    {V : Fin n → Type*} [∀ j, Fintype (V j)]
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (hedge : ∀ j, (G j).edgeSet.Nonempty) (hmax : ∀ j, (G j).maxDegree ≤ C)
    (hiso : ∀ j : Fin n, ((n : ℝ) ^ g)⁻¹ ≤ (G j).edgeIsoperimetricConst)
    {ε C'k c_bad : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    (hC'k0 : 0 < C'k) (hC'k1 : C'k ≤ 1)
    (hn_inter_v2 : 1 / (n : ℝ) ^ (g + 2) ≤ C'k / (12 * (C : ℝ)))
    (hn_clean : (C : ℝ) / (n : ℝ) + 2 * (C : ℝ) * (n : ℝ) ^ (g + 1) *
        Real.exp (-c_bad * (n : ℝ)) ≤ C'k / (48 * (C : ℝ)))
    (ω₁ : (piBoxProd G).edgeSet → Bool) {p₂ : unitInterval}
    (hp₂_ge : ε / (2 * (C : ℝ) * (n : ℝ)) ≤ (p₂ : ℝ))
    {BadVerts V₁ V₂ : Set (∀ j, V j)}
    (hV₂_le_V₁ : V₂.ncard ≤ V₁.ncard)
    (hV₂_ge : (C'k / (6 * (C : ℝ))) * (Fintype.card (∀ j, V j) : ℝ) ≤ (V₂.ncard : ℝ))
    (hBad_card : (BadVerts.ncard : ℝ) ≤
      2 * Real.exp (-c_bad * (n : ℝ)) * (Fintype.card (∀ j, V j) : ℝ))
    (hGood_deg : ∀ w ∉ BadVerts,
      ⌈C'k * (n : ℝ)⌉₊ ≤ ((piBoxProd G).neighborSet w ∩ (V₁ ∪ V₂)).ncard)
    (hInter_lt : (((piBoxProd G).setClosedNeighborSet V₁ ∩
      (piBoxProd G).setClosedNeighborSet V₂).ncard : ℝ) <
        (Fintype.card (∀ j, V j) : ℝ) / (n : ℝ) ^ (g + 2)) :
    ((piBoxProd G).bondMeasure p₂).real (notReachableEvent (piBoxProd G) ω₁ V₁ V₂) ≤
      Real.exp (-balancedCutRate ε C'k C *
        ((Fintype.card (∀ j, V j) : ℝ) / (n : ℝ) ^ (g + 3))) := by
  classical
  let H := piBoxProd G
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC1
  have hC1_r : (1 : ℝ) ≤ (C : ℝ) := Nat.one_le_cast.mpr hC1
  have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let N : ℝ := (Fintype.card (∀ j, V j) : ℝ)
  have h2pow_N : (2 : ℝ) ^ n ≤ N := two_pow_le_fintype_card_cast hedge
  have hN_pos : 0 < N := lt_of_lt_of_le (by positivity) h2pow_N
  let M_nbr : ℕ := ⌈C'k * (n : ℝ)⌉₊
  let c₁_cut := ε ^ 2 * C'k / (384 * (C : ℝ) ^ 2)
  let c₂_cut := ε ^ 3 * C'k ^ 3 / (3072 * (C : ℝ) ^ 5)
  let c_cut := min c₁_cut c₂_cut
  let Inter := H.setClosedNeighborSet V₁ ∩ H.setClosedNeighborSet V₂
  let U_mid := H.setClosedNeighborSet V₂ \ H.setClosedNeighborSet V₁
  have hU_mid_ge : (C'k / (12 * (C : ℝ))) * N ≤ (U_mid.ncard : ℝ) := by
    have hsub : V₂ \ Inter ⊆ U_mid := fun y ⟨hy₂, hyI⟩ ↦
      ⟨subset_setClosedNeighborSet H V₂ hy₂,
        fun hy₁ ↦ hyI ⟨hy₁, subset_setClosedNeighborSet H V₂ hy₂⟩⟩
    have hcov : V₂.ncard ≤ (V₂ \ Inter).ncard + Inter.ncard :=
      (Set.ncard_le_ncard (fun y hy ↦ if h : y ∈ Inter then Or.inr h else Or.inl ⟨hy, h⟩)
        (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have hcov_r : (V₂.ncard : ℝ) ≤ (U_mid.ncard : ℝ) + (Inter.ncard : ℝ) :=
      (by exact_mod_cast hcov : (V₂.ncard : ℝ) ≤ ((V₂ \ Inter).ncard : ℝ) + (Inter.ncard : ℝ))
        |>.trans (add_le_add
          (Nat.cast_le.mpr (Set.ncard_le_ncard hsub (Set.toFinite _))) le_rfl)
    have hI_le : (Inter.ncard : ℝ) ≤ (C'k / (12 * (C : ℝ))) * N :=
      hInter_lt.le.trans ((by ring : N / (n : ℝ) ^ (g + 2) =
        (1 / (n : ℝ) ^ (g + 2)) * N).trans_le (mul_le_mul_of_nonneg_right hn_inter_v2 hN_pos.le))
    linarith only [hV₂_ge, hcov_r, hI_le,
      show (C'k / (6 * (C : ℝ))) * N = 2 * ((C'k / (12 * (C : ℝ))) * N) by ring]
  have hU_compl_ge : (C'k / (12 * (C : ℝ))) * N ≤ (U_midᶜ.ncard : ℝ) := by
    have hV₁_sub : V₁ ⊆ U_midᶜ := fun x hx₁ hxU ↦
      hxU.2 (subset_setClosedNeighborSet H V₁ hx₁)
    have hV₁_ge : (V₂.ncard : ℝ) ≤ (U_midᶜ.ncard : ℝ) :=
      Nat.cast_le.mpr (hV₂_le_V₁.trans (Set.ncard_le_ncard hV₁_sub (Set.toFinite _)))
    linarith only [hV₂_ge, hV₁_ge, show (C'k / (12 * (C : ℝ))) * N ≤
      (C'k / (6 * (C : ℝ))) * N from
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hC'k0.le (by positivity) (by linarith)) hN_pos.le]
  have hbnd_ge : (C'k / (24 * (C : ℝ))) * (N / (n : ℝ) ^ g) ≤
      ((H.edgeBoundarySet U_mid).ncard : ℝ) := by
    have hiso_H := inv_pow_div_two_le_edgeIsoperimetricConst (by omega) G hedge hiso
    have hcheeger := H.edgeIsoperimetricConst_mul_min_le_ncard_edgeBoundarySet U_mid
    have hmin_ge : (C'k / (12 * (C : ℝ))) * N ≤ ((min U_mid.ncard U_midᶜ.ncard : ℕ) : ℝ) := by
      rw [Nat.cast_min]; exact le_min hU_mid_ge hU_compl_ge
    exact (by field_simp [hC_pos.ne', hn_pos.ne']; ring :
      (C'k / (24 * (C : ℝ))) * (N / (n : ℝ) ^ g) =
        (((n : ℝ) ^ g)⁻¹ / 2) * ((C'k / (12 * (C : ℝ))) * N)).trans_le
      ((mul_le_mul hiso_H hmin_ge (by positivity) H.edgeIsoperimetricConst_nonneg).trans hcheeger)
  let Ebnd : Set H.edgeSet := {e : H.edgeSet | (e : Sym2 (∀ j, V j)) ∈ H.edgeBoundarySet U_mid}
  let Etouch : Set H.edgeSet :=
    {e : H.edgeSet | ∃ z ∈ Inter ∪ BadVerts, z ∈ (e : Sym2 (∀ j, V j))}
  let Eclean : Set H.edgeSet := Ebnd \ Etouch
  have hEtouch_le : (Etouch.ncard : ℝ) ≤ (C'k / (48 * (C : ℝ))) * (N / (n : ℝ) ^ g) := by
    have hnat := (ncard_edges_touching_set_le H (maxDegree_piBoxProd_fin_le G hmax)
      (Inter ∪ BadVerts)).trans (Nat.mul_le_mul_left (C * n) (Set.ncard_union_le Inter BadVerts))
    have hcast : (Etouch.ncard : ℝ) ≤
        (C : ℝ) * (n : ℝ) * ((Inter.ncard : ℝ) + (BadVerts.ncard : ℝ)) := by
      simpa only [Nat.cast_mul, Nat.cast_add, mul_assoc] using (Nat.cast_le (α := ℝ)).mpr hnat
    have hexpand : (C : ℝ) * (n : ℝ) * (N / (n : ℝ) ^ (g + 2) +
        2 * Real.exp (-c_bad * (n : ℝ)) * N) =
        ((C : ℝ) / (n : ℝ) + 2 * (C : ℝ) * (n : ℝ) ^ (g + 1) *
          Real.exp (-c_bad * (n : ℝ))) * (N / (n : ℝ) ^ g) := by
      rw [pow_succ (n : ℝ) g, pow_succ (n : ℝ) (g + 1)]; field_simp [hn_pos.ne']; ring
    exact (hcast.trans (mul_le_mul_of_nonneg_left
      (add_le_add hInter_lt.le hBad_card) (by positivity))).trans
      (hexpand.trans_le (mul_le_mul_of_nonneg_right hn_clean (by positivity)))
  have hEclean_ge : (C'k / (48 * (C : ℝ))) * (N / (n : ℝ) ^ g) ≤ (Eclean.ncard : ℝ) := by
    have hcov : Ebnd.ncard ≤ Eclean.ncard + Etouch.ncard :=
      (Set.ncard_le_ncard (fun e he ↦ if h : e ∈ Etouch then Or.inr h else Or.inl ⟨he, h⟩)
        (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have hcov_r : ((H.edgeBoundarySet U_mid).ncard : ℝ) ≤
        (Eclean.ncard : ℝ) + (Etouch.ncard : ℝ) := by
      rw [← ncard_edgeSet_boundary_eq H U_mid]; exact_mod_cast hcov
    linarith only [hbnd_ge, hcov_r, hEtouch_le,
      show (C'k / (24 * (C : ℝ))) * (N / (n : ℝ) ^ g) =
        2 * ((C'k / (48 * (C : ℝ))) * (N / (n : ℝ) ^ g)) by ring]
  obtain ⟨E₀, hE₀_sub, hE₀_disj, hE₀_card⟩ :=
    exists_pairwise_disjoint_edges_div_le_ncard H (Nat.mul_pos hC1 (by omega))
      (maxDegree_piBoxProd_fin_le G hmax) Eclean
  have hE₀_ge : (C'k / (96 * (C : ℝ) ^ 2)) * (N / (n : ℝ) ^ (g + 1)) ≤ (E₀.ncard : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right hEclean_ge
      (show 0 ≤ 2 * ((C * n : ℕ) : ℝ) by positivity)
    exact (by rw [Nat.cast_mul, pow_succ (n : ℝ) g]; field_simp [hC_pos.ne', hn_pos.ne']; ring :
      (C'k / (96 * (C : ℝ) ^ 2)) * (N / (n : ℝ) ^ (g + 1)) =
        ((C'k / (48 * (C : ℝ))) * (N / (n : ℝ) ^ g)) /
          (2 * ((C * n : ℕ) : ℝ))).trans_le (hdiv.trans hE₀_card)
  have hE₀_orient : ∀ e ∈ E₀, ∃ u v : ∀ j, V j, (e : Sym2 (∀ j, V j)) = s(u, v) ∧
      u ∈ extNeighborSet H V₂ ∧ u ∉ H.setClosedNeighborSet V₁ ∧
      v ∉ H.setClosedNeighborSet V₂ ∧
      M_nbr ≤ (H.neighborSet u ∩ (V₁ ∪ V₂)).ncard ∧
      M_nbr ≤ (H.neighborSet v ∩ (V₁ ∪ V₂)).ncard := by
    intro ⟨s₀, hs₀⟩ he₀
    obtain ⟨he_bnd, he_not⟩ := hE₀_sub he₀
    refine Sym2.ind (fun a b hab hbnd hnot ↦ ?_) s₀ hs₀ he_bnd he_not
    change s(a, b) ∈ H.edgeBoundarySet U_mid at hbnd
    rw [mem_edgeBoundarySet_mk] at hbnd
    have ha_not : a ∉ Inter ∪ BadVerts := fun h ↦ hnot ⟨a, h, Sym2.mem_mk_left a b⟩
    have hb_not : b ∉ Inter ∪ BadVerts := fun h ↦ hnot ⟨b, h, Sym2.mem_mk_right a b⟩
    have horient : ∀ {u v : ∀ j, V j}, H.Adj u v → u ∈ U_mid → v ∉ U_mid →
        u ∉ Inter ∪ BadVerts → v ∉ Inter ∪ BadVerts →
        u ∈ extNeighborSet H V₂ ∧ u ∉ H.setClosedNeighborSet V₁ ∧
          v ∉ H.setClosedNeighborSet V₂ ∧
          M_nbr ≤ (H.neighborSet u ∩ (V₁ ∪ V₂)).ncard ∧
          M_nbr ≤ (H.neighborSet v ∩ (V₁ ∪ V₂)).ncard := by
      intro u v huv huU hvU hu_nb hv_nb
      have hv_not_V₂ : v ∉ H.setClosedNeighborSet V₂ := fun hv₂ ↦
        hvU ⟨hv₂, fun hv₁ ↦ hv_nb (Or.inl ⟨hv₁, hv₂⟩)⟩
      have hu_not_V₂_set : u ∉ V₂ := fun hu₂ ↦
        hv_not_V₂ ((H.mem_setClosedNeighborSet V₂ v).mpr (Or.inr ⟨u, hu₂, huv⟩))
      have hu_ext : u ∈ extNeighborSet H V₂ := by
        rcases (setClosedNeighborSet_eq_union_extNeighborSet H V₂ ▸ huU.1) with hu₂ | h_ext
        · exact False.elim (hu_not_V₂_set hu₂)
        · exact h_ext
      exact ⟨hu_ext, huU.2, hv_not_V₂, hGood_deg u (fun h ↦ hu_nb (Or.inr h)),
        hGood_deg v (fun h ↦ hv_nb (Or.inr h))⟩
    rcases hbnd with ⟨hadj, ⟨haU, hbU⟩ | ⟨hbU, haU⟩⟩
    · exact ⟨a, b, rfl, horient hadj haU hbU ha_not hb_not⟩
    · exact ⟨b, a, Sym2.eq_swap, horient hadj.symm hbU haU hb_not ha_not⟩
  have h2 := bondMeasure_real_not_reachable_case2_le H ω₁ p₂ hE₀_disj hE₀_orient
  have hr₀_ge : ε * C'k / (4 * (C : ℝ)) ≤ 1 - (1 - (p₂ : ℝ)) ^ M_nbr := by
    have hp := one_sub_pow_ge_of_prob_ge (p := p₂) (p₀ := ε / (2 * (C : ℝ) * (n : ℝ)))
      (a := C'k * (n : ℝ)) (by positivity)
      ((div_le_one (by positivity)).mpr (by nlinarith only [hε1, hC1_r, hn2_r])) hp₂_ge
      (by positivity) ((by
        have hle : C'k * (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by nlinarith only [hC'k1, hn2_r]
        exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans
          ((by field_simp [hn_pos.ne'] : ε / (2 * (C : ℝ) * (n : ℝ)) * (2 * (n : ℝ)) =
            ε / (C : ℝ)).trans_le ((div_le_one hC_pos).mpr (by linarith only [hε1, hC1_r])))))
      (Nat.le_ceil _)
    exact (by field_simp [hC_pos.ne', hn_pos.ne']; ring :
      ε * C'k / (4 * (C : ℝ)) =
        ε / (2 * (C : ℝ) * (n : ℝ)) * (C'k * (n : ℝ)) / 2).trans_le hp
  set r₀ := 1 - (1 - (p₂ : ℝ)) ^ M_nbr
  set q₂ := r₀ ^ 2 * (p₂ : ℝ)
  have hq₂_le1 : q₂ ≤ 1 := by
    have hr₀_le1 : r₀ ≤ 1 := sub_le_self 1 (pow_nonneg (unitInterval.one_sub_nonneg p₂) _)
    have hr₀_nn : 0 ≤ r₀ := (by positivity : 0 ≤ ε * C'k / (4 * (C : ℝ))).trans hr₀_ge
    exact (mul_le_of_le_one_left (unitInterval.nonneg p₂) (by nlinarith)).trans
      (unitInterval.le_one p₂)
  have hq₂_ge : (ε ^ 3 * C'k ^ 2 / (32 * (C : ℝ) ^ 3)) / (n : ℝ) ≤ q₂ := by
    have hsq : (ε * C'k / (4 * (C : ℝ))) ^ 2 ≤ r₀ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hr₀_ge 2
    exact (by field_simp [hC_pos.ne', hn_pos.ne']; ring :
      (ε ^ 3 * C'k ^ 2 / (32 * (C : ℝ) ^ 3)) / (n : ℝ) =
        (ε * C'k / (4 * (C : ℝ))) ^ 2 * (ε / (2 * (C : ℝ) * (n : ℝ)))).trans_le
      (mul_le_mul hsq hp₂_ge (by positivity) (sq_nonneg r₀))
  refine (h2.trans (one_sub_pow_le_exp_neg hq₂_le1 E₀.ncard)).trans (Real.exp_le_exp.mpr ?_)
  have hprod := mul_le_mul hq₂_ge hE₀_ge (by positivity)
    ((by positivity : 0 ≤ (ε ^ 3 * C'k ^ 2 / (32 * (C : ℝ) ^ 3)) / (n : ℝ)).trans hq₂_ge)
  have hiden : (ε ^ 3 * C'k ^ 2 / (32 * (C : ℝ) ^ 3)) / (n : ℝ) *
      ((C'k / (96 * (C : ℝ) ^ 2)) * (N / (n : ℝ) ^ (g + 1))) =
      c₂_cut * (N / (n : ℝ) ^ (g + 2)) := by
    dsimp [c₂_cut]; rw [pow_succ (n : ℝ) (g + 1)]; field_simp [hC_pos.ne', hn_pos.ne']; ring
  have hpow_step : N / (n : ℝ) ^ (g + 3) ≤ N / (n : ℝ) ^ (g + 2) :=
    div_le_div_of_nonneg_left hN_pos.le (pow_pos hn_pos (g + 2))
      (pow_le_pow_right₀ hn1_r (by omega))
  have hmin_le : c_cut * (N / (n : ℝ) ^ (g + 3)) ≤ c₂_cut * (N / (n : ℝ) ^ (g + 2)) :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hpow_step (by dsimp [c₂_cut]; positivity))
  linarith only [hprod, hiden, hmin_le]

private lemma balanced_cut_side_not_reachable_le {n C g : ℕ} (hC1 : 1 ≤ C)
    (hn2 : 2 ≤ n) {V : Fin n → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (hconn : ∀ j, (G j).Connected) (hedge : ∀ j, (G j).edgeSet.Nonempty)
    (hmax : ∀ j, (G j).maxDegree ≤ C)
    (hiso : ∀ j : Fin n, ((n : ℝ) ^ g)⁻¹ ≤ (G j).edgeIsoperimetricConst)
    {ε C'k c_bad : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    (hC'k0 : 0 < C'k) (hC'k1 : C'k ≤ 1)
    (hn_M : ⌈4 / C'k⌉₊ ≤ n)
    (hn_2pow : 8 * (n : ℝ) ^ (g + 2) ≤ (2 : ℝ) ^ n)
    (hn_bad1 : (n : ℝ) ^ (g + 2) * Real.exp (-c_bad * (n : ℝ)) ≤ 1 / 4)
    (hn_inter_v2 : 1 / (n : ℝ) ^ (g + 2) ≤ C'k / (12 * (C : ℝ)))
    (hn_clean : (C : ℝ) / (n : ℝ) + 2 * (C : ℝ) * (n : ℝ) ^ (g + 1) *
        Real.exp (-c_bad * (n : ℝ)) ≤ C'k / (48 * (C : ℝ)))
    (ω₁ : (piBoxProd G).edgeSet → Bool)
    {BadVerts V₁ V₂ : Set (∀ j, V j)}
    (hdisj : Disjoint V₁ V₂)
    (hV₂_le_V₁ : V₂.ncard ≤ V₁.ncard)
    (hV₂_ge : (C'k / (6 * (C : ℝ))) * (Fintype.card (∀ j, V j) : ℝ) ≤ (V₂.ncard : ℝ))
    (hBad_card : (BadVerts.ncard : ℝ) ≤
      2 * Real.exp (-c_bad * (n : ℝ)) * (Fintype.card (∀ j, V j) : ℝ))
    (hGood_deg : ∀ w ∉ BadVerts,
      ⌈C'k * (n : ℝ)⌉₊ ≤ ((piBoxProd G).neighborSet w ∩ (V₁ ∪ V₂)).ncard) :
    let H := piBoxProd G
    let p₁ := clampedUnitProb ((1 + ε / 2) / H.averageDegree)
    let p := clampedUnitProb ((1 + ε) / H.averageDegree)
    (H.bondMeasure (sprinklingProb p₁ p)).real (notReachableEvent H ω₁ V₁ V₂) ≤
      Real.exp (-balancedCutRate ε C'k C *
        ((Fintype.card (∀ j, V j) : ℝ) / (n : ℝ) ^ (g + 3))) := by
  dsimp only
  let H := piBoxProd G
  have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  let dbar := H.averageDegree
  have hdbar_ge_n : (n : ℝ) ≤ dbar := natCast_le_averageDegree_piBoxProd G hconn hedge
  have hdbar_le_Cn : dbar ≤ (C : ℝ) * (n : ℝ) := averageDegree_piBoxProd_le_mul G hconn hmax
  have hdbar_ge : 1 + ε ≤ dbar := (by linarith only [hε1, hn2_r] : 1 + ε ≤ (n : ℝ)).trans hdbar_ge_n
  let p₁ := clampedUnitProb ((1 + ε / 2) / dbar)
  let p := clampedUnitProb ((1 + ε) / dbar)
  let p₂ := sprinklingProb p₁ p
  have hp₁_coe : (p₁ : ℝ) = (1 + ε / 2) / dbar :=
    coe_clampedUnitProb_add_div H (by positivity) (by linarith)
  have hp_coe : (p : ℝ) = (1 + ε) / dbar := coe_clampedUnitProb_add_div H hε0.le hdbar_ge
  have hp₁p : p₁ ≤ p :=
    clampedUnitProb_mono (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have hp₁_lt : (p₁ : ℝ) < 1 := by rw [hp₁_coe, div_lt_one (by linarith)]; linarith
  have hp₂_ge : ε / (2 * (C : ℝ) * (n : ℝ)) ≤ (p₂ : ℝ) := by
    have hdiff : ε / (2 * dbar) = (p : ℝ) - (p₁ : ℝ) := by
      rw [hp_coe, hp₁_coe]; field_simp [(by linarith : (0 : ℝ) < dbar).ne']; ring
    exact (div_le_div_of_nonneg_left hε0.le (by linarith) (by linarith only [hdbar_le_Cn])).trans
      (hdiff.trans_le (sub_le_coe_sprinklingProb hp₁p hp₁_lt))
  by_cases hcase : (Fintype.card (∀ j, V j) : ℝ) / (n : ℝ) ^ (g + 2) ≤
      ((H.setClosedNeighborSet V₁ ∩ H.setClosedNeighborSet V₂).ncard : ℝ)
  · exact balanced_cut_case1_le hC1 hn2 G hedge hε0 hε1 hC'k0 hC'k1 hn_M hn_2pow hn_bad1 ω₁
      hp₂_ge hdisj hBad_card hGood_deg hcase
  · exact balanced_cut_case2_le hC1 hn2 G hedge hmax hiso hε0 hε1 hC'k0 hC'k1 hn_inter_v2
      hn_clean ω₁ hp₂_ge hV₂_le_V₁ hV₂_ge hBad_card hGood_deg (lt_of_not_ge hcase)

/-! ### 3. Theorem 1.1(b) and Full Sharp-Threshold Theorem 1.1 -/

private lemma supercritical_round2_cond_le {n C g : ℕ} (hC1 : 1 ≤ C) (hn2 : 2 ≤ n)
    {V : Fin n → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (hconn : ∀ j, (G j).Connected) (hedge : ∀ j, (G j).edgeSet.Nonempty)
    (hmax : ∀ j, (G j).maxDegree ≤ C)
    (hiso_g : ∀ j : Fin n, ((n : ℝ) ^ g)⁻¹ ≤ (G j).edgeIsoperimetricConst)
    {ε δ_deg Ck C'k C''k c_bad : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 10) (hδ_pos : 0 ≤ δ_deg)
    (hCk0 : 0 < Ck) (hC'k0 : 0 < C'k) (hC'k1 : C'k ≤ 1)
    (hc_bad_deg : c_bad ≤ δ_deg ^ 2 / (2 * (C : ℝ) ^ 2))
    (hc_bad_hi : c_bad ≤ C''k / 2)
    (hn_M : ⌈4 / C'k⌉₊ ≤ n)
    (hn_part : ⌈2 / (Ck * min (ε ^ 2 * C'k / (384 * (C : ℝ) ^ 2))
      (ε ^ 3 * C'k ^ 3 / (3072 * (C : ℝ) ^ 5)))⌉₊ ≤ n)
    (hn_2pow : 8 * (n : ℝ) ^ (g + 2) ≤ (2 : ℝ) ^ n)
    (hn_bad1 : (n : ℝ) ^ (g + 2) * Real.exp (-c_bad * (n : ℝ)) ≤ 1 / 4)
    (hn_bad_half : 2 * Real.exp (-c_bad * (n : ℝ)) ≤ 1 / 2)
    (hn_inter : 1 / (n : ℝ) ^ (g + 2) ≤ C'k / (12 * (C : ℝ)))
    (hn_clean : (C : ℝ) / (n : ℝ) + 2 * (C : ℝ) * (n : ℝ) ^ (g + 1) *
        Real.exp (-c_bad * (n : ℝ)) ≤ C'k / (48 * (C : ℝ)))
    (ω₁ : (piBoxProd G).edgeSet → Bool)
    (hω₁ : ({v : ∀ j, V j |
        (1 - δ_deg) * (piBoxProd G).averageDegree ≤ ((piBoxProd G).degree v : ℝ) ∧
        ¬ HasLargeComponentNeighbors G C'k (Ck * (n : ℝ) ^ (g + 4)) ω₁ v}.ncard : ℝ) ≤
      Real.exp (-(C''k / 2) * (n : ℝ)) * (Fintype.card (∀ j, V j) : ℝ)) :
    let H := piBoxProd G
    let p₁ := clampedUnitProb ((1 + ε / 2) / H.averageDegree)
    let p := clampedUnitProb ((1 + ε) / H.averageDegree)
    let c_cut := min (ε ^ 2 * C'k / (384 * (C : ℝ) ^ 2))
      (ε ^ 3 * C'k ^ 3 / (3072 * (C : ℝ) ^ 5))
    (H.bondMeasure (sprinklingProb p₁ p)).real
      {ω₂ | ((H.bondOpenGraph (bondUnion ω₁ ω₂)).largestComponentOrder : ℝ) <
        (C'k / (6 * (C : ℝ))) * (Fintype.card (∀ j, V j) : ℝ)} ≤
      Real.exp (-(c_cut / 2) * ((2 : ℝ) ^ n / (n : ℝ) ^ (g + 3))) := by
  dsimp only
  classical
  let H := piBoxProd G
  have _ := discreteMeasurableSpace_pi_bool H.edgeSet
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let N : ℝ := (Fintype.card (∀ j, V j) : ℝ)
  have h2pow_N : (2 : ℝ) ^ n ≤ N := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ)).mpr (two_pow_le_card_pi_of_edgeSet_nonempty hedge)
  have hN_pos : 0 < N := lt_of_lt_of_le (by positivity) h2pow_N
  let dbar := H.averageDegree
  let p₁ := clampedUnitProb ((1 + ε / 2) / dbar)
  let p := clampedUnitProb ((1 + ε) / dbar)
  let k : ℕ := g + 4
  let c_cut := min (ε ^ 2 * C'k / (384 * (C : ℝ) ^ 2))
    (ε ^ 3 * C'k ^ 3 / (3072 * (C : ℝ) ^ 5))
  have hc_cut : 0 < c_cut := lt_min (by positivity) (by positivity)
  let U_big : Set (∀ j, V j) := {u | Ck * (n : ℝ) ^ k ≤ ((H.bondCluster ω₁ u).ncard : ℝ)}
  let BadVerts : Set (∀ j, V j) := {v | ¬ HasLargeComponentNeighbors G C'k (Ck * (n : ℝ) ^ k) ω₁ v}
  have hBad_card : (BadVerts.ncard : ℝ) ≤ 2 * Real.exp (-c_bad * (n : ℝ)) * N := by
    let LowDeg : Set (∀ j, V j) := {v | (H.degree v : ℝ) ≤ (1 - δ_deg) * dbar}
    let BadHi : Set (∀ j, V j) :=
      {v | (1 - δ_deg) * dbar ≤ (H.degree v : ℝ) ∧
        ¬ HasLargeComponentNeighbors G C'k (Ck * (n : ℝ) ^ k) ω₁ v}
    have hsub : BadVerts ⊆ LowDeg ∪ BadHi := fun v hv ↦ by
      by_cases hd : (1 - δ_deg) * dbar ≤ (H.degree v : ℝ)
      · exact Or.inr ⟨hd, hv⟩
      · exact Or.inl (le_of_not_ge hd)
    have hLow_le : (LowDeg.ncard : ℝ) ≤ Real.exp (-c_bad * (n : ℝ)) * N := by
      have hfilt : LowDeg.ncard =
          #(Finset.univ.filter fun v : ∀ j, V j ↦ (H.degree v : ℝ) ≤ (1 - δ_deg) * dbar) := by
        rw [Set.ncard_eq_toFinset_card']; congr 1; ext v; simp [LowDeg]
      rw [hfilt]
      refine (card_filter_degree_piBoxProd_le_le_exp (by omega) G hconn hedge hmax hδ_pos).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hN_pos.le)
      have hm := mul_le_mul_of_nonneg_right hc_bad_deg (Nat.cast_nonneg n)
      linarith only [hm, show -δ_deg ^ 2 * (n : ℝ) / (2 * (C : ℝ) ^ 2) =
        -(δ_deg ^ 2 / (2 * (C : ℝ) ^ 2) * (n : ℝ)) by ring]
    have hBadHi_le : (BadHi.ncard : ℝ) ≤ Real.exp (-c_bad * (n : ℝ)) * N := by
      refine hω₁.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hN_pos.le)
      have hm := mul_le_mul_of_nonneg_right hc_bad_hi (Nat.cast_nonneg n)
      linarith only [hm]
    have hunion_r : (BadVerts.ncard : ℝ) ≤ (LowDeg.ncard : ℝ) + (BadHi.ncard : ℝ) :=
      by exact_mod_cast (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    linarith only [hunion_r, hLow_le, hBadHi_le]
  have hGood_deg_U : ∀ w ∉ BadVerts,
      ⌈C'k * (n : ℝ)⌉₊ ≤ (H.neighborSet w ∩ U_big).ncard := fun w hw ↦ by
    change ¬ ¬ HasLargeComponentNeighbors G C'k (Ck * (n : ℝ) ^ k) ω₁ w at hw
    rw [not_not, HasLargeComponentNeighbors_def] at hw
    exact Nat.ceil_le.mpr hw
  have hU_big_ge : (C'k / (2 * (C : ℝ))) * N ≤ (U_big.ncard : ℝ) := by
    have hcompl_card : N / 2 ≤ (BadVertsᶜ.ncard : ℝ) := by
      have hunion := Set.ncard_union_eq (disjoint_compl_right (a := BadVerts))
        (Set.toFinite _) (Set.toFinite _)
      rw [Set.union_compl_self, Set.ncard_univ, Nat.card_eq_fintype_card] at hunion
      have hunion_r : (BadVerts.ncard : ℝ) + (BadVertsᶜ.ncard : ℝ) = N := by
        rw [← Nat.cast_add, hunion.symm]
      have hm := mul_le_mul_of_nonneg_right hn_bad_half hN_pos.le
      linarith only [hunion_r, hBad_card, hm]
    have hdbc_r : (BadVertsᶜ.ncard : ℝ) * (⌈C'k * (n : ℝ)⌉₊ : ℝ) ≤
        (C : ℝ) * (n : ℝ) * (U_big.ncard : ℝ) := by
      simpa only [Nat.cast_mul, mul_assoc] using (Nat.cast_le (α := ℝ)).mpr
        (ncard_bipartite_double_count H (fun w hw ↦ hGood_deg_U w hw)
          (fun u _ ↦ ncard_neighborSet_piBoxProd_le' G hmax u))
    have hlhs : (N / 2) * (C'k * (n : ℝ)) ≤ (BadVertsᶜ.ncard : ℝ) * (⌈C'k * (n : ℝ)⌉₊ : ℝ) :=
      mul_le_mul hcompl_card (Nat.le_ceil _) (by positivity) (Nat.cast_nonneg _)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hm := hlhs.trans hdbc_r
    have hmul : C'k * N * (n : ℝ) ≤ (U_big.ncard : ℝ) * (2 * (C : ℝ)) * (n : ℝ) := by
      linarith only [hm,
        show (N / 2) * (C'k * (n : ℝ)) = (1 / 2 : ℝ) * (C'k * N * (n : ℝ)) by ring,
        show (C : ℝ) * (n : ℝ) * (U_big.ncard : ℝ) =
          (1 / 2 : ℝ) * ((U_big.ncard : ℝ) * (2 * (C : ℝ)) * (n : ℝ)) by ring]
    exact le_of_mul_le_mul_right hmul hn_pos
  let CompBig := {c : (H.bondOpenGraph ω₁).ConnectedComponent //
    Ck * (n : ℝ) ^ k ≤ (c.supp.ncard : ℝ)}
  let C_fam : CompBig → Set (∀ j, V j) := fun c ↦ c.1.supp
  have hC_ne : ∀ c : CompBig, (C_fam c).Nonempty := fun c ↦
    Set.nonempty_of_ncard_ne_zero (by
      have : (0 : ℝ) < (c.1.supp.ncard : ℝ) := lt_of_lt_of_le (by positivity) c.2
      exact_mod_cast this.ne')
  have hC_disj : (Set.univ : Set CompBig).PairwiseDisjoint C_fam := fun c₁ _ c₂ _ hne ↦
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne <| Subtype.ext <| by
      rw [ConnectedComponent.mem_supp_iff] at hx₁ hx₂; exact hx₁.symm.trans hx₂
  have hC_union : (⋃ c : CompBig, C_fam c) = U_big := by
    ext x; simp only [Set.mem_iUnion, C_fam, U_big, Set.mem_ofPred_eq]
    have hsupp_eq : ((H.bondOpenGraph ω₁).connectedComponentMk x).supp = H.bondCluster ω₁ x := by
      ext y; rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, mem_bondCluster]
      exact ⟨Reachable.symm, Reachable.symm⟩
    exact ⟨fun ⟨c, hxc⟩ ↦ by
        have hc_eq : c.1 = (H.bondOpenGraph ω₁).connectedComponentMk x :=
          (ConnectedComponent.mem_supp_iff _ _).mp hxc |>.symm
        simpa only [hc_eq, hsupp_eq] using c.2,
      fun hx ↦ ⟨⟨(H.bondOpenGraph ω₁).connectedComponentMk x, hsupp_eq.symm ▸ hx⟩,
        (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩⟩
  have hC_conn : ∀ (ω₂ : H.edgeSet → Bool) (c : CompBig),
      (((H.bondOpenGraph (bondUnion ω₁ ω₂)).induce (C_fam c)).Connected) := fun ω₂ c ↦ by
    have _ : Nonempty (C_fam c) := (hC_ne c).to_subtype
    refine ⟨fun a b ↦ ?_⟩
    have ha := (ConnectedComponent.mem_supp_iff c.1 a.1).mp a.2
    have hb := (ConnectedComponent.mem_supp_iff c.1 b.1).mp b.2
    obtain ⟨p_w⟩ := ConnectedComponent.eq.mp (ha.trans hb.symm)
    let hom : ((H.bondOpenGraph ω₁).induce (C_fam c)) →g
        ((H.bondOpenGraph (bondUnion ω₁ ω₂)).induce (C_fam c)) :=
      { toFun := id, map_rel' := fun h ↦ H.bondOpenGraph_mono (le_bondUnion_left ω₁ ω₂) h }
    exact ⟨(p_w.induce (C_fam c) fun z hz ↦ (ConnectedComponent.mem_supp_iff c.1 z).mpr
      ((ConnectedComponent.eq.mpr ⟨p_w.takeUntil z hz⟩).symm.trans ha)).map hom⟩
  have _ : Finite CompBig := Subtype.finite (α := (H.bondOpenGraph ω₁).ConnectedComponent)
  let _ : Fintype CompBig := Fintype.ofFinite CompBig
  have hComp_card : (Fintype.card CompBig : ℝ) ≤ N / (Ck * (n : ℝ) ^ k) := by
    rw [le_div_iff₀ (by positivity)]
    have hsum_le : ∑ c : CompBig, (C_fam c).ncard ≤ Fintype.card (∀ j, V j) := by
      have hbi := Finset.card_biUnion (s := (Finset.univ : Finset CompBig))
        (t := fun c ↦ (C_fam c).toFinset) fun c₁ _ c₂ _ hne ↦
          Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ Set.disjoint_left.mp
            (hC_disj (Set.mem_univ c₁) (Set.mem_univ c₂) hne)
            (Set.mem_toFinset.mp hx₁) (Set.mem_toFinset.mp hx₂)
      simp_rw [← Set.ncard_eq_toFinset_card'] at hbi
      exact hbi ▸ Finset.card_le_univ _
    calc (Fintype.card CompBig : ℝ) * (Ck * (n : ℝ) ^ k)
        = ∑ _c : CompBig, (Ck * (n : ℝ) ^ k) := by simp
      _ ≤ ∑ c : CompBig, ((C_fam c).ncard : ℝ) := Finset.sum_le_sum fun c _ ↦ c.2
      _ = ((∑ c : CompBig, (C_fam c).ncard : ℕ) : ℝ) := (Nat.cast_sum _ _).symm
      _ ≤ N := (Nat.cast_le (α := ℝ)).mpr hsum_le
  let BalCuts : Finset (Finset CompBig) := Finset.univ.filter fun Jf ↦
    (U_big.ncard : ℝ) / 3 ≤ ((⋃ c ∈ (Jf : Set CompBig), C_fam c).ncard : ℝ) ∧
      ((⋃ c ∈ (Jf : Set CompBig), C_fam c).ncard : ℝ) ≤ 2 * (U_big.ncard : ℝ) / 3
  have hTarget_sub : {ω₂ : H.edgeSet → Bool |
      ((H.bondOpenGraph (bondUnion ω₁ ω₂)).largestComponentOrder : ℝ) <
        (C'k / (6 * (C : ℝ))) * N} ⊆
      ⋃ Jf ∈ BalCuts, {ω₂ | ¬ ∃ x ∈ ⋃ c ∈ (Jf : Set CompBig), C_fam c,
        ∃ y ∈ ⋃ c ∈ (Jf : Set CompBig)ᶜ, C_fam c,
          (H.bondOpenGraph (bondUnion ω₁ ω₂)).Reachable x y} := by
    intro ω₂ hlt; rw [Set.mem_ofPred_eq] at hlt
    by_contra hall
    have hall' : ∀ Jf ∈ BalCuts, ∃ x ∈ ⋃ c ∈ (Jf : Set CompBig), C_fam c,
        ∃ y ∈ ⋃ c ∈ (Jf : Set CompBig)ᶜ, C_fam c,
          (H.bondOpenGraph (bondUnion ω₁ ω₂)).Reachable x y := fun Jf hJf ↦
      by_contra fun hnot ↦ hall (Set.mem_iUnion₂.mpr ⟨Jf, hJf, hnot⟩)
    have hgt := div_three_lt_largestComponentOrder_of_reachable_balanced_cut
      (H.bondOpenGraph (bondUnion ω₁ ω₂)) C_fam hC_ne hC_disj (hC_conn ω₂)
      fun J hJ1 hJ2 ↦ by
        rw [hC_union] at hJ1 hJ2
        let Jf : Finset CompBig := J.toFinset
        have hJf_coe : (Jf : Set CompBig) = J := Set.coe_toFinset J
        exact hJf_coe ▸ hall' Jf (Finset.mem_filter.mpr
          ⟨Finset.mem_univ Jf, hJf_coe.symm ▸ hJ1, hJf_coe.symm ▸ hJ2⟩)
    rw [hC_union] at hgt
    have hc₁_le : (C'k / (6 * (C : ℝ))) * N ≤ (U_big.ncard : ℝ) / 3 :=
      (by ring : (C'k / (6 * (C : ℝ))) * N = ((C'k / (2 * (C : ℝ))) * N) / 3).trans_le
        (div_le_div_of_nonneg_right hU_big_ge (by norm_num))
    exact not_lt_of_ge (hc₁_le.trans hgt.le) hlt
  have hcut_prob : ∀ Jf ∈ BalCuts, (H.bondMeasure (sprinklingProb p₁ p)).real
      {ω₂ | ¬ ∃ x ∈ ⋃ c ∈ (Jf : Set CompBig), C_fam c,
        ∃ y ∈ ⋃ c ∈ (Jf : Set CompBig)ᶜ, C_fam c,
          (H.bondOpenGraph (bondUnion ω₁ ω₂)).Reachable x y} ≤
      Real.exp (-c_cut * (N / (n : ℝ) ^ (g + 3))) := by
    intro Jf hJf
    obtain ⟨hJ1, hJ2⟩ := (Finset.mem_filter.mp hJf).2
    let A := ⋃ c ∈ (Jf : Set CompBig), C_fam c
    let B := ⋃ c ∈ (Jf : Set CompBig)ᶜ, C_fam c
    have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun x hxA hxB ↦ by
      rcases Set.mem_iUnion₂.mp hxA with ⟨c₁, hc₁, hx₁⟩
      rcases Set.mem_iUnion₂.mp hxB with ⟨c₂, hc₂, hx₂⟩
      exact Set.disjoint_left.mp (hC_disj (Set.mem_univ c₁) (Set.mem_univ c₂)
        (fun h ↦ hc₂ (h ▸ hc₁))) hx₁ hx₂
    have hAB_union : A ∪ B = U_big := by
      rw [← hC_union]; ext x; simp only [A, B, Set.mem_union, Set.mem_iUnion]
      exact ⟨fun h ↦ h.elim (fun ⟨c, _, hx⟩ ↦ ⟨c, hx⟩) (fun ⟨c, _, hx⟩ ↦ ⟨c, hx⟩),
        fun ⟨c, hx⟩ ↦ if hc : c ∈ (Jf : Set CompBig) then Or.inl ⟨c, hc, hx⟩
          else Or.inr ⟨c, hc, hx⟩⟩
    have hAB_sum : (A.ncard : ℝ) + (B.ncard : ℝ) = (U_big.ncard : ℝ) := by
      have hnat := Set.ncard_union_eq hAB_disj (Set.toFinite A) (Set.toFinite B)
      rw [hAB_union] at hnat; exact_mod_cast hnat.symm
    have hA_ge : (C'k / (6 * (C : ℝ))) * N ≤ (A.ncard : ℝ) :=
      ((by ring : (C'k / (6 * (C : ℝ))) * N = ((C'k / (2 * (C : ℝ))) * N) / 3).trans_le
        (div_le_div_of_nonneg_right hU_big_ge (by norm_num))).trans hJ1
    have hB_ge : (C'k / (6 * (C : ℝ))) * N ≤ (B.ncard : ℝ) :=
      ((by ring : (C'k / (6 * (C : ℝ))) * N = ((C'k / (2 * (C : ℝ))) * N) / 3).trans_le
        (div_le_div_of_nonneg_right hU_big_ge (by norm_num))).trans
        (by linarith only [hJ2, hAB_sum])
    by_cases hBA : B.ncard ≤ A.ncard
    · exact balanced_cut_side_not_reachable_le hC1 hn2 G hconn hedge hmax hiso_g hε0 hε1
        hC'k0 hC'k1 hn_M hn_2pow hn_bad1 hn_inter hn_clean ω₁ hAB_disj hBA hB_ge hBad_card
        fun w hw ↦ by rw [hAB_union]; exact hGood_deg_U w hw
    · have hAB_le : A.ncard ≤ B.ncard := by omega
      have hsymm : {ω₂ : H.edgeSet → Bool | ¬ ∃ x ∈ A, ∃ y ∈ B,
          (H.bondOpenGraph (bondUnion ω₁ ω₂)).Reachable x y} =
          {ω₂ | ¬ ∃ y ∈ B, ∃ x ∈ A,
            (H.bondOpenGraph (bondUnion ω₁ ω₂)).Reachable y x} := by
        ext ω₂; simp only [Set.mem_ofPred_eq, not_iff_not]
        exact ⟨fun ⟨x, hx, y, hy, hr⟩ ↦ ⟨y, hy, x, hx, hr.symm⟩,
          fun ⟨y, hy, x, hx, hr⟩ ↦ ⟨x, hx, y, hy, hr.symm⟩⟩
      rw [hsymm]
      exact balanced_cut_side_not_reachable_le hC1 hn2 G hconn hedge hmax hiso_g hε0 hε1
        hC'k0 hC'k1 hn_M hn_2pow hn_bad1 hn_inter hn_clean ω₁ hAB_disj.symm hAB_le hA_ge
        hBad_card fun w hw ↦ by rw [Set.union_comm, hAB_union]; exact hGood_deg_U w hw
  have hBal_card : (BalCuts.card : ℝ) ≤ Real.exp ((1 / Ck) * (N / (n : ℝ) ^ k)) := by
    have hle_univ : (BalCuts.card : ℝ) ≤ (2 : ℝ) ^ Fintype.card CompBig := by
      simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ BalCuts)
    have h2_le_e : (2 : ℝ) ^ Fintype.card CompBig ≤ Real.exp (Fintype.card CompBig : ℝ) :=
      (pow_le_pow_left₀ zero_le_two
        (by linarith [Real.add_one_le_exp 1] : (2 : ℝ) ≤ Real.exp 1) _).trans_eq
        (by rw [← Real.exp_nat_mul, mul_one])
    exact (hle_univ.trans h2_le_e).trans (Real.exp_le_exp.mpr
      (hComp_card.trans_eq (by field_simp [hCk0.ne', hn_pos.ne'])))
  have hunion_le := ((measureReal_mono hTarget_sub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le BalCuts _)).trans
    ((Finset.sum_le_sum hcut_prob).trans (by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hBal_card (Real.exp_pos _).le))
  rw [← Real.exp_add] at hunion_le
  refine hunion_le.trans (Real.exp_le_exp.mpr ?_)
  have hpart_le : (1 / Ck) * (N / (n : ℝ) ^ k) ≤ (c_cut / 2) * (N / (n : ℝ) ^ (g + 3)) := by
    have h2c : 2 / (Ck * c_cut) ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn_part)
    have h1 : 1 / (Ck * (n : ℝ)) ≤ c_cut / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hm := (div_le_iff₀' (by positivity : 0 < Ck * c_cut)).mp h2c
      linarith only [hm]
    exact (by dsimp [k]; rw [pow_succ (n : ℝ) (g + 3)]; field_simp [hCk0.ne', hn_pos.ne'] :
      (1 / Ck) * (N / (n : ℝ) ^ k) = (1 / (Ck * (n : ℝ))) * (N / (n : ℝ) ^ (g + 3))).trans_le
      (mul_le_mul_of_nonneg_right h1 (by positivity))
  have hN_mono : (2 : ℝ) ^ n / (n : ℝ) ^ (g + 3) ≤ N / (n : ℝ) ^ (g + 3) :=
    div_le_div_of_nonneg_right h2pow_N (by positivity)
  have hm := mul_le_mul_of_nonneg_left hN_mono (show 0 ≤ c_cut / 2 by positivity)
  linarith only [hpart_le, hm]

universe u

private lemma supercritical_small_eps (C : ℕ) (γ : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10) :
    ∃ c₁ > 0, ∀ {V : ∀ n : ℕ, Fin n → Type u}
      [∀ n j, Fintype (V n j)] [∀ n j, DecidableEq (V n j)]
      (G : ∀ n : ℕ, ∀ j : Fin n, SimpleGraph (V n j))
      [∀ n j, DecidableRel (G n j).Adj],
      (∀ n j, (G n j).edgeSet.Nonempty) →
      (∀ n j, (G n j).maxDegree ≤ C) →
      (∀ n : ℕ, ∀ j : Fin n, (n : ℝ) ^ (-γ) ≤ (G n j).edgeIsoperimetricConst) →
      Filter.Tendsto (fun n : ℕ ↦
        ((SimpleGraph.piBoxProd (G n)).bondMeasure
          (clampedUnitProb ((1 + ε) / (SimpleGraph.piBoxProd (G n)).averageDegree))).real
          {ω | c₁ * (Fintype.card (∀ j : Fin n, V n j) : ℝ) ≤
            (((SimpleGraph.piBoxProd (G n)).bondOpenGraph ω).largestComponentOrder : ℝ)})
        Filter.atTop (nhds 1) := by
  classical
  by_cases hC0 : C = 0
  · subst hC0
    refine ⟨1, zero_lt_one, ?_⟩
    intro _ _ _ G _ hedge hmax _
    exact False.elim (by have := one_le_of_maxDegree_le (n := 1) le_rfl (hedge 1) (hmax 1); omega)
  have hC1 : 1 ≤ C := Nat.pos_of_ne_zero hC0
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC1
  let g : ℕ := ⌈γ⌉₊
  let k : ℕ := g + 4
  have hk2 : 2 ≤ k := by omega
  obtain ⟨β_k, hβ32, Ck, hCk0, C'k, hC'k0, hC'k1, C''k, hC''k0, N_lp, h_lp⟩ :=
    bondMeasure_real_hasLargeComponentNeighbors_aksLemmaPlus C k hk2 (ε := ε / 2)
      (by positivity) (by linarith)
  have hβ_pos : 0 < β_k := by linarith only [hβ32]
  let c₁ : ℝ := C'k / (6 * (C : ℝ))
  refine ⟨c₁, by positivity, ?_⟩
  intro V _ _ G _ hedge hmax hiso
  have hconn : ∀ n j, (G n j).Connected := fun n j ↦ by
    have _ : Nontrivial (V n j) := nontrivial_of_edgeSet_nonempty (hedge n j)
    exact (G n j).edgeIsoperimetricConst_pos_iff_connected.mp
      ((Real.rpow_pos_of_pos (Nat.cast_pos.mpr j.pos) (-γ)).trans_le (hiso n j))
  have hiso_g : ∀ n : ℕ, 1 ≤ n → ∀ j : Fin n,
      ((n : ℝ) ^ g)⁻¹ ≤ (G n j).edgeIsoperimetricConst := fun n hn j ↦ by
    have hγ_le : γ ≤ (g : ℝ) := Nat.le_ceil γ
    have hrpow : (n : ℝ) ^ (-(g : ℝ)) ≤ (n : ℝ) ^ (-γ) :=
      Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by linarith)
    rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_natCast] at hrpow
    exact hrpow.trans (hiso n j)
  let δ_deg : ℝ := (ε / 2) / β_k
  have hδ_pos : 0 < δ_deg := by positivity
  let c_bad : ℝ := min (δ_deg ^ 2 / (2 * (C : ℝ) ^ 2)) (C''k / 2)
  have hc_bad : 0 < c_bad := lt_min (by positivity) (by positivity)
  let c_cut : ℝ := min (ε ^ 2 * C'k / (384 * (C : ℝ) ^ 2))
    (ε ^ 3 * C'k ^ 3 / (3072 * (C : ℝ) ^ 5))
  have hc_cut : 0 < c_cut := lt_min (by positivity) (by positivity)
  have hev_2pow : ∀ᶠ n : ℕ in atTop, 8 * (n : ℝ) ^ (g + 2) ≤ (2 : ℝ) ^ n := by
    filter_upwards [eventually_le_of_tendsto_zero
      (tendsto_exp_neg_exp_over_pow zero_lt_one (g + 2)) (Real.exp_pos (-8)),
      eventually_ge_atTop 1] with n hle hn
    have hexp := Real.exp_le_exp.mp hle
    exact (le_div_iff₀ (pow_pos ((Nat.cast_pos (α := ℝ)).mpr hn) _)).mp (by linarith only [hexp])
  have hev_bad1 : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (g + 2) * Real.exp (-c_bad * (n : ℝ)) ≤ 1 / 4 :=
    eventually_le_of_tendsto_zero (tendsto_pow_mul_exp_neg_zero (g + 2) hc_bad) (by norm_num)
  have hev_bad_half : ∀ᶠ n : ℕ in atTop, 2 * Real.exp (-c_bad * (n : ℝ)) ≤ 1 / 2 := by
    filter_upwards [eventually_le_of_tendsto_zero (tendsto_pow_mul_exp_neg_zero 0 hc_bad)
      (by norm_num : (0 : ℝ) < 1 / 4)] with n hn
    simp only [pow_zero, one_mul] at hn; linarith only [hn]
  have hev_inter : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) ^ (g + 2) ≤ C'k / (12 * (C : ℝ)) := by
    filter_upwards [eventually_le_of_tendsto_zero
      (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_natCast_atTop_atTop)
      (by positivity : 0 < C'k / (12 * (C : ℝ))), eventually_ge_atTop 1] with n hn hn1
    have hn_pow : (n : ℝ) ≤ (n : ℝ) ^ (g + 2) :=
      (pow_one (n : ℝ)).symm.trans_le
        (pow_le_pow_right₀ ((Nat.one_le_cast (α := ℝ)).mpr hn1) (by omega))
    exact (one_div_le_one_div_of_le (Nat.cast_pos.mpr hn1) hn_pow).trans hn
  have hev_clean : ∀ᶠ n : ℕ in atTop,
      (C : ℝ) / (n : ℝ) + 2 * (C : ℝ) * (n : ℝ) ^ (g + 1) *
        Real.exp (-c_bad * (n : ℝ)) ≤ C'k / (48 * (C : ℝ)) := by
    have ht1 : Tendsto (fun n : ℕ ↦ (C : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have ht2 : Tendsto (fun n : ℕ ↦ 2 * (C : ℝ) * ((n : ℝ) ^ (g + 1) *
        Real.exp (-c_bad * (n : ℝ)))) atTop (nhds 0) := by
      simpa using (tendsto_pow_mul_exp_neg_zero (g + 1) hc_bad).const_mul (2 * (C : ℝ))
    have ht12 : Tendsto (fun n : ℕ ↦ (C : ℝ) / (n : ℝ) + 2 * (C : ℝ) * ((n : ℝ) ^ (g + 1) *
        Real.exp (-c_bad * (n : ℝ)))) atTop (nhds 0) := by simpa using ht1.add ht2
    filter_upwards [eventually_le_of_tendsto_zero ht12 (δ := C'k / (48 * (C : ℝ)))
      (by positivity)] with n hn
    simpa only [mul_assoc] using hn
  let errFn : ℕ → ℝ := fun n ↦
    Real.exp (-(C''k / 2) * (n : ℝ)) +
      Real.exp (-(c_cut / 2) * ((2 : ℝ) ^ n / (n : ℝ) ^ (g + 3)))
  have htend_err : Tendsto errFn atTop (nhds 0) := by
    dsimp [errFn]
    have h1 : Tendsto (fun n : ℕ ↦ Real.exp (-(C''k / 2) * (n : ℝ))) atTop (nhds 0) := by
      simpa only [pow_zero, one_mul] using
        tendsto_pow_mul_exp_neg_zero 0 (show 0 < C''k / 2 by positivity)
    simpa using h1.add (tendsto_exp_neg_exp_over_pow (by positivity : 0 < c_cut / 2) (g + 3))
  have hlower : ∀ᶠ n : ℕ in atTop,
      1 - errFn n ≤
        ((SimpleGraph.piBoxProd (G n)).bondMeasure
          (clampedUnitProb ((1 + ε) / (SimpleGraph.piBoxProd (G n)).averageDegree))).real
          {ω | c₁ * (Fintype.card (∀ j : Fin n, V n j) : ℝ) ≤
            (((SimpleGraph.piBoxProd (G n)).bondOpenGraph ω).largestComponentOrder : ℝ)} := by
    filter_upwards [eventually_ge_atTop (max N_lp (max 2 (max ⌈4 / C'k⌉₊ ⌈2 / (Ck * c_cut)⌉₊))),
      hev_2pow, hev_bad1, hev_bad_half, hev_inter, hev_clean]
      with n hn_max hn_2pow hn_bad1 hn_bad_half hn_inter hn_clean
    have hn_lp : N_lp ≤ n := (le_max_left _ _).trans hn_max
    have hr1 := (le_max_right _ _).trans hn_max
    have hn2 : 2 ≤ n := (le_max_left _ _).trans hr1
    have hr2 := (le_max_right _ _).trans hr1
    have hn_M : ⌈4 / C'k⌉₊ ≤ n := (le_max_left _ _).trans hr2
    have hn_part : ⌈2 / (Ck * c_cut)⌉₊ ≤ n := (le_max_right _ _).trans hr2
    let H := SimpleGraph.piBoxProd (G n)
    have _ := discreteMeasurableSpace_pi_bool H.edgeSet
    let N : ℝ := (Fintype.card (∀ j : Fin n, V n j) : ℝ)
    have h2pow_N : (2 : ℝ) ^ n ≤ N := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        (Nat.cast_le (α := ℝ)).mpr (two_pow_le_card_pi_of_edgeSet_nonempty (hedge n))
    have hN_pos : 0 < N := lt_of_lt_of_le (by positivity) h2pow_N
    have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    let dbar := H.averageDegree
    have hdbar_ge_n : (n : ℝ) ≤ dbar :=
      natCast_le_averageDegree_piBoxProd (G n) (hconn n) (hedge n)
    let p₁ := clampedUnitProb ((1 + ε / 2) / dbar)
    let p := clampedUnitProb ((1 + ε) / dbar)
    have hp₁_coe : (p₁ : ℝ) = (1 + ε / 2) / dbar :=
      coe_clampedUnitProb_add_div H (by positivity) (by linarith)
    have hp₁p : p₁ ≤ p :=
      clampedUnitProb_mono (div_le_div_of_nonneg_right (by linarith) (by linarith))
    have hp₁_lt : (p₁ : ℝ) < 1 := by rw [hp₁_coe, div_lt_one (by linarith)]; linarith
    let D_hi : Finset (∀ j : Fin n, V n j) :=
      Finset.univ.filter fun v ↦ (1 - δ_deg) * dbar ≤ (H.degree v : ℝ)
    let badHiCount : (H.edgeSet → Bool) → ℝ := fun ω₁ ↦
      ∑ v ∈ D_hi, {ω' : H.edgeSet → Bool |
        ¬ HasLargeComponentNeighbors (G n) C'k (Ck * (n : ℝ) ^ k) ω' v}.indicator
          (fun _ ↦ (1 : ℝ)) ω₁
    let Good₁ : Set (H.edgeSet → Bool) :=
      {ω₁ | badHiCount ω₁ ≤ Real.exp (-(C''k / 2) * (n : ℝ)) * N}
    have hGood₁_compl : (H.bondMeasure p₁).real Good₁ᶜ ≤ Real.exp (-(C''k / 2) * (n : ℝ)) := by
      have hv_bad : ∀ v ∈ D_hi, (H.bondMeasure p₁).real
          {ω' | ¬ HasLargeComponentNeighbors (G n) C'k (Ck * (n : ℝ) ^ k) ω' v} ≤
          Real.exp (-C''k * (n : ℝ)) := fun v hv ↦ by
        have hgood_v := h_lp n hn_lp (G n) (hconn n) (hedge n) (hmax n) p₁ hp₁_coe.symm.le v
          (Finset.mem_filter.mp hv).2
        have hc := measureReal_compl (μ := H.bondMeasure p₁)
          (s := {ω' | HasLargeComponentNeighbors (G n) C'k (Ck * (n : ℝ) ^ k) ω' v}) .of_discrete
        rw [probReal_univ] at hc
        change (H.bondMeasure p₁).real
          {ω' | HasLargeComponentNeighbors (G n) C'k (Ck * (n : ℝ) ^ k) ω' v}ᶜ ≤ _
        linarith only [hgood_v, hc]
      have hint_sum : (∫ ω₁, badHiCount ω₁ ∂H.bondMeasure p₁) ≤
          Real.exp (-C''k * (n : ℝ)) * N := by
        dsimp only [badHiCount]
        rw [integral_sum_finite (H.bondMeasure p₁) D_hi]
        refine (Finset.sum_le_sum (g := fun _ ↦ Real.exp (-C''k * (n : ℝ))) fun v hv ↦ ?_).trans ?_
        · rw [integral_indicator_const _ .of_discrete, smul_eq_mul, mul_one]; exact hv_bad v hv
        · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (Finset.card_le_univ D_hi)) (Real.exp_pos _).le
      have hmarkov := measureReal_lt_le_div_integral' (H.bondMeasure p₁)
        (f := badHiCount) (fun ω₁ ↦ Finset.sum_nonneg fun _ _ ↦
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω₁)
        (T := Real.exp (-(C''k / 2) * (n : ℝ)) * N) (by positivity)
      rw [show {ω | Real.exp (-(C''k / 2) * (n : ℝ)) * N < badHiCount ω} = Good₁ᶜ by
        ext ω; simp [Good₁]] at hmarkov
      refine hmarkov.trans ((div_le_div_of_nonneg_right hint_sum (by positivity)).trans_eq ?_)
      rw [mul_div_mul_right _ _ hN_pos.ne', ← Real.exp_sub]; congr 1; ring
    let Target : Set (H.edgeSet → Bool) :=
      {ω | c₁ * N ≤ ((H.bondOpenGraph ω).largestComponentOrder : ℝ)}
    have hcond : ∀ ω₁ ∈ Good₁, (H.bondMeasure (sprinklingProb p₁ p)).real
        {ω₂ | bondUnion ω₁ ω₂ ∈ Targetᶜ} ≤
        Real.exp (-(c_cut / 2) * ((2 : ℝ) ^ n / (n : ℝ) ^ (g + 3))) := fun ω₁ hω₁ ↦ by
      have hcard_eq : ({v : ∀ j, V n j |
          (1 - δ_deg) * dbar ≤ (H.degree v : ℝ) ∧
          ¬ HasLargeComponentNeighbors (G n) C'k (Ck * (n : ℝ) ^ k) ω₁ v}.ncard : ℝ) =
          badHiCount ω₁ := by
        rw [Set.ncard_eq_toFinset_card', show {v : ∀ j, V n j |
            (1 - δ_deg) * dbar ≤ (H.degree v : ℝ) ∧
            ¬ HasLargeComponentNeighbors (G n) C'k (Ck * (n : ℝ) ^ k) ω₁ v}.toFinset =
          D_hi.filter fun v ↦
            ¬ HasLargeComponentNeighbors (G n) C'k (Ck * (n : ℝ) ^ k) ω₁ v by
          ext v; simp [D_hi], Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun v _ ↦ by
          by_cases h : ¬ HasLargeComponentNeighbors (G n) C'k (Ck * (n : ℝ) ^ k) ω₁ v <;> simp [h]
      have hsub_t : {ω₂ : H.edgeSet → Bool | bondUnion ω₁ ω₂ ∈ Targetᶜ} =
          {ω₂ | ((H.bondOpenGraph (bondUnion ω₁ ω₂)).largestComponentOrder : ℝ) <
            (C'k / (6 * (C : ℝ))) * N} := by ext ω₂; simp [Target, c₁]
      rw [hsub_t]
      exact supercritical_round2_cond_le hC1 hn2 (G n) (hconn n) (hedge n) (hmax n)
        (hiso_g n (by omega)) hε0 hε1 hδ_pos.le hCk0 hC'k0 hC'k1 (min_le_left _ _)
        (min_le_right _ _) hn_M hn_part hn_2pow hn_bad1 hn_bad_half hn_inter hn_clean
        ω₁ (hcard_eq.trans_le hω₁)
    have hbad_p := bondMeasure_twoRound_bad_le H hp₁p hp₁_lt Good₁ Targetᶜ (Real.exp_pos _).le
      hGood₁_compl hcond
    have hcompl_T := measureReal_compl (μ := H.bondMeasure p) (s := Target) .of_discrete
    rw [probReal_univ] at hcompl_T
    linarith only [hbad_p, hcompl_T]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub htend_err) tendsto_const_nhds hlower
    (Eventually.of_forall fun _ ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)

/-- **Theorem 1.1(b) (`main.tex` lines 154–160)**: under bounded factor maximum
degrees `Δ(G_{n,j}) ≤ C` and polynomial factor edge-isoperimetric lower bounds
`i(G_{n,j}) ≥ n ^ (-γ)`, for every `ε > 0` there exists a uniform `c₁(ε, γ, C) > 0` such that at
percolation density `p_n = clampedUnitProb ((1 + ε) / d̄)`, `L_1(G_p) ≥ c₁ |V(G_n)|`
asymptotically almost surely as `n → ∞`. -/
theorem tendsto_bondMeasure_largestComponentOrder_supercritical
    {C : ℕ} {γ : ℝ} {ε : ℝ} (hε0 : 0 < ε) :
    ∃ c₁ > 0, ∀ {V : ∀ n : ℕ, Fin n → Type u}
      [∀ n j, Fintype (V n j)] [∀ n j, DecidableEq (V n j)]
      (G : ∀ n : ℕ, ∀ j : Fin n, SimpleGraph (V n j))
      [∀ n j, DecidableRel (G n j).Adj],
      (∀ n j, (G n j).edgeSet.Nonempty) →
      (∀ n j, (G n j).maxDegree ≤ C) →
      (∀ n : ℕ, ∀ j : Fin n, (n : ℝ) ^ (-γ) ≤ (G n j).edgeIsoperimetricConst) →
      Filter.Tendsto (fun n : ℕ ↦
        ((SimpleGraph.piBoxProd (G n)).bondMeasure
          (clampedUnitProb ((1 + ε) / (SimpleGraph.piBoxProd (G n)).averageDegree))).real
          {ω | c₁ * (Fintype.card (∀ j : Fin n, V n j) : ℝ) ≤
            (((SimpleGraph.piBoxProd (G n)).bondOpenGraph ω).largestComponentOrder : ℝ)})
        Filter.atTop (nhds 1) := by
  let ε₀ : ℝ := min (ε / 2) (1 / 20)
  have hε₀0 : 0 < ε₀ := lt_min (by positivity) (by norm_num)
  have hε₀1 : ε₀ < 1 / 10 := (min_le_right _ _).trans_lt (by norm_num)
  have hε₀_le : ε₀ ≤ ε := (min_le_left _ _).trans (by linarith)
  obtain ⟨c₁, hc₁, htend₀⟩ := supercritical_small_eps C γ hε₀0 hε₀1
  refine ⟨c₁, hc₁, ?_⟩
  intro V _ _ G _ hedge hmax hiso
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (htend₀ G hedge hmax hiso) tendsto_const_nhds
    (fun n ↦ ?_) (fun _ ↦ (measureReal_mono (Set.subset_univ _)
      (measure_ne_top _ _)).trans_eq probReal_univ)
  let H := SimpleGraph.piBoxProd (G n)
  exact largestComponentOrder_bondMeasure_mono H
    (clampedUnitProb_mono (div_le_div_of_nonneg_right (by linarith) H.averageDegree_nonneg))
    (c₁ * (Fintype.card (∀ j : Fin n, V n j) : ℝ))

/-- **Theorem 1.1 (`main.tex` lines 154–160)**: sharp threshold for the giant
component after bond percolation of Cartesian box products `G_{[n]} = □_{j ∈ [n]} G_{n,j}` of
finite graphs with nonempty edge sets, `Δ(G_{n,j}) ≤ C`, and `i(G_{n,j}) ≥ n ^ (-γ)`. -/
theorem main_theorem
    {C : ℕ} {γ : ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∀ {V : ∀ n : ℕ, Fin n → Type u}
      [∀ n j, Fintype (V n j)] [∀ n j, DecidableEq (V n j)]
      (G : ∀ n : ℕ, ∀ j : Fin n, SimpleGraph (V n j))
      [∀ n j, DecidableRel (G n j).Adj],
      (∀ n j, (G n j).edgeSet.Nonempty) →
      (∀ n j, (G n j).maxDegree ≤ C) →
      (∀ n : ℕ, ∀ j : Fin n, (n : ℝ) ^ (-γ) ≤ (G n j).edgeIsoperimetricConst) →
      Filter.Tendsto (fun n : ℕ ↦
        ((SimpleGraph.piBoxProd (G n)).bondMeasure
          (clampedUnitProb ((1 - ε) / (SimpleGraph.piBoxProd (G n)).averageDegree))).real
          {ω | (((SimpleGraph.piBoxProd (G n)).bondOpenGraph ω).largestComponentOrder : ℝ) ≤
            Real.exp (-ε ^ 2 * (n : ℝ) / (9 * (C : ℝ) ^ 2)) *
              (Fintype.card (∀ j : Fin n, V n j) : ℝ)})
        Filter.atTop (nhds 1)) ∧
    (∃ c₁ > 0, ∀ {V : ∀ n : ℕ, Fin n → Type u}
      [∀ n j, Fintype (V n j)] [∀ n j, DecidableEq (V n j)]
      (G : ∀ n : ℕ, ∀ j : Fin n, SimpleGraph (V n j))
      [∀ n j, DecidableRel (G n j).Adj],
      (∀ n j, (G n j).edgeSet.Nonempty) →
      (∀ n j, (G n j).maxDegree ≤ C) →
      (∀ n : ℕ, ∀ j : Fin n, (n : ℝ) ^ (-γ) ≤ (G n j).edgeIsoperimetricConst) →
      Filter.Tendsto (fun n : ℕ ↦
        ((SimpleGraph.piBoxProd (G n)).bondMeasure
          (clampedUnitProb ((1 + ε) / (SimpleGraph.piBoxProd (G n)).averageDegree))).real
          {ω | c₁ * (Fintype.card (∀ j : Fin n, V n j) : ℝ) ≤
            (((SimpleGraph.piBoxProd (G n)).bondOpenGraph ω).largestComponentOrder : ℝ)})
        Filter.atTop (nhds 1)) :=
  ⟨fun {_} _ _ G _ hedge hmax hiso ↦
      tendsto_bondMeasure_largestComponentOrder_subcritical G hedge hmax hiso hε0 hε1,
    tendsto_bondMeasure_largestComponentOrder_supercritical hε0⟩

end BalancedPartitionMerger

/-! ### 4. Intended-Domain Specializations and Non-Regular Joint Non-Vacuity -/

section SpecializationsAndNonVacuity

/-- **Supercritical giant component on the $n$-dimensional binary hypercube** (`hypercubeFactors`,
recovering Ajtai–Komlós–Szemerédi 1982): for every `ε > 0`, bond percolation at density
`(1 + ε) / n` on $Q_n$ produces an open component of order `≥ c₁ * 2 ^ n` a.a.s. -/
theorem tendsto_bondMeasure_largestComponentOrder_supercritical_hypercubeFactors
    {ε : ℝ} (hε0 : 0 < ε) :
    ∃ c₁ > 0, Filter.Tendsto (fun n : ℕ ↦
      ((SimpleGraph.piBoxProd (hypercubeFactors n)).bondMeasure
        (clampedUnitProb ((1 + ε) / (n : ℝ)))).real
        {ω | c₁ * (2 : ℝ) ^ n ≤
          (((SimpleGraph.piBoxProd (hypercubeFactors n)).bondOpenGraph
            ω).largestComponentOrder : ℝ)})
      Filter.atTop (nhds 1) := by
  classical
  have hiso : ∀ n : ℕ, ∀ j : Fin n,
      (n : ℝ) ^ (-(1 : ℝ)) ≤ (hypercubeFactors n j).edgeIsoperimetricConst := fun n j ↦ by
    rw [Real.rpow_neg_one, edgeIsoperimetricConst_hypercubeFactors]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast j.pos)
  obtain ⟨c₁, hc₁, hmain_all⟩ :=
    tendsto_bondMeasure_largestComponentOrder_supercritical (C := 1) (γ := 1) hε0
  have hmain := hmain_all hypercubeFactors edgeSet_nonempty_hypercubeFactors
    (fun n j ↦ (maxDegree_hypercubeFactors n j).le) hiso
  refine ⟨c₁, hc₁, hmain.congr fun n ↦ ?_⟩
  have hdbar : (SimpleGraph.piBoxProd (hypercubeFactors n)).averageDegree = (n : ℝ) := by
    apply le_antisymm
    · simpa using averageDegree_piBoxProd_le_mul (hypercubeFactors n)
        (connected_hypercubeFactors n) (fun j ↦ (maxDegree_hypercubeFactors n j).le)
    · exact natCast_le_averageDegree_piBoxProd (hypercubeFactors n)
        (connected_hypercubeFactors n) (edgeSet_nonempty_hypercubeFactors n)
  have hcard : (Fintype.card (Fin n → Fin 2) : ℝ) = (2 : ℝ) ^ n := by simp
  rw [hdbar, hcard]

/-- **Sharp giant-component threshold on the binary hypercube** (Erdős–Spencer 1979 +
Ajtai–Komlós–Szemerédi 1982). -/
theorem main_theorem_hypercubeFactors {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Filter.Tendsto (fun n : ℕ ↦
      ((SimpleGraph.piBoxProd (hypercubeFactors n)).bondMeasure
        (clampedUnitProb ((1 - ε) / (n : ℝ)))).real
        {ω | (((SimpleGraph.piBoxProd (hypercubeFactors n)).bondOpenGraph
            ω).largestComponentOrder : ℝ) ≤
          Real.exp (-ε ^ 2 * (n : ℝ) / 9) * (2 : ℝ) ^ n})
      Filter.atTop (nhds 1) ∧
    ∃ c₁ > 0, Filter.Tendsto (fun n : ℕ ↦
      ((SimpleGraph.piBoxProd (hypercubeFactors n)).bondMeasure
        (clampedUnitProb ((1 + ε) / (n : ℝ)))).real
        {ω | c₁ * (2 : ℝ) ^ n ≤
          (((SimpleGraph.piBoxProd (hypercubeFactors n)).bondOpenGraph
            ω).largestComponentOrder : ℝ)})
      Filter.atTop (nhds 1) :=
  ⟨tendsto_bondMeasure_largestComponentOrder_subcritical_hypercubeFactors hε0 hε1,
    tendsto_bondMeasure_largestComponentOrder_supercritical_hypercubeFactors hε0⟩

/-- **Supercritical giant component on bounded-length heterogeneous path-product graphs**: for any
profile `m : ∀ n : ℕ, Fin n → ℕ` with `m n j + 2 ≤ n` for all `n ≥ 2`, bond percolation at
`(1 + ε) / d̄` produces a linear-sized open component a.a.s. -/
theorem tendsto_bondMeasure_largestComponentOrder_supercritical_boundedPathFactors
    (m : ∀ n : ℕ, Fin n → ℕ)
    (hm : ∀ n : ℕ, 2 ≤ n → ∀ j : Fin n, m n j + 2 ≤ n)
    [∀ n j, DecidableRel (heterogeneousFactors (m n) j).Adj]
    {ε : ℝ} (hε0 : 0 < ε) :
    ∃ c₁ > 0, Filter.Tendsto (fun n : ℕ ↦
      ((SimpleGraph.piBoxProd (heterogeneousFactors (m n))).bondMeasure
        (clampedUnitProb
          ((1 + ε) / (SimpleGraph.piBoxProd (heterogeneousFactors (m n))).averageDegree))).real
        {ω | c₁ * (Fintype.card (∀ j : Fin n, Fin (m n j + 2)) : ℝ) ≤
          (((SimpleGraph.piBoxProd (heterogeneousFactors (m n))).bondOpenGraph
            ω).largestComponentOrder : ℝ)})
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
  obtain ⟨c₁, hc₁, hmain_all⟩ :=
    tendsto_bondMeasure_largestComponentOrder_supercritical (C := 2) (γ := 1) hε0
  have hmain := hmain_all (fun n ↦ heterogeneousFactors (m' n))
    (fun n ↦ edgeSet_nonempty_heterogeneousFactors (m' n))
    (fun n j ↦ maxDegree_heterogeneousFactors_le (m' n) j) hiso
  refine ⟨c₁, hc₁, hmain.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn2
  let term (f : Fin n → ℕ) [∀ j, DecidableEq (Fin (f j + 2))]
      [∀ j, DecidableRel (heterogeneousFactors f j).Adj] : ℝ :=
    ((SimpleGraph.piBoxProd (heterogeneousFactors f)).bondMeasure
      (clampedUnitProb
        ((1 + ε) / (SimpleGraph.piBoxProd (heterogeneousFactors f)).averageDegree))).real
      {ω | c₁ * (Fintype.card (∀ j : Fin n, Fin (f j + 2)) : ℝ) ≤
        (((SimpleGraph.piBoxProd (heterogeneousFactors f)).bondOpenGraph
          ω).largestComponentOrder : ℝ)}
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

/-- **Sharp giant-component threshold on bounded-length heterogeneous path-product graphs**:
combines the subcritical upper bound and supercritical giant-component lower bound for any profile
`m` satisfying `m n j + 2 ≤ n` for all `n ≥ 2`. -/
theorem main_theorem_boundedPathFactors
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
      Filter.atTop (nhds 1) ∧
    ∃ c₁ > 0, Filter.Tendsto (fun n : ℕ ↦
      ((SimpleGraph.piBoxProd (heterogeneousFactors (m n))).bondMeasure
        (clampedUnitProb
          ((1 + ε) / (SimpleGraph.piBoxProd (heterogeneousFactors (m n))).averageDegree))).real
        {ω | c₁ * (Fintype.card (∀ j : Fin n, Fin (m n j + 2)) : ℝ) ≤
          (((SimpleGraph.piBoxProd (heterogeneousFactors (m n))).bondOpenGraph
            ω).largestComponentOrder : ℝ)})
      Filter.atTop (nhds 1) :=
  ⟨tendsto_bondMeasure_largestComponentOrder_subcritical_boundedPathFactors m hm hε0 hε1,
    tendsto_bondMeasure_largestComponentOrder_supercritical_boundedPathFactors m hm hε0⟩

/-- Concrete non-regular alternating path-length profile (`P_2` on even coordinates, `P_3` on odd
coordinates for `n ≥ 3`). -/
@[nolint defsWithUnderscore]
def alternatingPathProfile (n : ℕ) (j : Fin n) : ℕ :=
  if 3 ≤ n then (j : ℕ) % 2 else 0

theorem alternatingPathProfile_def (n : ℕ) (j : Fin n) :
    alternatingPathProfile n j = if 3 ≤ n then (j : ℕ) % 2 else 0 := by rfl

/-- **Intended-domain joint non-vacuity witness**: the concrete non-regular product family
`heterogeneousFactors (alternatingPathProfile n)` (`P_2 □ P_3 □ P_2 □ …` for `n ≥ 3`) jointly
satisfies all standing hypotheses of `main_theorem` (`C = 2`, `γ = 1`), has non-constant vertex
degrees for every `n ≥ 3`, and exhibits the sharp threshold at `1 / d̄`. -/
theorem exists_nonregular_product_sharp_threshold {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let G := fun n ↦ heterogeneousFactors (alternatingPathProfile n)
    (∀ n j, (G n j).Connected) ∧
    (∀ n j, (G n j).edgeSet.Nonempty) ∧
    (∀ n j, @SimpleGraph.maxDegree _ (G n j) _ (Classical.decRel _) ≤ 2) ∧
    (∀ n : ℕ, ∀ j : Fin n, (n : ℝ) ^ (-(1 : ℝ)) ≤ (G n j).edgeIsoperimetricConst) ∧
    (∀ n : ℕ, 3 ≤ n → ∃ u v : ∀ j : Fin n, Fin (alternatingPathProfile n j + 2),
      ((piBoxProd (G n)).neighborSet u).ncard ≠
        ((piBoxProd (G n)).neighborSet v).ncard) ∧
    Filter.Tendsto (fun n : ℕ ↦
      ((piBoxProd (G n)).bondMeasure
        (clampedUnitProb ((1 - ε) /
          @SimpleGraph.averageDegree _ _ (piBoxProd (G n)) (Classical.decRel _)))).real
        {ω | (((piBoxProd (G n)).bondOpenGraph ω).largestComponentOrder : ℝ) ≤
          Real.exp (-ε ^ 2 * (n : ℝ) / (9 * (2 : ℝ) ^ 2)) *
            (Fintype.card (∀ j : Fin n, Fin (alternatingPathProfile n j + 2)) : ℝ)})
      Filter.atTop (nhds 1) ∧
    ∃ c₁ > 0, Filter.Tendsto (fun n : ℕ ↦
      ((piBoxProd (G n)).bondMeasure
        (clampedUnitProb ((1 + ε) /
          @SimpleGraph.averageDegree _ _ (piBoxProd (G n)) (Classical.decRel _)))).real
        {ω | c₁ * (Fintype.card (∀ j : Fin n, Fin (alternatingPathProfile n j + 2)) : ℝ) ≤
          (((piBoxProd (G n)).bondOpenGraph ω).largestComponentOrder : ℝ)})
      Filter.atTop (nhds 1) := by
  classical
  let G := fun n ↦ heterogeneousFactors (alternatingPathProfile n)
  have hiso : ∀ n : ℕ, ∀ j : Fin n, (n : ℝ) ^ (-(1 : ℝ)) ≤ (G n j).edgeIsoperimetricConst :=
    fun n j ↦ by
      rw [Real.rpow_neg_one]
      by_cases hn3 : 3 ≤ n
      · have hle : alternatingPathProfile n j + 2 ≤ n := by
          rw [alternatingPathProfile_def]; simp only [hn3, ↓reduceIte]; omega
        exact (inv_anti₀ (by positivity) (by exact_mod_cast hle)).trans
          (edgeIsoperimetricConst_heterogeneousFactors_ge (alternatingPathProfile n) j)
      · have hm0 : alternatingPathProfile n j = 0 := by simp [alternatingPathProfile_def, hn3]
        dsimp [G]
        rw [heterogeneousFactors_apply, hm0, zero_add, SimpleGraph.pathGraph_two_eq_top,
          SimpleGraph.edgeIsoperimetricConst_top_fin_two]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast j.pos)
  have hnonreg : ∀ n : ℕ, 3 ≤ n → ∃ u v : ∀ j : Fin n, Fin (alternatingPathProfile n j + 2),
      ((piBoxProd (G n)).neighborSet u).ncard ≠
        ((piBoxProd (G n)).neighborSet v).ncard := fun n hn3 ↦ by
    let j₁ : Fin n := ⟨1, by omega⟩
    let u : ∀ j : Fin n, Fin (alternatingPathProfile n j + 2) := fun _ ↦ ⟨0, by omega⟩
    let v : ∀ j : Fin n, Fin (alternatingPathProfile n j + 2) := Function.update u j₁ ⟨1, by omega⟩
    refine ⟨u, v, fun heq ↦ ?_⟩
    rw [(piBoxProd (G n)).ncard_neighborSet u, (piBoxProd (G n)).ncard_neighborSet v] at heq
    have hsum_eq : ∑ j : Fin n, ((G n j).degree (u j) : ℝ) =
        ∑ j : Fin n, ((G n j).degree (v j) : ℝ) := by
      rw [← degree_piBoxProd_cast_eq_sum, ← degree_piBoxProd_cast_eq_sum]
      exact congrArg Nat.cast heq
    have hdiff : ((G n j₁).degree (u j₁) : ℝ) - ((G n j₁).degree (v j₁) : ℝ) = 0 := by
      have h0 : ∑ j : Fin n, (((G n j).degree (u j) : ℝ) - ((G n j).degree (v j) : ℝ)) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
      rw [← h0]
      exact (Finset.sum_eq_single j₁
        (fun j _ hj ↦ sub_eq_zero.mpr
          (congrArg (fun x ↦ ((G n j).degree x : ℝ)) (Function.update_of_ne hj _ _).symm))
        (fun h ↦ False.elim (h (Finset.mem_univ j₁)))).symm
    have hlen : alternatingPathProfile n j₁ = 1 := by simp [alternatingPathProfile_def, hn3, j₁]
    let degFin (k : ℕ) (x : Fin (k + 2)) : ℕ := ((pathGraph (k + 2)).neighborSet x).ncard
    have hcongr_fin {k₁ k₂ : ℕ} (hk : k₁ = k₂) (x : Fin (k₁ + 2)) (y : Fin (k₂ + 2))
        (hval : (x : ℕ) = (y : ℕ)) : degFin k₁ x = degFin k₂ y := by
      subst hk; obtain rfl := Fin.ext hval; rfl
    have hdeg_u : (G n j₁).degree (u j₁) = 1 := by
      rw [← (G n j₁).ncard_neighborSet (u j₁)]
      dsimp [G]; rw [heterogeneousFactors_apply]
      have h1 : (pathGraph 3).neighborSet (0 : Fin 3) = {(1 : Fin 3)} := by
        ext x; fin_cases x <;> simp [mem_neighborSet, pathGraph_adj]
      exact (hcongr_fin hlen (u j₁) (0 : Fin 3) rfl).trans
        ((congrArg Set.ncard h1).trans (Set.ncard_singleton _))
    have hdeg_v : (G n j₁).degree (v j₁) = 2 := by
      rw [← (G n j₁).ncard_neighborSet (v j₁)]
      have hv1 : v j₁ = ⟨1, by omega⟩ := by simp [v]
      dsimp [G]; rw [heterogeneousFactors_apply]
      have h2 : (pathGraph 3).neighborSet (1 : Fin 3) = {(0 : Fin 3), (2 : Fin 3)} := by
        ext x; fin_cases x <;> simp [mem_neighborSet, pathGraph_adj]
      exact (hcongr_fin hlen (v j₁) (1 : Fin 3) (congrArg Fin.val hv1)).trans
        ((congrArg Set.ncard h2).trans (Set.ncard_pair (by decide)))
    rw [hdeg_u, hdeg_v] at hdiff; norm_num at hdiff
  have hmain_all := main_theorem (C := 2) (γ := 1) hε0 hε1
  have hsub := hmain_all.1 G
    (fun n ↦ edgeSet_nonempty_heterogeneousFactors (alternatingPathProfile n))
    (fun n j ↦ maxDegree_heterogeneousFactors_le (alternatingPathProfile n) j) hiso
  refine ⟨fun n ↦ connected_heterogeneousFactors (alternatingPathProfile n),
    fun n ↦ edgeSet_nonempty_heterogeneousFactors (alternatingPathProfile n),
    fun n j ↦ maxDegree_heterogeneousFactors_le (alternatingPathProfile n) j,
    hiso, hnonreg, ?_, ?_⟩
  · refine hsub.congr fun n ↦ ?_
    have havg : (piBoxProd (G n)).averageDegree =
        @SimpleGraph.averageDegree _ _ (piBoxProd (G n)) (Classical.decRel _) := by congr 1
    have hexp : -ε ^ 2 * (n : ℝ) / (9 * ((2 : ℕ) : ℝ) ^ 2) =
        -ε ^ 2 * (n : ℝ) / (9 * (2 : ℝ) ^ 2) := by norm_num
    rw [havg, hexp]
  · obtain ⟨c₁, hc₁, hsup_all⟩ := hmain_all.2
    have hsup := hsup_all G
      (fun n ↦ edgeSet_nonempty_heterogeneousFactors (alternatingPathProfile n))
      (fun n j ↦ maxDegree_heterogeneousFactors_le (alternatingPathProfile n) j) hiso
    refine ⟨c₁, hc₁, hsup.congr fun n ↦ ?_⟩
    have havg : (piBoxProd (G n)).averageDegree =
        @SimpleGraph.averageDegree _ _ (piBoxProd (G n)) (Classical.decRel _) := by congr 1
    rw [havg]

end SpecializationsAndNonVacuity

end Papers.arxiv_2103_07325

end
