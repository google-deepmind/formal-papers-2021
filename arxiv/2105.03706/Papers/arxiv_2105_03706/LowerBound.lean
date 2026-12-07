module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Griffin Johnston, Michael Tait, and Craig
   Timmons, "Upper and lower bounds on the size of $B_k[g]$ sets", arXiv:2105.03706 (v2),
   https://arxiv.org/abs/2105.03706. Original paper copyright (c) 2021 Griffin Johnston, Michael
   Tait, and Craig Timmons, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2105_03706.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2105_03706.BoseChowla
import Papers.arxiv_2105_03706.PrimesInAP

/-!
# Asymptotic Lower Bounds on $F_{k,g}(n)$ and Non-Degenerate Sidon Witnesses

This module proves the prime-power and asymptotic lower bounds on the extremal $B_k[g]$
cardinality `maxAddSidonCard k g n` ($F_{k,g}(n)$) in Section 3 of Johnston, Tait, and Timmons
(`arXiv:2105.03706v2`), combines the $k = 2, g = 1$ lower bound with the Erdős–Turán upper bound
to establish the classical asymptotic equivalence $F_{2,1}(n) \sim n^{1/2}$, and constructs
arbitrarily large non-degenerate $B_k[g]$ subsets of $\{1, \dots, n\}$ with strictly positive
empirical variance.

## Main declarations

All declarations below live in `Papers.arxiv_2105_03706`:

* **Prime-power lower bound on $F_{k,g}(n)$**: `le_maxAddSidonCard_of_isPrimePow`.
* **Asymptotic lower bounds on $F_{k,g}(n)$**:
  `eventually_one_sub_mul_rpow_le_maxAddSidonCard`,
  `exists_tendsto_zero_one_sub_mul_rpow_le_maxAddSidonCard`.
* **Boundedness and `liminf` lower bound**:
  `isBoundedUnder_le_maxAddSidonCard_div_rpow`,
  `isBoundedUnder_ge_maxAddSidonCard_div_rpow`,
  `isCoboundedUnder_ge_maxAddSidonCard_div_rpow`,
  `one_le_liminf_maxAddSidonCard_div_rpow`.
* **Asymptotic equivalence for Sidon sets ($k = 2, g = 1$)**:
  `maxAddSidonCard_two_one_lt_sqrt_add`,
  `tendsto_maxAddSidonCard_two_one_div_sqrt`.
* **Unbounded non-degenerate witnesses**:
  `exists_unbounded_nondegenerate_isAddSidonOfOrder`,
  `exists_unbounded_nondegenerate_isAddSidonOfOrder_of_one_le`.

## Source correspondence

* Section 1 (`main.tex`, line 52, $F_{2,1}(n) \sim n^{1/2}$):
  `maxAddSidonCard_two_one_lt_sqrt_add`, `tendsto_maxAddSidonCard_two_one_div_sqrt`.
* Section 1 & Section 3 (Theorem 1.9, `main.tex`, lines 131–133, 455–485):
  `le_maxAddSidonCard_of_isPrimePow`,
  `eventually_one_sub_mul_rpow_le_maxAddSidonCard`,
  `exists_tendsto_zero_one_sub_mul_rpow_le_maxAddSidonCard`,
  `isBoundedUnder_le_maxAddSidonCard_div_rpow`,
  `isBoundedUnder_ge_maxAddSidonCard_div_rpow`,
  `isCoboundedUnder_ge_maxAddSidonCard_div_rpow`,
  `one_le_liminf_maxAddSidonCard_div_rpow`.
* Joint Section 2–3 non-degeneracy witness:
  `exists_unbounded_nondegenerate_isAddSidonOfOrder`,
  `exists_unbounded_nondegenerate_isAddSidonOfOrder_of_one_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_03706

private lemma tendsto_mul_nat_rpow_atTop {k g : ℕ} (hk : 1 ≤ k) (hg : 1 ≤ g) :
    Filter.Tendsto (fun n : ℕ ↦ ((g * n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
      Filter.atTop Filter.atTop := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hp_pos : (0 : ℝ) < (1 : ℝ) / (k : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    exact one_div_pos.mpr hk_pos
  have hgn : Filter.Tendsto (fun n : ℕ ↦ ((g * n : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    simpa only [Nat.cast_mul] using tendsto_natCast_atTop_atTop.const_mul_atTop hg_pos
  exact (_root_.tendsto_rpow_atTop hp_pos).comp hgn

/-! ### Prime-Power and Asymptotic Lower Bounds on $F_{k,g}(n)$ -/

/-- Prime-power lower bound on `maxAddSidonCard`: if `2 ≤ k`, `1 ≤ g`, `q` is a prime power
with `g ∣ q - 1`, and `(q ^ k - 1) / g ≤ n`, then `q ≤ maxAddSidonCard k g n`. -/
theorem le_maxAddSidonCard_of_isPrimePow {k g q n : ℕ} (hk : 2 ≤ k) (hg : 1 ≤ g)
    (hq : IsPrimePow q) (hdvd : g ∣ q - 1) (hn : (q ^ k - 1) / g ≤ n) :
    q ≤ maxAddSidonCard k g n := by
  obtain ⟨A, hA, hcard, hSidon⟩ :=
    exists_subset_Icc_isAddSidonOfOrder_of_isPrimePow hk hg hq hdvd hn
  exact hcard ▸ card_le_maxAddSidonCard hA hSidon

/-- Eventual `(1 - ε) * (g * n) ^ (1 / k)` lower bound on `maxAddSidonCard k g n` for every
`2 ≤ k`, `1 ≤ g`, and `0 < ε`. -/
theorem eventually_one_sub_mul_rpow_le_maxAddSidonCard {k g : ℕ} (hk : 2 ≤ k) (hg : 1 ≤ g)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (1 - ε) * ((g * n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ (maxAddSidonCard k g n : ℝ) := by
  by_cases hε1 : 1 ≤ ε
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    have hnonpos : 1 - ε ≤ 0 := by linarith
    have hrpow_nonneg : 0 ≤ ((g * n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact (mul_nonpos_of_nonpos_of_nonneg hnonpos hrpow_nonneg).trans (Nat.cast_nonneg _)
  · have hε1' : ε < 1 := not_le.mp hε1
    let ε' : ℝ := ε / 2
    have hε'_pos : 0 < ε' := half_pos hε
    have hε'_lt : ε' < 1 := by dsimp only [ε']; linarith
    have hp_le : (1 : ℝ) / (k : ℝ) ≤ 1 :=
      (div_le_one (by positivity : (0 : ℝ) < (k : ℝ))).mpr (by exact_mod_cast (by omega : 1 ≤ k))
    have hbase : 1 - ε' ≤ (1 - ε') ^ ((1 : ℝ) / (k : ℝ)) := by
      have hu_pos : 0 < 1 - ε' := sub_pos.mpr hε'_lt
      have hu_le : 1 - ε' ≤ 1 := sub_le_self 1 hε'_pos.le
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hu_pos hu_le hp_le
    have hprime := eventually_exists_prime_in_progression_window hk hg hε'_pos hε'_lt
    have hbig : ∀ᶠ n : ℕ in Filter.atTop,
        1 ≤ ε' * ((g * n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
      ((tendsto_mul_nat_rpow_atTop (by omega) hg).const_mul_atTop hε'_pos).eventually_ge_atTop 1
    filter_upwards [hprime, hbig] with n ⟨_, q, hq, hdvd, hαq, _, hqn⟩ hmul
    have hcard_le : (q : ℝ) ≤ (maxAddSidonCard k g n : ℝ) := by
      exact_mod_cast le_maxAddSidonCard_of_isPrimePow hk hg hq.isPrimePow hdvd hqn
    let b : ℝ := ((g * n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ))
    have hb_nonneg : 0 ≤ b := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hfloor : (1 - ε') ^ ((1 : ℝ) / (k : ℝ)) * b - 1 ≤ (q : ℝ) := by
      have h1 : (1 - ε') ^ ((1 : ℝ) / (k : ℝ)) * b - 1 <
          (⌊(1 - ε') ^ ((1 : ℝ) / (k : ℝ)) * b⌋₊ : ℝ) :=
        Nat.sub_one_lt_floor _
      have h2 : (⌊(1 - ε') ^ ((1 : ℝ) / (k : ℝ)) * b⌋₊ : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast hαq
      exact h1.le.trans h2
    have hchain : (1 - ε) * b ≤ (1 - ε') ^ ((1 : ℝ) / (k : ℝ)) * b - 1 := by
      have h1 : (1 - ε) * b = (1 - ε') * b - ε' * b := by dsimp only [ε']; ring
      have h2 : (1 - ε') * b ≤ (1 - ε') ^ ((1 : ℝ) / (k : ℝ)) * b :=
        mul_le_mul_of_nonneg_right hbase hb_nonneg
      linarith
    exact (hchain.trans hfloor).trans hcard_le

/-- Explicit `(1 - o(1)) * (g * n) ^ (1 / k)` lower bound on `maxAddSidonCard k g n` valid
for all `n : ℕ` whenever `2 ≤ k` and `1 ≤ g`. -/
theorem exists_tendsto_zero_one_sub_mul_rpow_le_maxAddSidonCard {k g : ℕ} (hk : 2 ≤ k)
    (hg : 1 ≤ g) :
    ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ n : ℕ, (1 - o n) * ((g * n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤
        (maxAddSidonCard k g n : ℝ) := by
  let b : ℕ → ℝ := fun n ↦ ((g * n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ))
  let o : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else max 0 (1 - (maxAddSidonCard k g n : ℝ) / b n)
  refine ⟨o, ?_, fun n ↦ ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have hev := eventually_one_sub_mul_rpow_le_maxAddSidonCard hk hg hε2
    have hge1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev.and hge1)
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hlow, hn1⟩ := hN n hn
    have hn0 : n ≠ 0 := by omega
    have hb_pos : 0 < b n := by
      have hgn_pos : (0 : ℝ) < ((g * n : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos hg hn1
      exact Real.rpow_pos_of_pos hgn_pos _
    have hdiv : 1 - ε / 2 ≤ (maxAddSidonCard k g n : ℝ) / b n :=
      (le_div_iff₀ hb_pos).mpr hlow
    have ho_nonneg : 0 ≤ o n := by
      simp only [o, hn0, ↓reduceIte]
      exact le_max_left _ _
    have ho_le : o n ≤ ε / 2 := by
      simp only [o, hn0, ↓reduceIte]
      exact max_le hε2.le (by linarith)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ho_nonneg]
    linarith
  · by_cases hn0 : n = 0
    · subst hn0
      have hk_inv_ne : ((k : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      simp [b, o, Real.zero_rpow hk_inv_ne]
    · have hb_pos : 0 < b n := by
        have hgn_pos : (0 : ℝ) < ((g * n : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos hg (Nat.pos_of_ne_zero hn0)
        exact Real.rpow_pos_of_pos hgn_pos _
      have hsub : 1 - (maxAddSidonCard k g n : ℝ) / b n ≤ o n := by
        simp only [o, hn0, ↓reduceIte]
        exact le_max_right _ _
      have hle_div : 1 - o n ≤ (maxAddSidonCard k g n : ℝ) / b n := by linarith
      exact (le_div_iff₀ hb_pos).mp hle_div

/-! ### Boundedness and `liminf` Lower Bound -/

/-- For `1 ≤ k` and `1 ≤ g`, the normalized ratio `F_{k,g}(n) / (g * n) ^ (1 / k)` is
eventually bounded above. -/
theorem isBoundedUnder_le_maxAddSidonCard_div_rpow {k g : ℕ} (hk : 1 ≤ k) (hg : 1 ≤ g) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (maxAddSidonCard k g n : ℝ) / ((g * n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ))) := by
  refine Filter.isBoundedUnder_of_eventually_le
    (a := ((k.factorial * k : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hgn_pos : (0 : ℝ) < ((g * n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hg hn
  have hb_pos : 0 < ((g * n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := Real.rpow_pos_of_pos hgn_pos _
  rw [div_le_iff₀ hb_pos]
  have htriv := maxAddSidonCard_le_trivial (g := g) (n := n) hk
  have hcast : ((g * k.factorial * k * n : ℕ) : ℝ) =
      ((k.factorial * k : ℕ) : ℝ) * ((g * n : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hcast, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at htriv
  exact htriv

/-- For all `k` and `g`, the normalized ratio `F_{k,g}(n) / (g * n) ^ (1 / k)` is bounded below
by `0`. -/
theorem isBoundedUnder_ge_maxAddSidonCard_div_rpow (k g : ℕ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ (maxAddSidonCard k g n : ℝ) / ((g * n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ))) :=
  Filter.isBoundedUnder_of ⟨0, fun _ ↦
    div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)⟩

/-- For `1 ≤ k` and `1 ≤ g`, the normalized ratio `F_{k,g}(n) / (g * n) ^ (1 / k)` is
cobounded below at `Filter.atTop`, guarding `Filter.liminf` against degenerate defaults. -/
theorem isCoboundedUnder_ge_maxAddSidonCard_div_rpow {k g : ℕ} (hk : 1 ≤ k) (hg : 1 ≤ g) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ (maxAddSidonCard k g n : ℝ) / ((g * n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ))) :=
  (isBoundedUnder_le_maxAddSidonCard_div_rpow hk hg).isCoboundedUnder_ge

/-- Ratio `liminf` lower bound: for `2 ≤ k` and `1 ≤ g`,
`1 ≤ Filter.liminf (fun n ↦ F_{k,g}(n) / (g * n) ^ (1 / k)) Filter.atTop`. -/
theorem one_le_liminf_maxAddSidonCard_div_rpow {k g : ℕ} (hk : 2 ≤ k) (hg : 1 ≤ g) :
    1 ≤ Filter.liminf
      (fun n : ℕ ↦ (maxAddSidonCard k g n : ℝ) / ((g * n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
      Filter.atTop := by
  let u : ℕ → ℝ := fun n ↦
    (maxAddSidonCard k g n : ℝ) / ((g * n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ))
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop u :=
    isCoboundedUnder_ge_maxAddSidonCard_div_rpow (by omega) hg
  have hsub_le : ∀ ε : ℝ, 0 < ε → 1 - ε ≤ Filter.liminf u Filter.atTop := by
    intro ε hε
    refine Filter.le_liminf_of_le hcobdd ?_
    filter_upwards [eventually_one_sub_mul_rpow_le_maxAddSidonCard hk hg hε,
      Filter.eventually_ge_atTop 1] with n hlow hn
    have hgn_pos : (0 : ℝ) < ((g * n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hg hn
    have hb_pos : 0 < ((g * n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := Real.rpow_pos_of_pos hgn_pos _
    exact (le_div_iff₀ hb_pos).mpr hlow
  by_contra! hlt
  have hε : 0 < (1 - Filter.liminf u Filter.atTop) / 2 := half_pos (sub_pos.mpr hlt)
  linarith [hsub_le _ hε]

/-! ### Asymptotic Equivalence for Sidon Sets ($k = 2, g = 1$) -/

/-- Erdős–Turán upper bound on the Sidon extremal function: for `1 ≤ n`,
`maxAddSidonCard 2 1 n < √n + n ^ (1 / 4) + 1`. -/
theorem maxAddSidonCard_two_one_lt_sqrt_add {n : ℕ} (hn : 1 ≤ n) :
    (maxAddSidonCard 2 1 n : ℝ) < Real.sqrt (n : ℝ) + (n : ℝ) ^ ((1 : ℝ) / 4) + 1 := by
  obtain ⟨A, hA, hSidon, hcard⟩ :=
    exists_subset_Icc_isAddSidonOfOrder_card_eq (k := 2) (g := 1) (n := n) (Or.inl (by omega))
  let f : ℤ → ℕ := fun z ↦ (z - 1).toNat
  let A' : Finset ℕ := A.image f
  have hf_inj : (A : Set ℤ).InjOn f := fun z₁ hz₁ z₂ hz₂ hEq ↦ by
    have hz₁_lo : 1 ≤ z₁ := (Finset.mem_Icc.mp (hA (Finset.mem_coe.mp hz₁))).1
    have hz₂_lo : 1 ≤ z₂ := (Finset.mem_Icc.mp (hA (Finset.mem_coe.mp hz₂))).1
    dsimp only [f] at hEq
    omega
  have hA'_sub : A' ⊆ Finset.range n := by
    intro m hm
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hz_lo, hz_hi⟩ := Finset.mem_Icc.mp (hA hz)
    rw [Finset.mem_range]
    dsimp only [f]
    omega
  have hA'_sidon : Set.IsAddSidon (A' : Set ℕ) := by
    have hSidon2 := Set.isAddSidonOfOrder_two_one_iff_isAddSidon.mp hSidon
    intro a ha b hb c hc d hd hsum
    obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨z₂, hz₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    obtain ⟨z₃, hz₃, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
    obtain ⟨z₄, hz₄, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hd)
    have h1 := (Finset.mem_Icc.mp (hA hz₁)).1
    have h2 := (Finset.mem_Icc.mp (hA hz₂)).1
    have h3 := (Finset.mem_Icc.mp (hA hz₃)).1
    have h4 := (Finset.mem_Icc.mp (hA hz₄)).1
    have hz_sum : z₁ + z₂ = z₃ + z₄ := by
      dsimp only [f] at hsum
      omega
    rcases hSidon2 (Finset.mem_coe.mpr hz₁) (Finset.mem_coe.mpr hz₂)
        (Finset.mem_coe.mpr hz₃) (Finset.mem_coe.mpr hz₄) hz_sum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hcard_eq : A'.card = maxAddSidonCard 2 1 n := by
    rw [Finset.card_image_of_injOn hf_inj, hcard]
  simpa only [hcard_eq] using Finset.card_lt_sqrt_add_rpow_quarter_add_one hn hA'_sub hA'_sidon

/-- Classical asymptotic equivalence for Sidon sets ($k = 2, g = 1$):
`maxAddSidonCard 2 1 n / √n → 1` as `n → ∞`. -/
theorem tendsto_maxAddSidonCard_two_one_div_sqrt :
    Filter.Tendsto (fun n : ℕ ↦ (maxAddSidonCard 2 1 n : ℝ) / Real.sqrt (n : ℝ))
      Filter.atTop (nhds 1) := by
  let u : ℕ → ℝ := fun n ↦ (maxAddSidonCard 2 1 n : ℝ) / Real.sqrt (n : ℝ)
  let v : ℕ → ℝ := fun n ↦ 1 + (n : ℝ) ^ (-(1 / 4 : ℝ)) + (Real.sqrt (n : ℝ))⁻¹
  have hv_lim : Filter.Tendsto v Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4 : ℝ))) Filter.atTop (nhds 0) :=
      (_root_.tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [add_zero] using (tendsto_const_nhds.add h1).add h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hlow := eventually_one_sub_mul_rpow_le_maxAddSidonCard (k := 2) (g := 1)
    (by omega) (by omega) hε2
  have hup_lim : ∀ᶠ n : ℕ in Filter.atTop, v n < 1 + ε / 2 :=
    (tendsto_order.mp hv_lim).2 (1 + ε / 2) (by linarith)
  have hge1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlow.and (hup_lim.and hge1))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hlow_n, hup_n, hn1⟩ := hN n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_eq : ((1 * n : ℕ) : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) = Real.sqrt (n : ℝ) := by
    rw [one_mul, Real.sqrt_eq_rpow]
    norm_num
  have hlow_div : 1 - ε / 2 ≤ u n := by
    rw [hsqrt_eq] at hlow_n
    exact (le_div_iff₀ hsqrt_pos).mpr hlow_n
  have hu_lt_v : u n < v n := by
    have hlt := maxAddSidonCard_two_one_lt_sqrt_add hn1
    have hdiv :
        u n < (Real.sqrt (n : ℝ) + (n : ℝ) ^ ((1 : ℝ) / 4) + 1) / Real.sqrt (n : ℝ) :=
      div_lt_div_of_pos_right hlt hsqrt_pos
    have hrew :
        (Real.sqrt (n : ℝ) + (n : ℝ) ^ ((1 : ℝ) / 4) + 1) / Real.sqrt (n : ℝ) = v n := by
      have hdiv_sqrt : Real.sqrt (n : ℝ) / Real.sqrt (n : ℝ) = 1 := div_self hsqrt_pos.ne'
      have hdiv_rpow :
          (n : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt (n : ℝ) = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn_pos]
        norm_num
      rw [add_div, add_div, hdiv_sqrt, hdiv_rpow]
      simp only [v, one_div]
    exact hrew ▸ hdiv
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### Joint Intended-Domain Witnesses -/

/-- Unbounded non-degenerate $B_k[g]$ witness: for every `2 ≤ k`, `1 ≤ g`, and `M : ℕ`, there
exist `n : ℕ` (`1 ≤ n`) and `A : Finset ℤ` inside `{1, ..., n}` that is an additive $B_k[g]$ set
of cardinality at least `M` with strictly positive empirical variance `0 < intVariance A`. -/
theorem exists_unbounded_nondegenerate_isAddSidonOfOrder {k g : ℕ} (hk : 2 ≤ k) (hg : 1 ≤ g)
    (M : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ A : Finset ℤ,
      A ⊆ Finset.Icc 1 (n : ℤ) ∧ Set.IsAddSidonOfOrder (A : Set ℤ) k g ∧
        M ≤ A.card ∧ 0 < intVariance A := by
  have hprime := eventually_exists_prime_in_progression_window hk hg
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hr_pos : 0 < (1 - (1 / 2 : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hα_atTop :
      Filter.Tendsto
        (fun n : ℕ ↦ ⌊(1 - (1 / 2 : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) *
          ((g * n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊)
        Filter.atTop Filter.atTop := by
    have hfloor_atTop : Filter.Tendsto (Nat.floor : ℝ → ℕ) Filter.atTop Filter.atTop :=
      Nat.floor_mono.tendsto_atTop_atTop fun m ↦ ⟨(m : ℝ), by rw [Nat.floor_natCast]⟩
    exact hfloor_atTop.comp
      ((tendsto_mul_nat_rpow_atTop (by omega) hg).const_mul_atTop hr_pos)
  have hα_ge : ∀ᶠ n : ℕ in Filter.atTop,
      max M 2 ≤ ⌊(1 - (1 / 2 : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) *
        ((g * n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ :=
    hα_atTop.eventually_ge_atTop (max M 2)
  have hge1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  obtain ⟨n, ⟨_, q, hq, hdvd, hαq, _, hqn⟩, hα_ge_n, hn1⟩ :=
    (hprime.and (hα_ge.and hge1)).exists
  obtain ⟨A, hA_sub, hA_card, hA_sidon⟩ :=
    exists_subset_Icc_isAddSidonOfOrder_of_isPrimePow hk hg hq.isPrimePow hdvd hqn
  have hM_le : M ≤ A.card := by omega
  have h2_le : 2 ≤ A.card := by omega
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hvar_ne : intVariance A ≠ 0 := by
    intro hvar0
    rw [intVariance_eq_zero_iff hA_ne] at hvar0
    have hcard_le1 : A.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦
      hvar0 (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy)
    omega
  have hvar_pos : 0 < intVariance A :=
    lt_of_le_of_ne (intVariance_nonneg A) hvar_ne.symm
  exact ⟨n, hn1, A, hA_sub, hA_sidon, hM_le, hvar_pos⟩

/-- Unbounded non-degenerate $B_k[g]$ witness for all `1 ≤ k`, `1 ≤ g`, and `M : ℕ`: there
exist `n : ℕ` (`1 ≤ n`) and `A : Finset ℤ` inside `{1, ..., n}` that is an additive $B_k[g]$ set
of cardinality at least `M` with strictly positive empirical variance `0 < intVariance A`. -/
theorem exists_unbounded_nondegenerate_isAddSidonOfOrder_of_one_le {k g : ℕ} (hk : 1 ≤ k)
    (hg : 1 ≤ g) (M : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ A : Finset ℤ,
      A ⊆ Finset.Icc 1 (n : ℤ) ∧ Set.IsAddSidonOfOrder (A : Set ℤ) k g ∧
        M ≤ A.card ∧ 0 < intVariance A := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · refine ⟨max M 2, by omega, Finset.Icc (1 : ℤ) ((max M 2 : ℕ) : ℤ),
      Finset.Subset.rfl, Set.isAddSidonOfOrder_one hg, ?_, ?_⟩
    · rw [Int.card_Icc (1 : ℤ) ((max M 2 : ℕ) : ℤ)]
      omega
    · rw [intVariance_Icc_one (by omega : 1 ≤ max M 2)]
      have h2 : (2 : ℝ) ≤ ((max M 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_max_right M 2
      nlinarith
  · exact exists_unbounded_nondegenerate_isAddSidonOfOrder (by omega) hg M

end Papers.arxiv_2105_03706
