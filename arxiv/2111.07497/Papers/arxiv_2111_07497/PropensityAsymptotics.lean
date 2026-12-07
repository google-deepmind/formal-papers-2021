module

/- Source paper attribution (adapted work):
   Authors: Yong Chen, Wu-Jun Gao, Lu-Yao Qiao, Ying Sheng.
   Title: The limit of mesoscopic one-way fluxes in a nonequilibrium chemical reaction
   with complex mechanism.
   Source: arXiv:2111.07497 (v1), https://arxiv.org/abs/2111.07497.
   Copyright © 2021 Yong Chen, Wu-Jun Gao, Lu-Yao Qiao, Ying Sheng.
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
   Provided without warranty (CC BY 4.0 Section 5 disclaimer of warranties).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: this adapted work does not imply endorsement by the authors. -/

public import Papers.arxiv_2111_07497.ReactionNetwork

/-!
# Large-Volume Propensity Asymptotics and Macroscopic Mass-Action Rates

Formalization of the large-volume propensity asymptotics and macroscopic rate coefficients from
Yong Chen, Wu-Jun Gao, Lu-Yao Qiao, and Ying Sheng, *The limit of mesoscopic one-way fluxes in a
nonequilibrium chemical reaction with complex mechanism* (`arXiv:2111.07497v1`): macroscopic
mass-action coefficients `a_{+\ell}` and `a_{-\ell}`, concentration scaling of falling-factorial
products, `O(V⁻¹)` propensity error estimates for arbitrary concentration-approximating particle
counts (including exact real particle numbers and integer floor counts), and single-input/output
specializations.

## Main declarations

* `ChemicalReactionNetwork.isBigO_inv_linear_of_exact`,
  `ChemicalReactionNetwork.isBigO_inv_floor_nat`,
  `ChemicalReactionNetwork.fallingProd_div_pow_eq_prod_sub`,
  `ChemicalReactionNetwork.fallingProd_div_pow_sub_isBigO`,
  `ChemicalReactionNetwork.tendsto_fallingProd_div_pow`.
* In `ChemicalReactionNetwork.MassActionKinetics`:
  `macroForwardRate`, `macroBackwardRate`, `macroForwardRate_of_isSingleInputOutput_ne_zero`,
  `macroBackwardRate_of_isSingleInputOutput_succ_ne`, `macroForwardRate_nonneg`,
  `macroBackwardRate_nonneg`, `forwardRate_div_vol_eq`, `backwardRate_div_vol_eq`,
  `forwardRate_div_vol_sub_isBigO`, `tendsto_forwardRate_div_vol`,
  `backwardRate_div_vol_sub_isBigO`, `tendsto_backwardRate_div_vol`,
  `forwardRate_sub_vol_mul_isBigO`, `backwardRate_sub_vol_mul_isBigO`,
  `forwardRate_exact_div_vol_sub_isBigO`, `backwardRate_exact_div_vol_sub_isBigO`,
  `forwardRate_floor_div_vol_sub_isBigO`, `backwardRate_floor_div_vol_sub_isBigO`,
  `forwardRate_div_vol_sub_isBigO_of_isSingleInputOutput_ne_zero`,
  `tendsto_forwardRate_div_vol_of_isSingleInputOutput_ne_zero`,
  `backwardRate_div_vol_sub_isBigO_of_isSingleInputOutput_succ_ne`,
  `tendsto_backwardRate_div_vol_of_isSingleInputOutput_succ_ne`,
  `forwardRate_zero_div_vol_sub_isBigO`, `backwardRate_last_div_vol_sub_isBigO`.
* `ChemicalReactionNetwork.catalyticThreeCycleKinetics`,
  `ChemicalReactionNetwork.macroForwardRate_catalyticThreeCycle`,
  `ChemicalReactionNetwork.macroBackwardRate_catalyticThreeCycle`,
  `ChemicalReactionNetwork.tendsto_forwardRate_div_vol_catalyticThreeCycle`.

## Source correspondence

`main.tex` (`arXiv:2111.07497v1`, Section 3):
* Lemma 3.2 (lines 429–502): large-volume expansion `r_{\pm \ell} = V(a_{\pm \ell} + O(V⁻¹))`
  for internal and boundary reactions.
* Rate notation in the main-theorem remark (lines 649–676): macroscopic rate coefficients
  `a_{+\ell}` and `a_{-\ell}` and the normalized asymptotic statements.

## Formalization Notes

None for the statements of Lemma 3.2 and the `a_{\pm \ell}` definitions (formalized using the
`(V * N_A)` scaling from lines 452 and 483, as captured by `mesoscopicRatePos` and
`mesoscopicRateNeg`; the proof text on line 498 misplaces parentheses around `\prod_i \alpha_i`
before the exponent `\Xi_{+1}^{i, X}`).
-/

public section

open Asymptotics Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2111_07497
namespace ChemicalReactionNetwork

section FallingAsymptotics

/-- Exact real particle numbers `V * N_A * c` realize `c` with zero concentration error. -/
theorem isBigO_inv_linear_of_exact {N_A : ℝ} (hNA : N_A ≠ 0) (c : ℝ) :
    (fun V ↦ (V * N_A * c) / (V * N_A) - c) =O[atTop] (fun V : ℝ ↦ V⁻¹) := by
  refine (isBigO_zero (fun V : ℝ ↦ V⁻¹) atTop).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  rw [mul_div_cancel_left₀ _ (mul_ne_zero hV.ne' hNA), sub_self]

/-- Integer floor particle counts `⌊V * N_A * c⌋₊` approximate nonnegative concentration `c` with
`O(V⁻¹)` error as `V → ∞`. -/
theorem isBigO_inv_floor_nat {N_A c : ℝ} (hNA : 0 < N_A) (hc : 0 ≤ c) :
    (fun V ↦ (Nat.floor (V * N_A * c) : ℝ) / (V * N_A) - c) =O[atTop] (fun V : ℝ ↦ V⁻¹) := by
  refine IsBigO.of_bound N_A⁻¹ ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  have hVNA : 0 < V * N_A := mul_pos hV hNA
  have hsub : (Nat.floor (V * N_A * c) : ℝ) / (V * N_A) - c =
      ((Nat.floor (V * N_A * c) : ℝ) - V * N_A * c) / (V * N_A) := by
    rw [sub_div, mul_div_cancel_left₀ _ hVNA.ne']
  rw [hsub, Real.norm_eq_abs, abs_div, abs_of_pos hVNA, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hV), div_eq_mul_inv, mul_inv, ← mul_assoc]
  have hfl : |(Nat.floor (V * N_A * c) : ℝ) - V * N_A * c| ≤ 1 :=
    Nat.abs_floor_sub_le (mul_nonneg hVNA.le hc)
  calc
    |(Nat.floor (V * N_A * c) : ℝ) - V * N_A * c| * V⁻¹ * N_A⁻¹
        ≤ 1 * V⁻¹ * N_A⁻¹ := by gcongr
    _ = N_A⁻¹ * V⁻¹ := by ring

private lemma fallingProd_div_pow_eq_prod_sub_general {n : ℕ} (y : Fin n → ℝ) (m : Fin n → ℕ)
    (s : ℝ) :
    fallingProd y m / s ^ (∑ j, m j) =
      ∏ j, ∏ a ∈ Finset.range (m j), (y j / s - (a : ℝ) / s) := by
  rw [fallingProd_def, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hpow : s ^ m j = ∏ _a ∈ Finset.range (m j), s := by simp
  rw [hpow, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun a _ ↦ sub_div (y j) (a : ℝ) s

/-- Exact algebraic expansion of a normalized falling-factorial product at linear particle counts
`V * N_A * c j`. -/
theorem fallingProd_div_pow_eq_prod_sub {n : ℕ} (c : Fin n → ℝ) (m : Fin n → ℕ)
    {V N_A : ℝ} (hV : V ≠ 0) (hNA : N_A ≠ 0) :
    fallingProd (fun j ↦ V * N_A * c j) m / (V * N_A) ^ (∑ j, m j) =
      ∏ j, ∏ a ∈ Finset.range (m j), (c j - (a : ℝ) / (V * N_A)) := by
  have hs : V * N_A ≠ 0 := mul_ne_zero hV hNA
  rw [fallingProd_div_pow_eq_prod_sub_general _ m (V * N_A)]
  refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun a _ ↦ ?_
  rw [mul_div_cancel_left₀ _ hs]

private lemma finset_prod_sub_const_isBigO {ι : Type*} (s : Finset ι)
    {u : ι → ℝ → ℝ} {b : ι → ℝ} {g : ℝ → ℝ} {l : Filter ℝ}
    (hu : ∀ i ∈ s, (fun x ↦ u i x - b i) =O[l] g)
    (hbd : ∀ i ∈ s, u i =O[l] (fun _ ↦ (1 : ℝ))) :
    (fun x ↦ (∏ i ∈ s, u i x) - ∏ i ∈ s, b i) =O[l] g := by
  classical
  induction s using Finset.induction with
  | empty => simp [isBigO_zero]
  | insert a t hat ih =>
    have hu_t : ∀ i ∈ t, (fun x ↦ u i x - b i) =O[l] g :=
      fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    have hbd_t : ∀ i ∈ t, u i =O[l] (fun _ ↦ (1 : ℝ)) :=
      fun i hi ↦ hbd i (Finset.mem_insert_of_mem hi)
    have hprod_bd : (fun x ↦ ∏ i ∈ t, u i x) =O[l] (fun _ ↦ (1 : ℝ)) := by
      simpa [Finset.prod_const_one] using IsBigO.finsetProd hbd_t
    have hhead : (fun x ↦ (u a x - b a) * ∏ i ∈ t, u i x) =O[l] g := by
      simpa only [mul_one] using (hu a (Finset.mem_insert_self a t)).mul hprod_bd
    have htail : (fun x ↦ b a * ((∏ i ∈ t, u i x) - ∏ i ∈ t, b i)) =O[l] g :=
      (ih hu_t hbd_t).const_mul_left (b a)
    refine (hhead.add htail).congr_left fun x ↦ ?_
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    ring

private lemma isBigO_one_of_sub_isBigO_inv {u : ℝ → ℝ} {b : ℝ}
    (h : (fun V ↦ u V - b) =O[atTop] (fun V : ℝ ↦ V⁻¹)) :
    u =O[atTop] (fun _ ↦ (1 : ℝ)) :=
  (tendsto_sub_nhds_zero_iff.mp (h.trans_tendsto tendsto_inv_atTop_zero)).isBigO_one ℝ

/-- Volume-normalized falling-factorial products converge at rate `O(V⁻¹)` whenever the
underlying scaled particle counts approximate `c` to order `O(V⁻¹)`. -/
theorem fallingProd_div_pow_sub_isBigO {n : ℕ} {N_A : ℝ} (hNA : 0 < N_A)
    {y : ℝ → Fin n → ℝ} {c : Fin n → ℝ} (m : Fin n → ℕ)
    (hy : ∀ j, (fun V ↦ y V j / (V * N_A) - c j) =O[atTop] (fun V : ℝ ↦ V⁻¹)) :
    (fun V ↦ fallingProd (y V) m / (V * N_A) ^ (∑ j, m j) - ∏ j, c j ^ m j) =O[atTop]
      (fun V : ℝ ↦ V⁻¹) := by
  have hinner : ∀ j : Fin n,
      (fun V ↦ (∏ a ∈ Finset.range (m j), (y V j / (V * N_A) - (a : ℝ) / (V * N_A))) -
        c j ^ m j) =O[atTop] (fun V : ℝ ↦ V⁻¹) := by
    intro j
    have hfac : ∀ a ∈ Finset.range (m j),
        (fun V ↦ (y V j / (V * N_A) - (a : ℝ) / (V * N_A)) - c j) =O[atTop]
          (fun V : ℝ ↦ V⁻¹) := by
      intro a _
      have hshift : (fun V : ℝ ↦ (a : ℝ) / (V * N_A)) =O[atTop] (fun V : ℝ ↦ V⁻¹) := by
        have hconst : (fun V : ℝ ↦ ((a : ℝ) / N_A) * V⁻¹) =O[atTop] (fun V : ℝ ↦ V⁻¹) :=
          isBigO_const_mul_self _ _ _
        have heq : (fun V : ℝ ↦ ((a : ℝ) / N_A) * V⁻¹) =ᶠ[atTop]
            fun V ↦ (a : ℝ) / (V * N_A) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
          rw [eq_div_iff (mul_pos hV hNA).ne', mul_assoc, ← mul_assoc V⁻¹ V N_A,
            inv_mul_cancel₀ hV.ne', one_mul, div_mul_cancel₀ _ hNA.ne']
        exact hconst.congr' heq EventuallyEq.rfl
      exact ((hy j).sub hshift).congr_left fun V ↦ by ring
    have hbd : ∀ a ∈ Finset.range (m j),
        (fun V ↦ y V j / (V * N_A) - (a : ℝ) / (V * N_A)) =O[atTop] (fun _ ↦ (1 : ℝ)) :=
      fun a ha ↦ isBigO_one_of_sub_isBigO_inv (hfac a ha)
    simpa [Finset.prod_const, Finset.card_range] using
      finset_prod_sub_const_isBigO (Finset.range (m j)) hfac hbd
  have houter :
      (fun V ↦ (∏ j, ∏ a ∈ Finset.range (m j), (y V j / (V * N_A) - (a : ℝ) / (V * N_A))) -
        ∏ j, c j ^ m j) =O[atTop] (fun V : ℝ ↦ V⁻¹) :=
    finset_prod_sub_const_isBigO Finset.univ
      (fun j _ ↦ hinner j) (fun j _ ↦ isBigO_one_of_sub_isBigO_inv (hinner j))
  refine houter.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V _
  rw [fallingProd_div_pow_eq_prod_sub_general (y V) m (V * N_A)]

/-- Volume-normalized falling-factorial products converge to the monomial concentration product as
`V → ∞`. -/
theorem tendsto_fallingProd_div_pow {n : ℕ} {N_A : ℝ} (hNA : 0 < N_A)
    {y : ℝ → Fin n → ℝ} {c : Fin n → ℝ} (m : Fin n → ℕ)
    (hy : ∀ j, (fun V ↦ y V j / (V * N_A) - c j) =O[atTop] (fun V : ℝ ↦ V⁻¹)) :
    Tendsto (fun V ↦ fallingProd (y V) m / (V * N_A) ^ (∑ j, m j))
      atTop (𝓝 (∏ j, c j ^ m j)) :=
  tendsto_sub_nhds_zero_iff.mp
    ((fallingProd_div_pow_sub_isBigO hNA m hy).trans_tendsto tendsto_inv_atTop_zero)

end FallingAsymptotics

namespace MassActionKinetics

section
variable {N₁ N₂ M : ℕ} {crn : ChemicalReactionNetwork N₁ N₂ M}

/-- Macroscopic forward rate coefficient `a_{+\ell}` for reaction `ℓ` at external concentrations
`α` and internal concentrations `β`. -/
def macroForwardRate (kin : MassActionKinetics crn) (ℓ : Fin M)
    (α : Fin N₁ → ℝ) (β : Fin N₂ → ℝ) : ℝ :=
  kin.kPos ℓ * kin.avogadro * (∏ i, α i ^ crn.reactantX i ℓ) * ∏ j, β j ^ crn.reactantY j ℓ

theorem macroForwardRate_def (kin : MassActionKinetics crn) (ℓ : Fin M)
    (α : Fin N₁ → ℝ) (β : Fin N₂ → ℝ) :
    kin.macroForwardRate ℓ α β =
      kin.kPos ℓ * kin.avogadro * (∏ i, α i ^ crn.reactantX i ℓ) *
        ∏ j, β j ^ crn.reactantY j ℓ := by rfl

/-- Macroscopic backward rate coefficient `a_{-\ell}` for reaction `ℓ` at external concentrations
`α` and internal concentrations `β`. -/
def macroBackwardRate (kin : MassActionKinetics crn) (ℓ : Fin M)
    (α : Fin N₁ → ℝ) (β : Fin N₂ → ℝ) : ℝ :=
  kin.kNeg ℓ * kin.avogadro * (∏ i, α i ^ crn.productX i ℓ) * ∏ j, β j ^ crn.productY j ℓ

theorem macroBackwardRate_def (kin : MassActionKinetics crn) (ℓ : Fin M)
    (α : Fin N₁ → ℝ) (β : Fin N₂ → ℝ) :
    kin.macroBackwardRate ℓ α β =
      kin.kNeg ℓ * kin.avogadro * (∏ i, α i ^ crn.productX i ℓ) *
        ∏ j, β j ^ crn.productY j ℓ := by rfl

/-- Under `IsSingleInputOutput`, `macroForwardRate` for `ℓ ≠ 0` is independent of `α`. -/
theorem macroForwardRate_of_isSingleInputOutput_ne_zero (kin : MassActionKinetics crn)
    (hio : crn.IsSingleInputOutput) {ℓ : Fin M} (hℓ : ℓ.1 ≠ 0)
    (α : Fin N₁ → ℝ) (β : Fin N₂ → ℝ) :
    kin.macroForwardRate ℓ α β =
      kin.kPos ℓ * kin.avogadro * ∏ j, β j ^ crn.reactantY j ℓ := by
  rw [kin.macroForwardRate_def]
  have hprod : (∏ i, α i ^ crn.reactantX i ℓ) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by rw [hio.reactantX_eq_zero i hℓ, pow_zero]
  rw [hprod, mul_one]

/-- Under `IsSingleInputOutput`, `macroBackwardRate` for `ℓ.1 + 1 ≠ M` is independent of `α`. -/
theorem macroBackwardRate_of_isSingleInputOutput_succ_ne (kin : MassActionKinetics crn)
    (hio : crn.IsSingleInputOutput) {ℓ : Fin M} (hℓ : ℓ.1 + 1 ≠ M)
    (α : Fin N₁ → ℝ) (β : Fin N₂ → ℝ) :
    kin.macroBackwardRate ℓ α β =
      kin.kNeg ℓ * kin.avogadro * ∏ j, β j ^ crn.productY j ℓ := by
  rw [kin.macroBackwardRate_def]
  have hprod : (∏ i, α i ^ crn.productX i ℓ) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by rw [hio.productX_eq_zero i hℓ, pow_zero]
  rw [hprod, mul_one]

/-- Nonnegativity of `macroForwardRate` at nonnegative concentrations `0 ≤ α` and `0 ≤ β`. -/
theorem macroForwardRate_nonneg (kin : MassActionKinetics crn) (ℓ : Fin M)
    {α : Fin N₁ → ℝ} {β : Fin N₂ → ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    0 ≤ kin.macroForwardRate ℓ α β := by
  rw [macroForwardRate_def]
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (kin.hkPos ℓ) kin.havogadro.le)
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hα i) _))
    (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hβ j) _)

/-- Nonnegativity of `macroBackwardRate` at nonnegative concentrations `0 ≤ α` and `0 ≤ β`. -/
theorem macroBackwardRate_nonneg (kin : MassActionKinetics crn) (ℓ : Fin M)
    {α : Fin N₁ → ℝ} {β : Fin N₂ → ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    0 ≤ kin.macroBackwardRate ℓ α β := by
  rw [macroBackwardRate_def]
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (kin.hkNeg ℓ) kin.havogadro.le)
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hα i) _))
    (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hβ j) _)

private lemma rate_div_vol_eq {k N_A V : ℝ} (hNA : N_A ≠ 0) (hV : V ≠ 0)
    (nX nY : ℕ) (fX fY : ℝ) :
    (k / (V * N_A) ^ ((nY + nX : ℕ) - (1 : ℤ)) * fX * fY) / V =
      k * N_A * (fX / (V * N_A) ^ nX) * (fY / (V * N_A) ^ nY) := by
  have hs : V * N_A ≠ 0 := mul_ne_zero hV hNA
  rw [zpow_sub_one₀ hs, zpow_natCast, pow_add]
  field_simp

/-- Normalized mesoscopic forward propensity expressed as `k_{+\ell} N_A` times normalized
external and internal falling-factorial products for `V ≠ 0`. -/
theorem forwardRate_div_vol_eq (kin : MassActionKinetics crn) (ℓ : Fin M)
    (nx : Fin N₁ → ℝ) (ny : Fin N₂ → ℝ) {V : ℝ} (hV : V ≠ 0) :
    kin.forwardRate ℓ nx ny V / V =
      kin.kPos ℓ * kin.avogadro *
        (fallingProd nx (fun i ↦ crn.reactantX i ℓ) / (V * kin.avogadro) ^ ∑ i, crn.reactantX i ℓ) *
        (fallingProd ny (fun j ↦ crn.reactantY j ℓ) /
          (V * kin.avogadro) ^ ∑ j, crn.reactantY j ℓ) := by
  rw [forwardRate_def, mesoscopicRatePos_def, crn.forwardMolecularity_def]
  exact rate_div_vol_eq kin.havogadro.ne' hV _ _ _ _

/-- Normalized mesoscopic backward propensity expressed as `k_{-\ell} N_A` times normalized
external and internal falling-factorial products for `V ≠ 0`. -/
theorem backwardRate_div_vol_eq (kin : MassActionKinetics crn) (ℓ : Fin M)
    (nx : Fin N₁ → ℝ) (ny : Fin N₂ → ℝ) {V : ℝ} (hV : V ≠ 0) :
    kin.backwardRate ℓ nx ny V / V =
      kin.kNeg ℓ * kin.avogadro *
        (fallingProd nx (fun i ↦ crn.productX i ℓ) / (V * kin.avogadro) ^ ∑ i, crn.productX i ℓ) *
        (fallingProd ny (fun j ↦ crn.productY j ℓ) /
          (V * kin.avogadro) ^ ∑ j, crn.productY j ℓ) := by
  rw [backwardRate_def, mesoscopicRateNeg_def, crn.backwardMolecularity_def]
  exact rate_div_vol_eq kin.havogadro.ne' hV _ _ _ _

private lemma scaled_prod_sub_isBigO {k N_A : ℝ} (hNA : 0 < N_A)
    {nx : ℝ → Fin N₁ → ℝ} {ny : ℝ → Fin N₂ → ℝ}
    {α : Fin N₁ → ℝ} {β : Fin N₂ → ℝ}
    (mX : Fin N₁ → ℕ) (mY : Fin N₂ → ℕ)
    (hnx : ∀ i, (fun V ↦ nx V i / (V * N_A) - α i) =O[atTop] (fun V : ℝ ↦ V⁻¹))
    (hny : ∀ j, (fun V ↦ ny V j / (V * N_A) - β j) =O[atTop] (fun V : ℝ ↦ V⁻¹)) :
    (fun V ↦ k * N_A * (fallingProd (nx V) mX / (V * N_A) ^ ∑ i, mX i) *
        (fallingProd (ny V) mY / (V * N_A) ^ ∑ j, mY j) -
      k * N_A * (∏ i, α i ^ mX i) * ∏ j, β j ^ mY j) =O[atTop] (fun V : ℝ ↦ V⁻¹) := by
  have hX := fallingProd_div_pow_sub_isBigO hNA mX hnx
  have hY := fallingProd_div_pow_sub_isBigO hNA mY hny
  have hY_bd : (fun V ↦ fallingProd (ny V) mY / (V * N_A) ^ ∑ j, mY j) =O[atTop]
      (fun _ ↦ (1 : ℝ)) :=
    (tendsto_fallingProd_div_pow hNA mY hny).isBigO_one ℝ
  have hmul : (fun V ↦
      (fallingProd (nx V) mX / (V * N_A) ^ ∑ i, mX i) *
        (fallingProd (ny V) mY / (V * N_A) ^ ∑ j, mY j) -
      (∏ i, α i ^ mX i) * ∏ j, β j ^ mY j) =O[atTop] (fun V : ℝ ↦ V⁻¹) := by
    have h1 : (fun V ↦
        (fallingProd (nx V) mX / (V * N_A) ^ ∑ i, mX i - ∏ i, α i ^ mX i) *
          (fallingProd (ny V) mY / (V * N_A) ^ ∑ j, mY j)) =O[atTop] (fun V : ℝ ↦ V⁻¹) := by
      simpa only [mul_one] using hX.mul hY_bd
    have h2 : (fun V ↦
        (∏ i, α i ^ mX i) *
          (fallingProd (ny V) mY / (V * N_A) ^ ∑ j, mY j - ∏ j, β j ^ mY j)) =O[atTop]
        (fun V : ℝ ↦ V⁻¹) :=
      hY.const_mul_left _
    exact (h1.add h2).congr_left fun V ↦ by ring
  exact (hmul.const_mul_left (k * N_A)).congr_left fun V ↦ by ring

/-- Large-volume `O(V⁻¹)` expansion `r_{+\ell} / V = a_{+\ell} + O(V⁻¹)` for arbitrary
concentration-approximating external and internal particle counts. -/
theorem forwardRate_div_vol_sub_isBigO (kin : MassActionKinetics crn) (ℓ : Fin M)
    {nx : ℝ → Fin N₁ → ℝ} {ny : ℝ → Fin N₂ → ℝ}
    {α : Fin N₁ → ℝ} {β : Fin N₂ → ℝ}
    (hnx : ∀ i, (fun V ↦ nx V i / (V * kin.avogadro) - α i) =O[atTop] (fun V : ℝ ↦ V⁻¹))
    (hny : ∀ j, (fun V ↦ ny V j / (V * kin.avogadro) - β j) =O[atTop] (fun V : ℝ ↦ V⁻¹)) :
    (fun V ↦ kin.forwardRate ℓ (nx V) (ny V) V / V - kin.macroForwardRate ℓ α β) =O[atTop]
      (fun V : ℝ ↦ V⁻¹) := by
  have h := scaled_prod_sub_isBigO (k := kin.kPos ℓ) kin.havogadro
    (fun i ↦ crn.reactantX i ℓ) (fun j ↦ crn.reactantY j ℓ) hnx hny
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  rw [kin.forwardRate_div_vol_eq ℓ (nx V) (ny V) hV.ne', macroForwardRate_def]

/-- Convergence of the volume-normalized forward propensity `r_{+\ell} / V` to `a_{+\ell}` as
`V → ∞`. -/
theorem tendsto_forwardRate_div_vol (kin : MassActionKinetics crn) (ℓ : Fin M)
    {nx : ℝ → Fin N₁ → ℝ} {ny : ℝ → Fin N₂ → ℝ}
    {α : Fin N₁ → ℝ} {β : Fin N₂ → ℝ}
    (hnx : ∀ i, (fun V ↦ nx V i / (V * kin.avogadro) - α i) =O[atTop] (fun V : ℝ ↦ V⁻¹))
    (hny : ∀ j, (fun V ↦ ny V j / (V * kin.avogadro) - β j) =O[atTop] (fun V : ℝ ↦ V⁻¹)) :
    Tendsto (fun V ↦ kin.forwardRate ℓ (nx V) (ny V) V / V)
      atTop (𝓝 (kin.macroForwardRate ℓ α β)) :=
  tendsto_sub_nhds_zero_iff.mp
    ((kin.forwardRate_div_vol_sub_isBigO ℓ hnx hny).trans_tendsto tendsto_inv_atTop_zero)

/-- Large-volume `O(V⁻¹)` expansion `r_{-\ell} / V = a_{-\ell} + O(V⁻¹)` for arbitrary
concentration-approximating external and internal particle counts. -/
theorem backwardRate_div_vol_sub_isBigO (kin : MassActionKinetics crn) (ℓ : Fin M)
    {nx : ℝ → Fin N₁ → ℝ} {ny : ℝ → Fin N₂ → ℝ}
    {α : Fin N₁ → ℝ} {β : Fin N₂ → ℝ}
    (hnx : ∀ i, (fun V ↦ nx V i / (V * kin.avogadro) - α i) =O[atTop] (fun V : ℝ ↦ V⁻¹))
    (hny : ∀ j, (fun V ↦ ny V j / (V * kin.avogadro) - β j) =O[atTop] (fun V : ℝ ↦ V⁻¹)) :
    (fun V ↦ kin.backwardRate ℓ (nx V) (ny V) V / V - kin.macroBackwardRate ℓ α β) =O[atTop]
      (fun V : ℝ ↦ V⁻¹) := by
  have h := scaled_prod_sub_isBigO (k := kin.kNeg ℓ) kin.havogadro
    (fun i ↦ crn.productX i ℓ) (fun j ↦ crn.productY j ℓ) hnx hny
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  rw [kin.backwardRate_div_vol_eq ℓ (nx V) (ny V) hV.ne', macroBackwardRate_def]

/-- Convergence of the volume-normalized backward propensity `r_{-\ell} / V` to `a_{-\ell}` as
`V → ∞`. -/
theorem tendsto_backwardRate_div_vol (kin : MassActionKinetics crn) (ℓ : Fin M)
    {nx : ℝ → Fin N₁ → ℝ} {ny : ℝ → Fin N₂ → ℝ}
    {α : Fin N₁ → ℝ} {β : Fin N₂ → ℝ}
    (hnx : ∀ i, (fun V ↦ nx V i / (V * kin.avogadro) - α i) =O[atTop] (fun V : ℝ ↦ V⁻¹))
    (hny : ∀ j, (fun V ↦ ny V j / (V * kin.avogadro) - β j) =O[atTop] (fun V : ℝ ↦ V⁻¹)) :
    Tendsto (fun V ↦ kin.backwardRate ℓ (nx V) (ny V) V / V)
      atTop (𝓝 (kin.macroBackwardRate ℓ α β)) :=
  tendsto_sub_nhds_zero_iff.mp
    ((kin.backwardRate_div_vol_sub_isBigO ℓ hnx hny).trans_tendsto tendsto_inv_atTop_zero)

private lemma sub_vol_mul_isBigO_of_div_vol_sub {f : ℝ → ℝ} {a : ℝ}
    (h : (fun V ↦ f V / V - a) =O[atTop] (fun V : ℝ ↦ V⁻¹)) :
    (fun V ↦ f V - V * a) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine ((isBigO_refl (fun V : ℝ ↦ V) atTop).mul h).congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
    rw [mul_sub, mul_div_cancel₀ _ hV.ne']
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
    exact mul_inv_cancel₀ hV.ne'

/-- Unnormalized asymptotic error `r_{+\ell} - V * a_{+\ell} = O(1)` as `V → ∞`. -/
theorem forwardRate_sub_vol_mul_isBigO (kin : MassActionKinetics crn) (ℓ : Fin M)
    {nx : ℝ → Fin N₁ → ℝ} {ny : ℝ → Fin N₂ → ℝ}
    {α : Fin N₁ → ℝ} {β : Fin N₂ → ℝ}
    (hnx : ∀ i, (fun V ↦ nx V i / (V * kin.avogadro) - α i) =O[atTop] (fun V : ℝ ↦ V⁻¹))
    (hny : ∀ j, (fun V ↦ ny V j / (V * kin.avogadro) - β j) =O[atTop] (fun V : ℝ ↦ V⁻¹)) :
    (fun V ↦ kin.forwardRate ℓ (nx V) (ny V) V - V * kin.macroForwardRate ℓ α β) =O[atTop]
      (fun _ : ℝ ↦ (1 : ℝ)) :=
  sub_vol_mul_isBigO_of_div_vol_sub (kin.forwardRate_div_vol_sub_isBigO ℓ hnx hny)

/-- Unnormalized asymptotic error `r_{-\ell} - V * a_{-\ell} = O(1)` as `V → ∞`. -/
theorem backwardRate_sub_vol_mul_isBigO (kin : MassActionKinetics crn) (ℓ : Fin M)
    {nx : ℝ → Fin N₁ → ℝ} {ny : ℝ → Fin N₂ → ℝ}
    {α : Fin N₁ → ℝ} {β : Fin N₂ → ℝ}
    (hnx : ∀ i, (fun V ↦ nx V i / (V * kin.avogadro) - α i) =O[atTop] (fun V : ℝ ↦ V⁻¹))
    (hny : ∀ j, (fun V ↦ ny V j / (V * kin.avogadro) - β j) =O[atTop] (fun V : ℝ ↦ V⁻¹)) :
    (fun V ↦ kin.backwardRate ℓ (nx V) (ny V) V - V * kin.macroBackwardRate ℓ α β) =O[atTop]
      (fun _ : ℝ ↦ (1 : ℝ)) :=
  sub_vol_mul_isBigO_of_div_vol_sub (kin.backwardRate_div_vol_sub_isBigO ℓ hnx hny)

/-- Forward propensity `O(V⁻¹)` error at exact real particle counts `V * N_A * c`. -/
theorem forwardRate_exact_div_vol_sub_isBigO (kin : MassActionKinetics crn) (ℓ : Fin M)
    (α : Fin N₁ → ℝ) (β : Fin N₂ → ℝ) :
    (fun V ↦ kin.forwardRate ℓ (fun i ↦ V * kin.avogadro * α i)
        (fun j ↦ V * kin.avogadro * β j) V / V - kin.macroForwardRate ℓ α β) =O[atTop]
      (fun V : ℝ ↦ V⁻¹) :=
  kin.forwardRate_div_vol_sub_isBigO ℓ
    (fun i ↦ isBigO_inv_linear_of_exact kin.havogadro.ne' (α i))
    (fun j ↦ isBigO_inv_linear_of_exact kin.havogadro.ne' (β j))

/-- Backward propensity `O(V⁻¹)` error at exact real particle counts `V * N_A * c`. -/
theorem backwardRate_exact_div_vol_sub_isBigO (kin : MassActionKinetics crn) (ℓ : Fin M)
    (α : Fin N₁ → ℝ) (β : Fin N₂ → ℝ) :
    (fun V ↦ kin.backwardRate ℓ (fun i ↦ V * kin.avogadro * α i)
        (fun j ↦ V * kin.avogadro * β j) V / V - kin.macroBackwardRate ℓ α β) =O[atTop]
      (fun V : ℝ ↦ V⁻¹) :=
  kin.backwardRate_div_vol_sub_isBigO ℓ
    (fun i ↦ isBigO_inv_linear_of_exact kin.havogadro.ne' (α i))
    (fun j ↦ isBigO_inv_linear_of_exact kin.havogadro.ne' (β j))

/-- Forward propensity `O(V⁻¹)` error at integer floor molecule counts `⌊V * N_A * c⌋₊` for
nonnegative concentrations `0 ≤ α` and `0 ≤ β`. -/
theorem forwardRate_floor_div_vol_sub_isBigO (kin : MassActionKinetics crn) (ℓ : Fin M)
    {α : Fin N₁ → ℝ} {β : Fin N₂ → ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (fun V ↦ kin.forwardRate ℓ
        (fun i ↦ (Nat.floor (V * kin.avogadro * α i) : ℝ))
        (fun j ↦ (Nat.floor (V * kin.avogadro * β j) : ℝ)) V / V -
        kin.macroForwardRate ℓ α β) =O[atTop]
      (fun V : ℝ ↦ V⁻¹) :=
  kin.forwardRate_div_vol_sub_isBigO ℓ
    (fun i ↦ isBigO_inv_floor_nat kin.havogadro (hα i))
    (fun j ↦ isBigO_inv_floor_nat kin.havogadro (hβ j))

/-- Backward propensity `O(V⁻¹)` error at integer floor molecule counts `⌊V * N_A * c⌋₊` for
nonnegative concentrations `0 ≤ α` and `0 ≤ β`. -/
theorem backwardRate_floor_div_vol_sub_isBigO (kin : MassActionKinetics crn) (ℓ : Fin M)
    {α : Fin N₁ → ℝ} {β : Fin N₂ → ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (fun V ↦ kin.backwardRate ℓ
        (fun i ↦ (Nat.floor (V * kin.avogadro * α i) : ℝ))
        (fun j ↦ (Nat.floor (V * kin.avogadro * β j) : ℝ)) V / V -
        kin.macroBackwardRate ℓ α β) =O[atTop]
      (fun V : ℝ ↦ V⁻¹) :=
  kin.backwardRate_div_vol_sub_isBigO ℓ
    (fun i ↦ isBigO_inv_floor_nat kin.havogadro (hα i))
    (fun j ↦ isBigO_inv_floor_nat kin.havogadro (hβ j))

/-- Under `IsSingleInputOutput`, for `ℓ ≠ 0`, `r_{+\ell} / V` approximates
`k_{+\ell} N_A ∏ j, β_j^{reactantY j ℓ}` to order `O(V⁻¹)` for any external particle counts
`nx`. -/
theorem forwardRate_div_vol_sub_isBigO_of_isSingleInputOutput_ne_zero
    (kin : MassActionKinetics crn) (hio : crn.IsSingleInputOutput)
    {ℓ : Fin M} (hℓ : ℓ.1 ≠ 0) (nx : ℝ → Fin N₁ → ℝ)
    {ny : ℝ → Fin N₂ → ℝ} {β : Fin N₂ → ℝ}
    (hny : ∀ j, (fun V ↦ ny V j / (V * kin.avogadro) - β j) =O[atTop] (fun V : ℝ ↦ V⁻¹)) :
    (fun V ↦ kin.forwardRate ℓ (nx V) (ny V) V / V -
      kin.kPos ℓ * kin.avogadro * ∏ j, β j ^ crn.reactantY j ℓ) =O[atTop]
      (fun V : ℝ ↦ V⁻¹) := by
  have h := kin.forwardRate_div_vol_sub_isBigO ℓ (nx := fun _ ↦ (0 : Fin N₁ → ℝ)) (α := 0)
    (fun i ↦ by simpa using isBigO_zero (fun V : ℝ ↦ V⁻¹) atTop) hny
  refine h.congr (fun V ↦ ?_) (fun _ ↦ rfl)
  rw [kin.forwardRate_of_isSingleInputOutput_ne_zero hio hℓ (nx V),
    kin.forwardRate_of_isSingleInputOutput_ne_zero hio hℓ _,
    kin.macroForwardRate_of_isSingleInputOutput_ne_zero hio hℓ 0 β]

/-- Under `IsSingleInputOutput`, for `ℓ ≠ 0`, `r_{+\ell} / V` converges to
`k_{+\ell} N_A ∏ j, β_j^{reactantY j ℓ}` as `V → ∞`. -/
theorem tendsto_forwardRate_div_vol_of_isSingleInputOutput_ne_zero
    (kin : MassActionKinetics crn) (hio : crn.IsSingleInputOutput)
    {ℓ : Fin M} (hℓ : ℓ.1 ≠ 0) (nx : ℝ → Fin N₁ → ℝ)
    {ny : ℝ → Fin N₂ → ℝ} {β : Fin N₂ → ℝ}
    (hny : ∀ j, (fun V ↦ ny V j / (V * kin.avogadro) - β j) =O[atTop] (fun V : ℝ ↦ V⁻¹)) :
    Tendsto (fun V ↦ kin.forwardRate ℓ (nx V) (ny V) V / V)
      atTop (𝓝 (kin.kPos ℓ * kin.avogadro * ∏ j, β j ^ crn.reactantY j ℓ)) :=
  tendsto_sub_nhds_zero_iff.mp
    ((kin.forwardRate_div_vol_sub_isBigO_of_isSingleInputOutput_ne_zero hio hℓ nx hny).trans_tendsto
      tendsto_inv_atTop_zero)

/-- Under `IsSingleInputOutput`, for `ℓ.1 + 1 ≠ M`, `r_{-\ell} / V` approximates
`k_{-\ell} N_A ∏ j, β_j^{productY j ℓ}` to order `O(V⁻¹)` for any external particle counts
`nx`. -/
theorem backwardRate_div_vol_sub_isBigO_of_isSingleInputOutput_succ_ne
    (kin : MassActionKinetics crn) (hio : crn.IsSingleInputOutput)
    {ℓ : Fin M} (hℓ : ℓ.1 + 1 ≠ M) (nx : ℝ → Fin N₁ → ℝ)
    {ny : ℝ → Fin N₂ → ℝ} {β : Fin N₂ → ℝ}
    (hny : ∀ j, (fun V ↦ ny V j / (V * kin.avogadro) - β j) =O[atTop] (fun V : ℝ ↦ V⁻¹)) :
    (fun V ↦ kin.backwardRate ℓ (nx V) (ny V) V / V -
      kin.kNeg ℓ * kin.avogadro * ∏ j, β j ^ crn.productY j ℓ) =O[atTop]
      (fun V : ℝ ↦ V⁻¹) := by
  have h := kin.backwardRate_div_vol_sub_isBigO ℓ (nx := fun _ ↦ (0 : Fin N₁ → ℝ)) (α := 0)
    (fun i ↦ by simpa using isBigO_zero (fun V : ℝ ↦ V⁻¹) atTop) hny
  refine h.congr (fun V ↦ ?_) (fun _ ↦ rfl)
  rw [kin.backwardRate_of_isSingleInputOutput_succ_ne hio hℓ (nx V),
    kin.backwardRate_of_isSingleInputOutput_succ_ne hio hℓ _,
    kin.macroBackwardRate_of_isSingleInputOutput_succ_ne hio hℓ 0 β]

/-- Under `IsSingleInputOutput`, for `ℓ.1 + 1 ≠ M`, `r_{-\ell} / V` converges to
`k_{-\ell} N_A ∏ j, β_j^{productY j ℓ}` as `V → ∞`. -/
theorem tendsto_backwardRate_div_vol_of_isSingleInputOutput_succ_ne
    (kin : MassActionKinetics crn) (hio : crn.IsSingleInputOutput)
    {ℓ : Fin M} (hℓ : ℓ.1 + 1 ≠ M) (nx : ℝ → Fin N₁ → ℝ)
    {ny : ℝ → Fin N₂ → ℝ} {β : Fin N₂ → ℝ}
    (hny : ∀ j, (fun V ↦ ny V j / (V * kin.avogadro) - β j) =O[atTop] (fun V : ℝ ↦ V⁻¹)) :
    Tendsto (fun V ↦ kin.backwardRate ℓ (nx V) (ny V) V / V)
      atTop (𝓝 (kin.kNeg ℓ * kin.avogadro * ∏ j, β j ^ crn.productY j ℓ)) := by
  have h := kin.backwardRate_div_vol_sub_isBigO_of_isSingleInputOutput_succ_ne hio hℓ nx hny
  exact tendsto_sub_nhds_zero_iff.mp (h.trans_tendsto tendsto_inv_atTop_zero)

/-- Boundary forward propensity expansion at the input reaction `ℓ = 0`. -/
theorem forwardRate_zero_div_vol_sub_isBigO [NeZero M] (kin : MassActionKinetics crn)
    {nx : ℝ → Fin N₁ → ℝ} {ny : ℝ → Fin N₂ → ℝ}
    {α : Fin N₁ → ℝ} {β : Fin N₂ → ℝ}
    (hnx : ∀ i, (fun V ↦ nx V i / (V * kin.avogadro) - α i) =O[atTop] (fun V : ℝ ↦ V⁻¹))
    (hny : ∀ j, (fun V ↦ ny V j / (V * kin.avogadro) - β j) =O[atTop] (fun V : ℝ ↦ V⁻¹)) :
    (fun V ↦ kin.forwardRate 0 (nx V) (ny V) V / V -
      kin.kPos 0 * kin.avogadro * (∏ i, α i ^ crn.reactantX i 0) *
        ∏ j, β j ^ crn.reactantY j 0) =O[atTop] (fun V : ℝ ↦ V⁻¹) := by
  simpa only [macroForwardRate_def] using kin.forwardRate_div_vol_sub_isBigO 0 hnx hny

/-- Boundary backward propensity expansion at the output reaction `ℓ = M - 1`. -/
theorem backwardRate_last_div_vol_sub_isBigO [NeZero M] (kin : MassActionKinetics crn)
    {nx : ℝ → Fin N₁ → ℝ} {ny : ℝ → Fin N₂ → ℝ}
    {α : Fin N₁ → ℝ} {β : Fin N₂ → ℝ}
    (hnx : ∀ i, (fun V ↦ nx V i / (V * kin.avogadro) - α i) =O[atTop] (fun V : ℝ ↦ V⁻¹))
    (hny : ∀ j, (fun V ↦ ny V j / (V * kin.avogadro) - β j) =O[atTop] (fun V : ℝ ↦ V⁻¹)) :
    let ℓlast : Fin M := ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩
    (fun V ↦ kin.backwardRate ℓlast (nx V) (ny V) V / V -
      kin.kNeg ℓlast * kin.avogadro * (∏ i, α i ^ crn.productX i ℓlast) *
        ∏ j, β j ^ crn.productY j ℓlast) =O[atTop] (fun V : ℝ ↦ V⁻¹) := by
  intro ℓlast
  simpa only [macroBackwardRate_def] using kin.backwardRate_div_vol_sub_isBigO ℓlast hnx hny

end

end MassActionKinetics

section Witnesses

/-- Concrete positive mass-action kinetics witness on `catalyticThreeCycleCRN` with
`kPos ℓ = ℓ + 1`, `kNeg ℓ = ℓ + 4`, and `avogadro = 2`. -/
@[expose] noncomputable def catalyticThreeCycleKinetics :
    MassActionKinetics catalyticThreeCycleCRN where
  kPos := fun ℓ ↦ (ℓ.1 : ℝ) + 1
  kNeg := fun ℓ ↦ (ℓ.1 : ℝ) + 4
  avogadro := 2
  hkPos := fun _ ↦ by positivity
  hkNeg := fun _ ↦ by positivity
  havogadro := two_pos

/-- Explicit values of `macroForwardRate` on `catalyticThreeCycleKinetics` at external
concentrations `α = (2, 3)` and internal concentrations `β = (5, 6, 7)`. -/
theorem macroForwardRate_catalyticThreeCycle (ℓ : Fin 3) :
    catalyticThreeCycleKinetics.macroForwardRate ℓ
        (fun i ↦ (i.1 : ℝ) + 2) (fun j ↦ (j.1 : ℝ) + 5) =
      if ℓ = 0 then 20 else if ℓ = 1 then 24 else 42 := by
  rw [MassActionKinetics.macroForwardRate_def]
  have hrx : ∀ i ℓ, catalyticThreeCycleCRN.reactantX i ℓ =
      if i = 0 ∧ ℓ = 0 then 1 else 0 := fun _ _ ↦ rfl
  have hry : ∀ j ℓ, catalyticThreeCycleCRN.reactantY j ℓ =
      if j.1 = ℓ.1 then 1 else 0 := fun _ _ ↦ rfl
  rcases (by fin_cases ℓ <;> simp : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2) with rfl | rfl | rfl <;>
    · simp only [Fin.prod_univ_two, Fin.prod_univ_three, catalyticThreeCycleKinetics, hrx, hry]
      norm_num

/-- Explicit values of `macroBackwardRate` on `catalyticThreeCycleKinetics` at external
concentrations `α = (2, 3)` and internal concentrations `β = (5, 6, 7)`. -/
theorem macroBackwardRate_catalyticThreeCycle (ℓ : Fin 3) :
    catalyticThreeCycleKinetics.macroBackwardRate ℓ
        (fun i ↦ (i.1 : ℝ) + 2) (fun j ↦ (j.1 : ℝ) + 5) =
      if ℓ = 0 then 48 else if ℓ = 1 then 70 else 180 := by
  rw [MassActionKinetics.macroBackwardRate_def]
  have hpx : ∀ i ℓ, catalyticThreeCycleCRN.productX i ℓ =
      if i = 1 ∧ ℓ = 2 then 1 else 0 := fun _ _ ↦ rfl
  have hpy : ∀ j ℓ, catalyticThreeCycleCRN.productY j ℓ =
      if j.1 = (ℓ.1 + 1) % 3 then 1 else 0 := fun _ _ ↦ rfl
  rcases (by fin_cases ℓ <;> simp : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2) with rfl | rfl | rfl <;>
    · simp only [Fin.prod_univ_two, Fin.prod_univ_three, catalyticThreeCycleKinetics, hpx, hpy]
      norm_num

/-- Concrete large-volume convergence of `forwardRate / V` on `catalyticThreeCycleKinetics` with
integer floor molecule counts. -/
theorem tendsto_forwardRate_div_vol_catalyticThreeCycle (ℓ : Fin 3) :
    Tendsto (fun V ↦ catalyticThreeCycleKinetics.forwardRate ℓ
        (fun i ↦ (Nat.floor (V * 2 * ((i.1 : ℝ) + 2)) : ℝ))
        (fun j ↦ (Nat.floor (V * 2 * ((j.1 : ℝ) + 5)) : ℝ)) V / V)
      atTop (𝓝 (if ℓ = 0 then 20 else if ℓ = 1 then 24 else 42)) := by
  rw [← macroForwardRate_catalyticThreeCycle ℓ]
  have hav : catalyticThreeCycleKinetics.avogadro = 2 := rfl
  refine catalyticThreeCycleKinetics.tendsto_forwardRate_div_vol ℓ
    (fun i ↦ ?_) (fun j ↦ ?_)
  · simpa only [hav] using isBigO_inv_floor_nat (by positivity : (0 : ℝ) < 2) (by positivity)
  · simpa only [hav] using isBigO_inv_floor_nat (by positivity : (0 : ℝ) < 2) (by positivity)

end Witnesses

end ChemicalReactionNetwork
end Papers.arxiv_2111_07497
