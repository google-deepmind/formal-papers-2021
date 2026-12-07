module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Sittinger, Vickie Chen, "The Density
   of Tuples Restricted by Relatively r-Prime Conditions", arXiv:2106.14061,
   https://arxiv.org/abs/2106.14061. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Brian D. Sittinger and Vickie V. Chen,
"The Density of Tuples Restricted by Relatively r-Prime Conditions", arXiv:2106.14061 (v2),
https://arxiv.org/abs/2106.14061. Original paper copyright (c) 2021 Brian D. Sittinger and
Vickie V. Chen, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/
public import PaperLib.FieldTheory.Finite.IrreducibleCount
public import Papers.arxiv_2106_14061.FunctionFieldBox

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic

/-!
# Function Field Density: Theorem 1.6, Positivity Dichotomy, Corollary 3.5, and Errata Witnesses

This module formalizes Theorem 1.6, its Euler-product positivity dichotomy, Corollary 3.5, and
Section 3 errata witnesses of Brian D. Sittinger and Vickie V. Chen, *The Density of Tuples
Restricted by Relatively `r`-Prime Conditions* (`arXiv:2106.14061v2`), over `Fq[X]` for any
finite field `Fq`:

1. **Theorem 1.6**: `hasPolyDensity_polyRelRPrimeSet`, proved for all `1 ≤ r`,
   `1 ≤ j ≤ Fintype.card V`, and `2 ≤ r * Fintype.card V` (handling `2 ≤ j`, `j = 1 ∧ 2 ≤ r`, and
   `j = 1 ∧ r = 1`).
2. **Positivity characterization and Corollary 3.5**: `tprod_localEulerFactor_poly_pos_iff` and
   `hasPolyDensity_isJWiseRelativelyRPrime`.
3. **Section 3 errata and non-vacuity witnesses**: `sec3_residue_count_witness_zmod_two`,
   `sec3_j_eq_one_bernoulli_witness`, and `zmod3_hasPolyDensity_complete_witness`.

## Main declarations

- `Papers.arxiv_2106_14061.monicIrredUpTo`
- `Papers.arxiv_2106_14061.hasPolyDensity_polyRelRPrimeSet`
- `Papers.arxiv_2106_14061.tprod_localEulerFactor_poly_pos_iff`
- `Papers.arxiv_2106_14061.hasPolyDensity_isJWiseRelativelyRPrime`
- `Papers.arxiv_2106_14061.sec3_residue_count_witness_zmod_two`,
  `Papers.arxiv_2106_14061.sec3_j_eq_one_bernoulli_witness`,
  `Papers.arxiv_2106_14061.zmod3_hasPolyDensity_complete_witness`

## Source correspondence

- `main.tex` (`arXiv:2106.14061v2`), Sections 1 and 3:
  - Theorem 1.6 (`main.tex` lines 98–102, 419–485): `monicIrredUpTo`,
    `hasPolyDensity_polyRelRPrimeSet`, `tprod_localEulerFactor_poly_pos_iff`.
  - Corollary 3.5 (`main.tex` lines 491–495): `hasPolyDensity_isJWiseRelativelyRPrime`.

## Formalization Notes

- `sec3_residue_count_witness_zmod_two` exhibits the superfluous `(q^{r deg f})^k` factor in the
  displays of Proposition 3.3 and `|A_k^{(f)}|` (`main.tex` lines 340, 364, 367, 373) over
  `(ZMod 2)[X]`.
- `sec3_j_eq_one_bernoulli_witness` exhibits the failure at `j = 1` of the intermediate claims
  `i_1(H) = m` and `D(K_f) ≤ ((m - 1) / q^{r deg f})^2` (`main.tex` lines 430–437) on
  `complete 1 (Fin 2)` over `(ZMod 2)[X]`, where the density equals `0`.
-/

public section

namespace Papers.arxiv_2106_14061

open Finset Filter Polynomial TauCeti.UniformHypergraph
open scoped Topology

/-! ### Theorem 1.6, Positivity Characterization, and Corollary 3.5 -/

section MainTheorem

/-- The finite set of monic irreducible polynomials in `Fq[X]` of degree `1 ≤ deg f ≤ t`. -/
noncomputable def monicIrredUpTo (Fq : Type*) [Field Fq] [Finite Fq] (t : ℕ) : Finset Fq[X] :=
  @Finset.biUnion ℕ Fq[X] (Classical.decEq Fq[X]) (Finset.Icc 1 t)
    (Polynomial.monicIrreduciblesFinset Fq)

/-- Definitional unfolding of `monicIrredUpTo`. -/
lemma monicIrredUpTo_def (Fq : Type*) [Field Fq] [Finite Fq] (t : ℕ) :
    monicIrredUpTo Fq t =
      @Finset.biUnion ℕ Fq[X] (Classical.decEq Fq[X]) (Finset.Icc 1 t)
        (Polynomial.monicIrreduciblesFinset Fq) := by
  unfold monicIrredUpTo; rfl

/-- Membership characterization of `monicIrredUpTo Fq t`. -/
@[simp, grind =]
lemma mem_monicIrredUpTo_iff {Fq : Type*} [Field Fq] [Finite Fq] {t : ℕ} {f : Fq[X]} :
    f ∈ monicIrredUpTo Fq t ↔ f.Monic ∧ Irreducible f ∧ 1 ≤ f.natDegree ∧ f.natDegree ≤ t := by
  let _ : DecidableEq Fq[X] := Classical.decEq Fq[X]
  rw [monicIrredUpTo_def, Finset.mem_biUnion]
  simp only [Finset.mem_Icc, mem_monicIrreduciblesFinset]
  exact ⟨fun ⟨d, ⟨hd1, hdt⟩, hfm, hfi, hfd⟩ ↦ ⟨hfm, hfi, hfd ▸ hd1, hfd ▸ hdt⟩,
    fun ⟨hfm, hfi, h1, ht⟩ ↦ ⟨f.natDegree, ⟨h1, ht⟩, hfm, hfi, rfl⟩⟩

private lemma monicIrredUpTo_monic_irred {Fq : Type*} [Field Fq] [Finite Fq] (t : ℕ) :
    ∀ f ∈ monicIrredUpTo Fq t, f.Monic ∧ Irreducible f := fun _ hf ↦
  ⟨(mem_monicIrredUpTo_iff.mp hf).1, (mem_monicIrredUpTo_iff.mp hf).2.1⟩

private noncomputable def monicIrredSubtypeUpTo (Fq : Type*) [Field Fq] [Finite Fq] (t : ℕ) :
    Finset {f : Fq[X] // f.Monic ∧ Irreducible f} :=
  @Finset.subtype Fq[X] (fun f ↦ f.Monic ∧ Irreducible f) (Classical.decPred _)
    (monicIrredUpTo Fq t)

@[simp]
private lemma mem_monicIrredSubtypeUpTo_iff {Fq : Type*} [Field Fq] [Finite Fq] {t : ℕ}
    {f : {f : Fq[X] // f.Monic ∧ Irreducible f}} :
    f ∈ monicIrredSubtypeUpTo Fq t ↔ f.1 ∈ monicIrredUpTo Fq t := by
  let _ : DecidablePred (fun g : Fq[X] ↦ g.Monic ∧ Irreducible g) := Classical.decPred _
  unfold monicIrredSubtypeUpTo
  exact Finset.mem_subtype

private lemma monicIrredSubtypeUpTo_mono {Fq : Type*} [Field Fq] [Finite Fq] :
    Monotone (monicIrredSubtypeUpTo Fq) := by
  intro t₁ t₂ ht f hf
  rw [mem_monicIrredSubtypeUpTo_iff, mem_monicIrredUpTo_iff] at hf ⊢
  exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.trans ht⟩

private lemma monicIrredSubtypeUpTo_exhaust {Fq : Type*} [Field Fq] [Finite Fq]
    (f : {f : Fq[X] // f.Monic ∧ Irreducible f}) :
    ∃ t : ℕ, f ∈ monicIrredSubtypeUpTo Fq t :=
  ⟨f.1.natDegree, mem_monicIrredSubtypeUpTo_iff.mpr <| mem_monicIrredUpTo_iff.mpr
    ⟨f.2.1, f.2.2, f.2.2.natDegree_pos, le_rfl⟩⟩

private lemma prod_monicIrredSubtypeUpTo {Fq : Type*} [Field Fq] [Finite Fq]
    {α : Type*} [CommMonoid α] (g : Fq[X] → α) (t : ℕ) :
    ∏ f ∈ monicIrredSubtypeUpTo Fq t, g f.1 = ∏ f ∈ monicIrredUpTo Fq t, g f := by
  refine Finset.prod_bij (fun f _ ↦ f.1) (fun f hf ↦ mem_monicIrredSubtypeUpTo_iff.mp hf)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun f hf ↦ ?_) (fun _ _ ↦ rfl)
  exact ⟨⟨f, monicIrredUpTo_monic_irred t f hf⟩, mem_monicIrredSubtypeUpTo_iff.mpr hf, rfl⟩

private lemma sum_monicIrredSubtypeUpTo {Fq : Type*} [Field Fq] [Finite Fq]
    {α : Type*} [AddCommMonoid α] (g : Fq[X] → α) (t : ℕ) :
    ∑ f ∈ monicIrredSubtypeUpTo Fq t, g f.1 = ∑ f ∈ monicIrredUpTo Fq t, g f := by
  refine Finset.sum_bij (fun f _ ↦ f.1) (fun f hf ↦ mem_monicIrredSubtypeUpTo_iff.mp hf)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun f hf ↦ ?_) (fun _ _ ↦ rfl)
  exact ⟨⟨f, monicIrredUpTo_monic_irred t f hf⟩, mem_monicIrredSubtypeUpTo_iff.mpr hf, rfl⟩

private lemma tendsto_sum_monicIrredSubtypeUpTo {Fq : Type*} [Field Fq] [Finite Fq]
    {g : {f : Fq[X] // f.Monic ∧ Irreducible f} → ℝ} (hg : Summable g) :
    Tendsto (fun t : ℕ ↦ ∑ f ∈ monicIrredSubtypeUpTo Fq t, g f) atTop (nhds (∑' f, g f)) := by
  have htop : Tendsto (monicIrredSubtypeUpTo Fq) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro A
    classical
    induction A using Finset.induction_on with
    | empty => exact ⟨0, fun _ _ ↦ Finset.empty_subset _⟩
    | insert a _ _ ih =>
      rcases ih with ⟨t₁, ht₁⟩
      rcases monicIrredSubtypeUpTo_exhaust a with ⟨t₂, ht₂⟩
      exact ⟨max t₁ t₂, fun t ht ↦ Finset.insert_subset_iff.mpr
        ⟨monicIrredSubtypeUpTo_mono (le_of_max_le_right ht) ht₂,
          ht₁ t (le_of_max_le_left ht)⟩⟩
  exact hg.hasSum.comp htop

private lemma summable_one_sub_localEulerFactor {Fq : Type*} [Field Fq] [Finite Fq]
    {j : ℕ} {V : Type*} [Fintype V] (H : TauCeti.UniformHypergraph j V) {r : ℕ}
    (hcase : (2 ≤ j ∧ 1 ≤ r) ∨ (j = 1 ∧ 2 ≤ r)) :
    Summable fun f : {f : Fq[X] // f.Monic ∧ Irreducible f} ↦
      1 - UniformHypergraph.localEulerFactor H
        (1 / (Nat.card Fq : ℝ) ^ (r * f.1.natDegree)) := by
  let _ : DecidableEq Fq[X] := Classical.decEq Fq[X]
  let q := Nat.card Fq
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Finite.one_lt_card (α := Fq)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  obtain ⟨C, s, hs1, hC0, hbound⟩ :
      ∃ C : ℝ, ∃ s : ℕ, 1 ≤ s ∧ 0 ≤ C ∧
        ∀ f : {f : Fq[X] // f.Monic ∧ Irreducible f},
          1 - UniformHypergraph.localEulerFactor H (1 / (q : ℝ) ^ (r * f.1.natDegree)) ≤
            C / (q : ℝ) ^ ((s + 1) * f.1.natDegree) := by
    rcases hcase with ⟨hj2, hr1⟩ | ⟨rfl, hr2⟩
    · refine ⟨((Fintype.card V - 1 : ℕ) : ℝ) ^ 2, 2 * r - 1, by omega, by positivity, fun f ↦ ?_⟩
      have hx0 : 0 ≤ 1 / (q : ℝ) ^ (r * f.1.natDegree) := by positivity
      have hx1 : 1 / (q : ℝ) ^ (r * f.1.natDegree) ≤ 1 :=
        div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)
      have hbern := UniformHypergraph.bernoulli_le_localEulerFactor H hj2 hx0 hx1
      have hexp : (2 * r - 1 + 1) * f.1.natDegree = 2 * (r * f.1.natDegree) := by
        rw [show 2 * r - 1 + 1 = 2 * r by omega, mul_assoc]
      rw [one_div_pow, ← pow_mul, mul_comm (r * f.1.natDegree) 2, ← hexp, mul_one_div] at hbern
      linarith
    · refine ⟨(#H.edges : ℝ), r - 1, by omega, by positivity, fun f ↦ ?_⟩
      have hx0 : 0 ≤ 1 / (q : ℝ) ^ (r * f.1.natDegree) := by positivity
      have hx1 : 1 / (q : ℝ) ^ (r * f.1.natDegree) ≤ 1 :=
        div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)
      have h1 := UniformHypergraph.one_sub_localEulerFactor_le H hx0 hx1
      have hexp : (r - 1 + 1) * f.1.natDegree = r * f.1.natDegree := by
        rw [show r - 1 + 1 = r by omega]
      rw [pow_one, mul_one_div] at h1
      rw [hexp]; exact h1
  set ρ : ℝ := 1 / (q : ℝ) ^ s
  have hρ_nonneg : 0 ≤ ρ := by positivity
  have hρ_le_half : ρ ≤ 1 / 2 := by
    have hs_pow : (2 : ℝ) ≤ (q : ℝ) ^ s :=
      hq2.trans (le_self_pow₀ (by linarith) (by omega))
    exact one_div_le_one_div_of_le (by norm_num) hs_pow
  have hρ_lt1 : ρ < 1 := by linarith
  refine summable_of_sum_le (c := C / (1 - ρ)) (fun f ↦ sub_nonneg.mpr ?_) fun u ↦ ?_
  · exact UniformHypergraph.localEulerFactor_le_one H (by positivity)
      (div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity))
  · let T : ℕ := u.sup fun f ↦ f.1.natDegree
    have hu_sub : u ⊆ monicIrredSubtypeUpTo Fq T := fun f hf ↦ by
      rw [mem_monicIrredSubtypeUpTo_iff, mem_monicIrredUpTo_iff]
      exact ⟨f.2.1, f.2.2, f.2.2.natDegree_pos,
        Finset.le_sup (f := fun g : {f : Fq[X] // f.Monic ∧ Irreducible f} ↦ g.1.natDegree) hf⟩
    have hnonneg : ∀ f : {f : Fq[X] // f.Monic ∧ Irreducible f},
        0 ≤ 1 - UniformHypergraph.localEulerFactor H (1 / (q : ℝ) ^ (r * f.1.natDegree)) :=
      fun f ↦ sub_nonneg.mpr <| UniformHypergraph.localEulerFactor_le_one H (by positivity)
        (div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity))
    calc ∑ f ∈ u, (1 - UniformHypergraph.localEulerFactor H
          (1 / (q : ℝ) ^ (r * f.1.natDegree)))
      _ ≤ ∑ f ∈ monicIrredSubtypeUpTo Fq T, (1 - UniformHypergraph.localEulerFactor H
            (1 / (q : ℝ) ^ (r * f.1.natDegree))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hu_sub fun f _ _ ↦ hnonneg f
      _ ≤ ∑ f ∈ monicIrredSubtypeUpTo Fq T, C / (q : ℝ) ^ ((s + 1) * f.1.natDegree) :=
          Finset.sum_le_sum fun f _ ↦ hbound f
      _ = ∑ f ∈ monicIrredUpTo Fq T, C / (q : ℝ) ^ ((s + 1) * f.natDegree) :=
          sum_monicIrredSubtypeUpTo
            (fun f : Fq[X] ↦ C / (q : ℝ) ^ ((s + 1) * f.natDegree)) T
      _ = ∑ d ∈ Finset.Icc 1 T, ∑ _f ∈ monicIrreduciblesFinset Fq d,
            C / (q : ℝ) ^ ((s + 1) * d) := by
          rw [monicIrredUpTo_def, Finset.sum_biUnion fun d₁ _ d₂ _ hne ↦
            disjoint_monicIrreduciblesFinset (R := Fq) hne]
          refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun f hf ↦ ?_
          rw [(mem_monicIrreduciblesFinset.mp hf).2.2]
      _ = ∑ d ∈ Finset.Icc 1 T, (monicIrreducibleCount Fq d : ℝ) *
            (C / (q : ℝ) ^ ((s + 1) * d)) := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.sum_const, card_monicIrreduciblesFinset, nsmul_eq_mul]
      _ ≤ ∑ d ∈ Finset.Icc 1 T, (q : ℝ) ^ d * (C / (q : ℝ) ^ ((s + 1) * d)) := by
          refine Finset.sum_le_sum fun d hd ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hcnt : monicIrreducibleCount Fq d ≤ q ^ d :=
            (Nat.le_mul_of_pos_left _ hd1).trans (mul_monicIrreducibleCount_le_natCard_pow Fq hd1)
          exact_mod_cast hcnt
      _ = ∑ d ∈ Finset.Icc 1 T, C * ρ ^ d := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          have hqpow : (q : ℝ) ^ ((s + 1) * d) = (q : ℝ) ^ d * ((q : ℝ) ^ s) ^ d := by
            rw [← pow_mul, ← pow_add, add_mul, one_mul, add_comm]
          rw [hqpow, ← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero d hq_pos.ne')]
          simp [ρ, div_eq_mul_inv]
      _ ≤ ∑ d ∈ Finset.range (T + 1), C * ρ ^ d := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (fun d hd ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2))
            (fun _ _ _ ↦ by positivity)
      _ ≤ C / (1 - ρ) := by
          rw [← Finset.mul_sum]
          have hgeom : (∑ d ∈ Finset.range (T + 1), ρ ^ d) ≤ (1 - ρ)⁻¹ := by
            have hle := (summable_geometric_of_lt_one hρ_nonneg hρ_lt1).sum_le_tsum
              (Finset.range (T + 1)) (fun _ _ ↦ pow_nonneg hρ_nonneg _)
            rwa [tsum_geometric_of_lt_one hρ_nonneg hρ_lt1] at hle
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hgeom hC0

private lemma tendsto_prod_monicIrredUpTo_zero_of_one_uniform {Fq : Type*} [Field Fq] [Finite Fq]
    {V : Type*} [Fintype V] {H : TauCeti.UniformHypergraph 1 V} (hne : H.edges.Nonempty) :
    Tendsto (fun t : ℕ ↦ ∏ f ∈ monicIrredUpTo Fq t,
      UniformHypergraph.localEulerFactor H (1 / (Nat.card Fq : ℝ) ^ f.natDegree))
      atTop (nhds 0) := by
  let _ : DecidableEq Fq[X] := Classical.decEq Fq[X]
  let q := Nat.card Fq
  let S_sum (t : ℕ) : ℝ := ∑ f ∈ monicIrredUpTo Fq t, (1 / (q : ℝ) ^ f.natDegree)
  have hS_harm : ∀ t : ℕ,
      (1 / 2 : ℝ) * (∑ d ∈ Finset.range t, (1 : ℝ) / (d + 1)) ≤ S_sum t := by
    intro t
    have hrange_eq : ∑ d ∈ Finset.range t, (1 : ℝ) / ((d : ℝ) + 1) =
        ∑ d ∈ Finset.Icc 1 t, (1 : ℝ) / (d : ℝ) := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1)]
        simp
    have hsum_eq : S_sum t = ∑ d ∈ Finset.Icc 1 t,
        (monicIrreducibleCount Fq d : ℝ) / (q : ℝ) ^ d := by
      dsimp only [S_sum]
      rw [monicIrredUpTo_def, Finset.sum_biUnion fun d₁ _ d₂ _ hne' ↦
        disjoint_monicIrreduciblesFinset (R := Fq) hne']
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hterm : ∀ f ∈ monicIrreduciblesFinset Fq d,
          (1 / (q : ℝ) ^ f.natDegree) = 1 / (q : ℝ) ^ d := fun f hf ↦ by
        rw [(mem_monicIrreduciblesFinset.mp hf).2.2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_monicIrreduciblesFinset,
        nsmul_eq_mul, mul_one_div]
    rw [hsum_eq, hrange_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hlow : (q : ℝ) ^ d ≤ 2 * (d : ℝ) * (monicIrreducibleCount Fq d : ℝ) := by
      exact_mod_cast Polynomial.natCard_pow_le_two_mul_monicIrreducibleCount Fq hd1
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
    have hq_pos : (0 : ℝ) < (q : ℝ) ^ d := pow_pos (by exact_mod_cast (Nat.card_pos (α := Fq))) d
    calc (1 / 2 : ℝ) * (1 / (d : ℝ))
      _ = 1 / (2 * (d : ℝ)) := by ring
      _ ≤ (monicIrreducibleCount Fq d : ℝ) / (q : ℝ) ^ d := by
          rw [div_le_div_iff₀ (by positivity) hq_pos]; linarith
  have hS_atTop : Tendsto S_sum atTop atTop := by
    have hdiv : Tendsto (fun t : ℕ ↦ (1 / 2 : ℝ) * ∑ d ∈ Finset.range t, (1 : ℝ) / (d + 1))
        atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) Real.tendsto_sum_range_one_div_nat_succ_atTop
    exact tendsto_atTop_mono hS_harm hdiv
  have hexp_zero : Tendsto (fun t : ℕ ↦ Real.exp (-S_sum t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hS_atTop)
  have hle_exp : ∀ t : ℕ, ∏ f ∈ monicIrredUpTo Fq t,
      UniformHypergraph.localEulerFactor H (1 / (q : ℝ) ^ f.natDegree) ≤ Real.exp (-S_sum t) := by
    intro t
    have hprod_exp : Real.exp (-S_sum t) =
        ∏ f ∈ monicIrredUpTo Fq t, Real.exp (-(1 / (q : ℝ) ^ f.natDegree)) := by
      dsimp only [S_sum]; rw [← Finset.sum_neg_distrib, Real.exp_sum]
    rw [hprod_exp]
    refine Finset.prod_le_prod₀ (fun f _ ↦ UniformHypergraph.localEulerFactor_nonneg H
      (by positivity) (div_le_one_of_le₀
        (one_le_pow₀ (by exact_mod_cast (Nat.card_pos (α := Fq)))) (by positivity))) fun f _ ↦ ?_
    rw [UniformHypergraph.localEulerFactor_one_uniform]
    have hx0 : 0 ≤ 1 - 1 / (q : ℝ) ^ f.natDegree := sub_nonneg.mpr <|
      div_le_one_of_le₀ (one_le_pow₀ (by exact_mod_cast (Nat.card_pos (α := Fq)))) (by positivity)
    have hx1 : 1 - 1 / (q : ℝ) ^ f.natDegree ≤ 1 := by
      linarith [show (0 : ℝ) ≤ 1 / (q : ℝ) ^ f.natDegree by positivity]
    have hpow : (1 - 1 / (q : ℝ) ^ f.natDegree) ^ #H.edges ≤ 1 - 1 / (q : ℝ) ^ f.natDegree :=
      pow_le_of_le_one hx0 hx1 (Finset.card_pos.mpr hne).ne'
    exact hpow.trans (Real.one_sub_le_exp_neg _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_zero
    (fun t ↦ Finset.prod_nonneg fun _ _ ↦ UniformHypergraph.localEulerFactor_nonneg H
      (by positivity) (div_le_one_of_le₀
        (one_le_pow₀ (by exact_mod_cast (Nat.card_pos (α := Fq)))) (by positivity)))
    hle_exp

private lemma ncard_zero_edge_inter_polyTupleBox_le {Fq : Type*} [Field Fq] [Finite Fq]
    (e : Fin (Nat.card Fq) ≃ Fq) (he : e 0 = 0) {j : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph j V) (N : ℕ) :
    ({z : V → Fq[X] | ∃ ed ∈ H.edges, ∀ v ∈ ed, z v = 0} ∩
        (polyTupleBox e V N : Set (V → Fq[X]))).ncard ≤
      #H.edges * (N + 1) ^ (Fintype.card V - j) := by
  classical
  have hsub : {z : V → Fq[X] | ∃ ed ∈ H.edges, ∀ v ∈ ed, z v = 0} ∩
      (polyTupleBox e V N : Set (V → Fq[X])) ⊆
      ⋃ ed ∈ H.edges, ({z : V → Fq[X] | ∀ v ∈ ed, z v = 0} ∩
        (polyTupleBox e V N : Set (V → Fq[X]))) := by
    rintro z ⟨⟨ed, hed, hz⟩, hbox⟩
    exact Set.mem_iUnion₂.mpr ⟨ed, hed, hz, hbox⟩
  have hfin : ∀ ed : Finset V,
      ({z : V → Fq[X] | ∀ v ∈ ed, z v = 0} ∩
        (polyTupleBox e V N : Set (V → Fq[X]))).Finite := fun _ ↦
    (Finset.finite_toSet _).inter_of_right _
  have hunion_le : (⋃ ed ∈ H.edges, ({z : V → Fq[X] | ∀ v ∈ ed, z v = 0} ∩
        (polyTupleBox e V N : Set (V → Fq[X])))).ncard ≤
      ∑ ed ∈ H.edges, ({z : V → Fq[X] | ∀ v ∈ ed, z v = 0} ∩
        (polyTupleBox e V N : Set (V → Fq[X]))).ncard := by
    have hcoe : (⋃ ed ∈ H.edges, ({z : V → Fq[X] | ∀ v ∈ ed, z v = 0} ∩
        (polyTupleBox e V N : Set (V → Fq[X])))) =
        ((H.edges.biUnion fun ed ↦ (hfin ed).toFinset : Finset (V → Fq[X])) :
          Set (V → Fq[X])) := by
      ext z; simp [Set.mem_iUnion]
    rw [hcoe, Set.ncard_coe_finset]
    refine (Finset.card_biUnion_le).trans_eq (Finset.sum_congr rfl fun ed _ ↦ ?_)
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hterm : ∀ ed ∈ H.edges,
      ({z : V → Fq[X] | ∀ v ∈ ed, z v = 0} ∩
        (polyTupleBox e V N : Set (V → Fq[X]))).ncard ≤
        (N + 1) ^ (Fintype.card V - j) := by
    intro ed hed
    let φ : ↥({z : V → Fq[X] | ∀ v ∈ ed, z v = 0} ∩
        (polyTupleBox e V N : Set (V → Fq[X]))) ≃
        (↥(Finset.univ \ ed) → Fin (N + 1)) :=
      { toFun := fun z v ↦ ⟨(polyEnumEquiv e he).symm (z.1 v.1), Nat.lt_succ_iff.mpr <| by
          obtain ⟨n, hn, hzn⟩ := mem_polyTupleBox_iff.mp z.2.2 v.1
          rw [← hzn, ← polyEnumEquiv_apply e he, (polyEnumEquiv e he).symm_apply_apply]; exact hn⟩
        invFun := fun g ↦
          ⟨fun v ↦ if hv : v ∈ Finset.univ \ ed then polyEnum e (g ⟨v, hv⟩).1 else 0,
            ⟨fun v hv ↦ by simp [Finset.mem_sdiff, hv], mem_polyTupleBox_iff.mpr fun v ↦ by
              by_cases hv : v ∈ Finset.univ \ ed
              · exact ⟨(g ⟨v, hv⟩).1, Nat.lt_succ_iff.mp (g ⟨v, hv⟩).2, by simp [hv]⟩
              · exact ⟨0, Nat.zero_le _, by simp [hv, polyEnum_zero]⟩⟩⟩
        left_inv := fun z ↦ Subtype.ext <| funext fun v ↦ by
          dsimp only
          split_ifs with hv
          · rw [← polyEnumEquiv_apply e he, (polyEnumEquiv e he).apply_symm_apply]
          · have hved : v ∈ ed := by simpa [Finset.mem_sdiff] using hv
            exact (z.2.1 v hved).symm
        right_inv := fun g ↦ funext fun v ↦ Fin.ext <| by
          dsimp only
          split_ifs with hv
          · rw [← polyEnumEquiv_apply e he, (polyEnumEquiv e he).symm_apply_apply]
          · exact (hv v.2).elim }
    rw [← Nat.card_coe_set_eq, Nat.card_congr φ, Nat.card_fun, Nat.card_fin,
      Nat.card_eq_fintype_card, Fintype.card_coe,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, H.edge_card ed hed]
  exact (Set.ncard_le_ncard hsub ((Finset.finite_toSet _).biUnion fun ed _ ↦ hfin ed)).trans <|
    hunion_le.trans <| (Finset.sum_le_sum hterm).trans (by simp)

private lemma ncard_polyPrimeFailSet_inter_polyTupleBox_le {Fq : Type*} [Field Fq] [Finite Fq]
    (e : Fin (Nat.card Fq) ≃ Fq) (he : e 0 = 0) {j : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph j V) {r : ℕ} {f : Fq[X]} (hfm : f.Monic) (hfi : Irreducible f)
    {N : ℕ} (hf_le : Nat.card Fq ^ (r * f.natDegree) ≤ N + 1) :
    ((polyPrimeFailSet Fq H r f ∩ (polyTupleBox e V N : Set (V → Fq[X]))).ncard : ℝ) /
        ((polyTupleBox e V N).card : ℝ) ≤
      (2 : ℝ) ^ Fintype.card V *
        (1 - UniformHypergraph.localEulerFactor H
          (1 / (Nat.card Fq : ℝ) ^ (r * f.natDegree))) := by
  let Q := Nat.card Fq ^ (r * f.natDegree)
  have hQ_pos : 0 < Q := pow_pos Nat.card_pos _
  let b := (N + 1 + Q - 1) / Q
  have hb1 : 1 ≤ b := Nat.div_pos (by omega) hQ_pos
  have hNbQ : N + 1 ≤ b * Q := by
    have hlt := Nat.lt_div_mul_add (a := N + 1 + Q - 1) hQ_pos
    have : b * Q + Q = ((N + 1 + Q - 1) / Q) * Q + Q := rfl
    omega
  have hbQ_le : b * Q ≤ 2 * (N + 1) :=
    (Nat.div_mul_le_self (N + 1 + Q - 1) Q).trans (by omega)
  have hbox_sub : polyTupleBox e V N ⊆ polyTupleBox e V (b * Q - 1) :=
    polyTupleBox_mono e V (by omega)
  have hncard_le :
      (polyPrimeFailSet Fq H r f ∩ (polyTupleBox e V N : Set (V → Fq[X]))).ncard ≤
        (polyPrimeFailSet Fq H r f ∩ (polyTupleBox e V (b * Q - 1) : Set (V → Fq[X]))).ncard :=
    Set.ncard_le_ncard (Set.inter_subset_inter_right _ (Finset.coe_subset.mpr hbox_sub))
      ((Finset.finite_toSet _).inter_of_right _)
  have hS_deg : (∏ g ∈ ({f} : Finset Fq[X]), g ^ r).natDegree = r * f.natDegree := by
    simp [hfm.natDegree_pow]
  have hcompl_card :
      (polyPrimeFailSet Fq H r f ∩ (polyTupleBox e V (b * Q - 1) : Set (V → Fq[X]))).ncard +
        (polyRelRPrimeOverSet Fq H r {f} ∩
          (polyTupleBox e V (b * Q - 1) : Set (V → Fq[X]))).ncard =
        (polyTupleBox e V (b * Q - 1)).card := by
    have hdisj : Disjoint (polyPrimeFailSet Fq H r f ∩ (polyTupleBox e V (b * Q - 1) : Set _))
        (polyRelRPrimeOverSet Fq H r {f} ∩ (polyTupleBox e V (b * Q - 1) : Set _)) := by
      rw [polyPrimeFailSet_eq_compl]
      exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.1 h₂.1
    have hunion : (polyPrimeFailSet Fq H r f ∩ (polyTupleBox e V (b * Q - 1) : Set _)) ∪
        (polyRelRPrimeOverSet Fq H r {f} ∩ (polyTupleBox e V (b * Q - 1) : Set _)) =
        (polyTupleBox e V (b * Q - 1) : Set _) := by
      rw [polyPrimeFailSet_eq_compl]; ext z
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Finset.mem_coe]
      tauto
    rw [← Set.ncard_union_eq hdisj ((Finset.finite_toSet _).inter_of_right _)
      ((Finset.finite_toSet _).inter_of_right _), hunion, Set.ncard_coe_finset]
  have hper := polyBoxRatio_polyRelRPrimeOverSet_periodic e he H r (S := {f})
    (by simp [hfm, hfi]) hb1
  rw [hS_deg, Finset.prod_singleton, polyBoxRatio_def] at hper
  have hbox_big_card :
      ((polyTupleBox e V (b * Q - 1)).card : ℝ) = ((b * Q : ℕ) : ℝ) ^ Fintype.card V := by
    rw [card_polyTupleBox he, Nat.sub_add_cancel (Nat.mul_pos hb1 hQ_pos)]; push_cast; rfl
  have hbox_big_pos : (0 : ℝ) < ((polyTupleBox e V (b * Q - 1)).card : ℝ) :=
    by exact_mod_cast polyTupleBox_card_pos e V (b * Q - 1)
  have hbox_small_pos : (0 : ℝ) < ((polyTupleBox e V N).card : ℝ) :=
    by exact_mod_cast polyTupleBox_card_pos e V N
  have hfail_big :
      ((polyPrimeFailSet Fq H r f ∩ (polyTupleBox e V (b * Q - 1) : Set _)).ncard : ℝ) =
        ((polyTupleBox e V (b * Q - 1)).card : ℝ) *
          (1 - UniformHypergraph.localEulerFactor H
            (1 / (Nat.card Fq : ℝ) ^ (r * f.natDegree))) := by
    have hrel_eq : ((polyRelRPrimeOverSet Fq H r {f} ∩
        (polyTupleBox e V (b * Q - 1) : Set _)).ncard : ℝ) =
        ((polyTupleBox e V (b * Q - 1)).card : ℝ) *
          UniformHypergraph.localEulerFactor H (1 / (Nat.card Fq : ℝ) ^ (r * f.natDegree)) := by
      have := (div_eq_iff hbox_big_pos.ne').mp hper
      linarith
    have hsumR : ((polyPrimeFailSet Fq H r f ∩
        (polyTupleBox e V (b * Q - 1) : Set _)).ncard : ℝ) +
        ((polyRelRPrimeOverSet Fq H r {f} ∩
          (polyTupleBox e V (b * Q - 1) : Set _)).ncard : ℝ) =
        ((polyTupleBox e V (b * Q - 1)).card : ℝ) := by exact_mod_cast hcompl_card
    linarith
  have hratio_le : ((polyTupleBox e V (b * Q - 1)).card : ℝ) / ((polyTupleBox e V N).card : ℝ) ≤
      (2 : ℝ) ^ Fintype.card V := by
    rw [hbox_big_card, card_polyTupleBox he, Nat.cast_pow, ← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (show b * Q ≤ 2 * (N + 1) from hbQ_le)
  calc ((polyPrimeFailSet Fq H r f ∩ (polyTupleBox e V N : Set (V → Fq[X]))).ncard : ℝ) /
        ((polyTupleBox e V N).card : ℝ)
    _ ≤ ((polyPrimeFailSet Fq H r f ∩ (polyTupleBox e V (b * Q - 1) : Set _)).ncard : ℝ) /
          ((polyTupleBox e V N).card : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hncard_le) hbox_small_pos.le
    _ = (((polyTupleBox e V (b * Q - 1)).card : ℝ) / ((polyTupleBox e V N).card : ℝ)) *
          (1 - UniformHypergraph.localEulerFactor H
            (1 / (Nat.card Fq : ℝ) ^ (r * f.natDegree))) := by
        rw [hfail_big, mul_div_right_comm]
    _ ≤ (2 : ℝ) ^ Fintype.card V *
          (1 - UniformHypergraph.localEulerFactor H
            (1 / (Nat.card Fq : ℝ) ^ (r * f.natDegree))) := by
        refine mul_le_mul_of_nonneg_right hratio_le (sub_nonneg.mpr ?_)
        exact UniformHypergraph.localEulerFactor_le_one H (by positivity)
          (div_le_one_of_le₀ (one_le_pow₀ (by exact_mod_cast (Nat.card_pos (α := Fq))))
            (by positivity))

private noncomputable def polyTailIrreds (Fq : Type*) [Field Fq] [Finite Fq]
    (r t N : ℕ) : Finset Fq[X] :=
  @Finset.filter Fq[X] (fun f ↦ Nat.card Fq ^ (r * f.natDegree) ≤ N + 1) (Classical.decPred _)
    (@Finset.biUnion ℕ Fq[X] (Classical.decEq Fq[X])
      (Finset.Icc (t + 1) (Nat.log (Nat.card Fq) (N + 1)))
      (Polynomial.monicIrreduciblesFinset Fq))

private lemma mem_polyTailIrreds_iff {Fq : Type*} [Field Fq] [Finite Fq]
    {r t N : ℕ} {f : Fq[X]} :
    f ∈ polyTailIrreds Fq r t N ↔
      f.Monic ∧ Irreducible f ∧ t + 1 ≤ f.natDegree ∧
        f.natDegree ≤ Nat.log (Nat.card Fq) (N + 1) ∧
        Nat.card Fq ^ (r * f.natDegree) ≤ N + 1 := by
  let _ : DecidableEq Fq[X] := Classical.decEq Fq[X]
  let _ : DecidablePred (fun g : Fq[X] ↦ Nat.card Fq ^ (r * g.natDegree) ≤ N + 1) :=
    Classical.decPred _
  unfold polyTailIrreds
  rw [Finset.mem_filter, Finset.mem_biUnion]
  simp only [Finset.mem_Icc, mem_monicIrreduciblesFinset]
  exact ⟨fun ⟨⟨d, ⟨hd1, hd2⟩, hfm, hfi, hfd⟩, hpow⟩ ↦
      ⟨hfm, hfi, hfd ▸ hd1, hfd ▸ hd2, hpow⟩,
    fun ⟨hfm, hfi, h1, h2, hpow⟩ ↦ ⟨⟨f.natDegree, ⟨h1, h2⟩, hfm, hfi, rfl⟩, hpow⟩⟩

private noncomputable def polyTailIrredsSubtype (Fq : Type*) [Field Fq] [Finite Fq]
    (r t N : ℕ) : Finset {f : Fq[X] // f.Monic ∧ Irreducible f} :=
  @Finset.subtype Fq[X] (fun f ↦ f.Monic ∧ Irreducible f) (Classical.decPred _)
    (polyTailIrreds Fq r t N)

private lemma mem_polyTailIrredsSubtype_iff {Fq : Type*} [Field Fq] [Finite Fq]
    {r t N : ℕ} {f : {f : Fq[X] // f.Monic ∧ Irreducible f}} :
    f ∈ polyTailIrredsSubtype Fq r t N ↔ f.1 ∈ polyTailIrreds Fq r t N := by
  let _ : DecidablePred (fun g : Fq[X] ↦ g.Monic ∧ Irreducible g) := Classical.decPred _
  unfold polyTailIrredsSubtype
  exact Finset.mem_subtype

private lemma polyBoxRatio_sdiff_le {Fq : Type*} [Field Fq] [Finite Fq]
    (e : Fin (Nat.card Fq) ≃ Fq) (he : e 0 = 0) {j : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph j V) {r : ℕ} (hr : 1 ≤ r) (hjm : j ≤ Fintype.card V)
    (hsum : Summable fun f : {f : Fq[X] // f.Monic ∧ Irreducible f} ↦
      1 - UniformHypergraph.localEulerFactor H (1 / (Nat.card Fq : ℝ) ^ (r * f.1.natDegree)))
    (t N : ℕ) :
    polyBoxRatio e V
        (polyRelRPrimeOverSet Fq H r (monicIrredUpTo Fq t) \ polyRelRPrimeSet (Fq := Fq) H r) N ≤
      (#H.edges : ℝ) / ((N : ℝ) + 1) ^ j + (2 : ℝ) ^ Fintype.card V *
        ((∑' f : {f : Fq[X] // f.Monic ∧ Irreducible f},
            (1 - UniformHypergraph.localEulerFactor H
              (1 / (Nat.card Fq : ℝ) ^ (r * f.1.natDegree)))) -
          ∑ f ∈ monicIrredSubtypeUpTo Fq t,
            (1 - UniformHypergraph.localEulerFactor H
              (1 / (Nat.card Fq : ℝ) ^ (r * f.1.natDegree)))) := by
  let E_t := polyRelRPrimeOverSet Fq H r (monicIrredUpTo Fq t)
  let E := polyRelRPrimeSet (Fq := Fq) H r
  let Z₀ : Set (V → Fq[X]) := {z : V → Fq[X] | ∃ ed ∈ H.edges, ∀ v ∈ ed, z v = 0}
  let F_N := polyTailIrreds Fq r t N
  have hF_sub : ∀ f ∈ F_N, f.Monic ∧ Irreducible f ∧ t < f.natDegree ∧
      Nat.card Fq ^ (r * f.natDegree) ≤ N + 1 := fun f hf ↦ by
    rcases mem_polyTailIrreds_iff.mp hf with ⟨hfm, hfi, hd1, _, hpow⟩
    exact ⟨hfm, hfi, by omega, hpow⟩
  have hcover : (E_t \ E) ∩ (polyTupleBox e V N : Set (V → Fq[X])) ⊆
      (Z₀ ∩ (polyTupleBox e V N : Set (V → Fq[X]))) ∪
        ⋃ f ∈ F_N, (polyPrimeFailSet Fq H r f ∩ (polyTupleBox e V N : Set (V → Fq[X]))) := by
    rintro z ⟨⟨hzEt, hznotE⟩, hzbox⟩
    rw [polyRelRPrimeSet_iff_forall_monic_irreducible] at hznotE
    push Not at hznotE
    rcases hznotE with ⟨f, hfm, hfi, ed, hed, hdvd⟩
    by_cases hz0 : ∀ v ∈ ed, z v = 0
    · exact Or.inl ⟨⟨ed, hed, hz0⟩, hzbox⟩
    · push Not at hz0
      rcases hz0 with ⟨v₀, hv₀, hzv₀⟩
      have hf_not : f ∉ monicIrredUpTo Fq t := fun hmem ↦
        (mem_polyRelRPrimeOverSet_iff.mp hzEt) f hmem ed hed hdvd
      have hf_deg_gt : t + 1 ≤ f.natDegree := by
        have hnot_le : ¬ f.natDegree ≤ t := fun hle ↦
          hf_not (mem_monicIrredUpTo_iff.mpr ⟨hfm, hfi, hfi.natDegree_pos, hle⟩)
        omega
      obtain ⟨n, hnN, hnz⟩ := mem_polyTupleBox_iff.mp hzbox v₀
      have hn0 : n ≠ 0 := by
        intro h0; subst h0; rw [polyEnum_zero] at hnz; exact hzv₀ hnz.symm
      have hpow_z : Nat.card Fq ^ (z v₀).natDegree ≤ N :=
        (hnz ▸ natCard_pow_natDegree_polyEnum_le he hn0).trans hnN
      have hdvd_deg : r * f.natDegree ≤ (z v₀).natDegree := by
        have hle := (hfm.pow r).natDegree_le_of_dvd hzv₀ (hdvd v₀ hv₀)
        rwa [hfm.natDegree_pow] at hle
      have hpow_fr : Nat.card Fq ^ (r * f.natDegree) ≤ N + 1 :=
        ((Nat.pow_le_pow_right Nat.card_pos hdvd_deg).trans hpow_z).trans (Nat.le_succ N)
      have hpow_f : Nat.card Fq ^ f.natDegree ≤ N + 1 :=
        (Nat.pow_le_pow_right Nat.card_pos (Nat.le_mul_of_pos_left f.natDegree hr)).trans hpow_fr
      have hlog : f.natDegree ≤ Nat.log (Nat.card Fq) (N + 1) :=
        Nat.le_log_of_pow_le Finite.one_lt_card hpow_f
      have hfFN : f ∈ F_N :=
        mem_polyTailIrreds_iff.mpr ⟨hfm, hfi, hf_deg_gt, hlog, hpow_fr⟩
      exact Or.inr (Set.mem_iUnion₂.mpr
        ⟨f, hfFN, mem_polyPrimeFailSet_iff.mpr ⟨ed, hed, hdvd⟩, hzbox⟩)
  have hfinZ : (Z₀ ∩ (polyTupleBox e V N : Set (V → Fq[X]))).Finite :=
    (Finset.finite_toSet _).inter_of_right _
  have hfinF : ∀ f : Fq[X],
      (polyPrimeFailSet Fq H r f ∩ (polyTupleBox e V N : Set (V → Fq[X]))).Finite := fun _ ↦
    (Finset.finite_toSet _).inter_of_right _
  have hunionF : (⋃ f ∈ F_N, (polyPrimeFailSet Fq H r f ∩
      (polyTupleBox e V N : Set (V → Fq[X])))).ncard ≤
      ∑ f ∈ F_N, (polyPrimeFailSet Fq H r f ∩ (polyTupleBox e V N : Set (V → Fq[X]))).ncard := by
    let _ : DecidableEq (V → Fq[X]) := Classical.decEq _
    have hcoe : (⋃ f ∈ F_N, (polyPrimeFailSet Fq H r f ∩
        (polyTupleBox e V N : Set (V → Fq[X])))) =
        ((F_N.biUnion fun f ↦ (hfinF f).toFinset : Finset (V → Fq[X])) : Set (V → Fq[X])) := by
      ext z; simp [Set.mem_iUnion]
    rw [hcoe, Set.ncard_coe_finset]
    refine (Finset.card_biUnion_le).trans_eq (Finset.sum_congr rfl fun f _ ↦ ?_)
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hncard_le : ((E_t \ E) ∩ (polyTupleBox e V N : Set (V → Fq[X]))).ncard ≤
      (Z₀ ∩ (polyTupleBox e V N : Set (V → Fq[X]))).ncard +
        ∑ f ∈ F_N,
          (polyPrimeFailSet Fq H r f ∩ (polyTupleBox e V N : Set (V → Fq[X]))).ncard := by
    refine (Set.ncard_le_ncard hcover
      (hfinZ.union (F_N.finite_toSet.biUnion fun f _ ↦ hfinF f))).trans ?_
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left hunionF _)
  have hbox_pos : (0 : ℝ) < ((polyTupleBox e V N).card : ℝ) :=
    by exact_mod_cast polyTupleBox_card_pos e V N
  have hZ_div : ((Z₀ ∩ (polyTupleBox e V N : Set (V → Fq[X]))).ncard : ℝ) /
      ((polyTupleBox e V N).card : ℝ) ≤ (#H.edges : ℝ) / ((N : ℝ) + 1) ^ j := by
    have hZle := ncard_zero_edge_inter_polyTupleBox_le e he H N
    calc ((Z₀ ∩ (polyTupleBox e V N : Set (V → Fq[X]))).ncard : ℝ) /
          ((polyTupleBox e V N).card : ℝ)
      _ ≤ ((#H.edges * (N + 1) ^ (Fintype.card V - j) : ℕ) : ℝ) /
            ((polyTupleBox e V N).card : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hZle) hbox_pos.le
      _ = (#H.edges : ℝ) / ((N : ℝ) + 1) ^ j := by
          rw [card_polyTupleBox he]
          have hpow_split : (N + 1 : ℝ) ^ Fintype.card V =
              (N + 1 : ℝ) ^ (Fintype.card V - j) * (N + 1 : ℝ) ^ j := by
            rw [← pow_add, Nat.sub_add_cancel hjm]
          push_cast
          rw [hpow_split, mul_comm ((N + 1 : ℝ) ^ (Fintype.card V - j)) ((N + 1 : ℝ) ^ j),
            mul_div_mul_right _ _ (pow_ne_zero _ (by positivity))]
  let g : {f : Fq[X] // f.Monic ∧ Irreducible f} → ℝ := fun f ↦
    1 - UniformHypergraph.localEulerFactor H (1 / (Nat.card Fq : ℝ) ^ (r * f.1.natDegree))
  have hg_nonneg : ∀ f, 0 ≤ g f := fun f ↦ sub_nonneg.mpr <|
    UniformHypergraph.localEulerFactor_le_one H (by positivity)
      (div_le_one_of_le₀ (one_le_pow₀ (by exact_mod_cast (Nat.card_pos (α := Fq))))
        (by positivity))
  let F_N_sub := polyTailIrredsSubtype Fq r t N
  have hdisj_sub : Disjoint (monicIrredSubtypeUpTo Fq t) F_N_sub := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    rw [mem_monicIrredSubtypeUpTo_iff, mem_monicIrredUpTo_iff] at hf1
    have hf2' : f.1 ∈ F_N := mem_polyTailIrredsSubtype_iff.mp hf2
    have hdeg := (hF_sub f.1 hf2').2.2.1
    omega
  have hsum_tail : ∑ f ∈ F_N, (1 - UniformHypergraph.localEulerFactor H
        (1 / (Nat.card Fq : ℝ) ^ (r * f.natDegree))) ≤
      (∑' f, g f) - ∑ f ∈ monicIrredSubtypeUpTo Fq t, g f := by
    have hsub_eq : ∑ f ∈ F_N_sub, g f = ∑ f ∈ F_N,
        (1 - UniformHypergraph.localEulerFactor H
          (1 / (Nat.card Fq : ℝ) ^ (r * f.natDegree))) := by
      refine Finset.sum_bij (fun f _ ↦ f.1) (fun f hf ↦ mem_polyTailIrredsSubtype_iff.mp hf)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun f hf ↦ ?_) (fun _ _ ↦ rfl)
      exact ⟨⟨f, (hF_sub f hf).1, (hF_sub f hf).2.1⟩, mem_polyTailIrredsSubtype_iff.mpr hf, rfl⟩
    let _ : DecidableEq {f : Fq[X] // f.Monic ∧ Irreducible f} := Classical.decEq _
    have hle_tsum : ∑ f ∈ monicIrredSubtypeUpTo Fq t ∪ F_N_sub, g f ≤ ∑' f, g f :=
      hsum.sum_le_tsum _ fun f _ ↦ hg_nonneg f
    rw [Finset.sum_union hdisj_sub] at hle_tsum
    linarith
  have hF_div : (∑ f ∈ F_N, ((polyPrimeFailSet Fq H r f ∩
        (polyTupleBox e V N : Set (V → Fq[X]))).ncard : ℝ)) /
        ((polyTupleBox e V N).card : ℝ) ≤
      (2 : ℝ) ^ Fintype.card V * ((∑' f, g f) - ∑ f ∈ monicIrredSubtypeUpTo Fq t, g f) := by
    simp_rw [div_eq_mul_inv, Finset.sum_mul, ← div_eq_mul_inv]
    calc ∑ f ∈ F_N, ((polyPrimeFailSet Fq H r f ∩
            (polyTupleBox e V N : Set (V → Fq[X]))).ncard : ℝ) / ((polyTupleBox e V N).card : ℝ)
      _ ≤ ∑ f ∈ F_N, (2 : ℝ) ^ Fintype.card V *
            (1 - UniformHypergraph.localEulerFactor H
              (1 / (Nat.card Fq : ℝ) ^ (r * f.natDegree))) := by
          refine Finset.sum_le_sum fun f hf ↦ ?_
          rcases hF_sub f hf with ⟨hfm, hfi, -, hpow⟩
          exact ncard_polyPrimeFailSet_inter_polyTupleBox_le e he H hfm hfi hpow
      _ = (2 : ℝ) ^ Fintype.card V * ∑ f ∈ F_N, (1 - UniformHypergraph.localEulerFactor H
            (1 / (Nat.card Fq : ℝ) ^ (r * f.natDegree))) := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 : ℝ) ^ Fintype.card V *
            ((∑' f, g f) - ∑ f ∈ monicIrredSubtypeUpTo Fq t, g f) :=
          mul_le_mul_of_nonneg_left hsum_tail (by positivity)
  rw [polyBoxRatio_def]
  calc (((E_t \ E) ∩ (polyTupleBox e V N : Set (V → Fq[X]))).ncard : ℝ) /
        ((polyTupleBox e V N).card : ℝ)
    _ ≤ (((Z₀ ∩ (polyTupleBox e V N : Set (V → Fq[X]))).ncard +
          ∑ f ∈ F_N, (polyPrimeFailSet Fq H r f ∩
            (polyTupleBox e V N : Set (V → Fq[X]))).ncard : ℕ) : ℝ) /
          ((polyTupleBox e V N).card : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hncard_le) hbox_pos.le
    _ = ((Z₀ ∩ (polyTupleBox e V N : Set (V → Fq[X]))).ncard : ℝ) /
          ((polyTupleBox e V N).card : ℝ) +
        (∑ f ∈ F_N, ((polyPrimeFailSet Fq H r f ∩
          (polyTupleBox e V N : Set (V → Fq[X]))).ncard : ℝ)) /
          ((polyTupleBox e V N).card : ℝ) := by
        push_cast; rw [add_div]
    _ ≤ (#H.edges : ℝ) / ((N : ℝ) + 1) ^ j + (2 : ℝ) ^ Fintype.card V *
          ((∑' f, g f) - ∑ f ∈ monicIrredSubtypeUpTo Fq t, g f) :=
        add_le_add hZ_div hF_div

/-- Over `Fq[X]` for any finite field `Fq`, `polyRelRPrimeSet H r` has natural density equal to
the Euler product `∏' f, localEulerFactor H (1 / q ^ (r * deg f))` over all monic irreducible
polynomials `f ∈ Fq[X]`, for all `1 ≤ r`, `1 ≤ j ≤ Fintype.card V`, and
`2 ≤ r * Fintype.card V`. -/
theorem hasPolyDensity_polyRelRPrimeSet {Fq : Type*} [Field Fq] [Finite Fq]
    (e : Fin (Nat.card Fq) ≃ Fq) (he : e 0 = 0) {j : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph j V) {r : ℕ} (hr : 1 ≤ r) (hj : 1 ≤ j)
    (hjm : j ≤ Fintype.card V) (hrm : 2 ≤ r * Fintype.card V) :
    HasPolyDensity e V (polyRelRPrimeSet (Fq := Fq) H r)
      (∏' f : {f : Fq[X] // f.Monic ∧ Irreducible f},
        UniformHypergraph.localEulerFactor H
          (1 / (Nat.card Fq : ℝ) ^ (r * f.1.natDegree))) := by
  let q := Nat.card Fq
  let E := polyRelRPrimeSet (Fq := Fq) H r
  let D := ∏' f : {f : Fq[X] // f.Monic ∧ Irreducible f},
    UniformHypergraph.localEulerFactor H (1 / (q : ℝ) ^ (r * f.1.natDegree))
  change HasPolyDensity e V E D
  have hunit0 : ∀ f : {f : Fq[X] // f.Monic ∧ Irreducible f},
      0 ≤ UniformHypergraph.localEulerFactor H (1 / (q : ℝ) ^ (r * f.1.natDegree)) :=
    fun f ↦ UniformHypergraph.localEulerFactor_nonneg H (by positivity)
      (div_le_one_of_le₀ (one_le_pow₀ (by exact_mod_cast (Nat.card_pos (α := Fq))))
        (by positivity))
  have hunit1 : ∀ f : {f : Fq[X] // f.Monic ∧ Irreducible f},
      UniformHypergraph.localEulerFactor H (1 / (q : ℝ) ^ (r * f.1.natDegree)) ≤ 1 :=
    fun f ↦ UniformHypergraph.localEulerFactor_le_one H (by positivity)
      (div_le_one_of_le₀ (one_le_pow₀ (by exact_mod_cast (Nat.card_pos (α := Fq))))
        (by positivity))
  have hprod_tend : Tendsto (fun t : ℕ ↦ ∏ f ∈ monicIrredUpTo Fq t,
      UniformHypergraph.localEulerFactor H (1 / (q : ℝ) ^ (r * f.natDegree)))
      atTop (nhds D) := by
    have ht := tendsto_prod_atTop_tprod_of_exhaustion hunit0 hunit1
      (monicIrredSubtypeUpTo_mono (Fq := Fq)) (monicIrredSubtypeUpTo_exhaust (Fq := Fq))
    refine ht.congr fun t ↦ ?_
    exact prod_monicIrredSubtypeUpTo
      (fun f ↦ UniformHypergraph.localEulerFactor H (1 / (q : ℝ) ^ (r * f.natDegree))) t
  by_cases hcase : (2 ≤ j ∧ 1 ≤ r) ∨ (j = 1 ∧ 2 ≤ r)
  · have hsum := summable_one_sub_localEulerFactor (Fq := Fq) H hcase
    let tail (t : ℕ) : ℝ := (2 : ℝ) ^ Fintype.card V *
      ((∑' f : {f : Fq[X] // f.Monic ∧ Irreducible f},
          (1 - UniformHypergraph.localEulerFactor H
            (1 / (Nat.card Fq : ℝ) ^ (r * f.1.natDegree)))) -
        ∑ f ∈ monicIrredSubtypeUpTo Fq t,
          (1 - UniformHypergraph.localEulerFactor H
            (1 / (Nat.card Fq : ℝ) ^ (r * f.1.natDegree))))
    have htail_zero : Tendsto tail atTop (nhds 0) := by
      have ht := tendsto_sum_monicIrredSubtypeUpTo hsum
      have hsub : Tendsto (fun t : ℕ ↦
          (∑' f : {f : Fq[X] // f.Monic ∧ Irreducible f},
              (1 - UniformHypergraph.localEulerFactor H
                (1 / (Nat.card Fq : ℝ) ^ (r * f.1.natDegree)))) -
            ∑ f ∈ monicIrredSubtypeUpTo Fq t,
              (1 - UniformHypergraph.localEulerFactor H
                (1 / (Nat.card Fq : ℝ) ^ (r * f.1.natDegree))))
          atTop (nhds 0) := by
        simpa only [sub_self] using
          (tendsto_const_nhds (x := ∑' f : {f : Fq[X] // f.Monic ∧ Irreducible f},
            (1 - UniformHypergraph.localEulerFactor H
              (1 / (Nat.card Fq : ℝ) ^ (r * f.1.natDegree))))).sub ht
      simpa only [tail, mul_zero] using hsub.const_mul ((2 : ℝ) ^ Fintype.card V)
    have hzero_edge : Tendsto (fun N : ℕ ↦ (#H.edges : ℝ) / ((N : ℝ) + 1) ^ j)
        atTop (nhds 0) := by
      have hbase : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) ^ j) atTop atTop :=
        (tendsto_pow_atTop (by omega : j ≠ 0)).comp
          ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).congr
            fun N ↦ by simp)
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hbase).const_mul (#H.edges : ℝ)
    rw [hasPolyDensity_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨t₁, ht₁⟩ := Metric.tendsto_atTop.mp hprod_tend (ε / 4) (by linarith)
    obtain ⟨t₂, ht₂⟩ := Metric.tendsto_atTop.mp htail_zero (ε / 4) (by linarith)
    let t := max t₁ t₂
    have hPt_close : |∏ f ∈ monicIrredUpTo Fq t,
        UniformHypergraph.localEulerFactor H
          (1 / (q : ℝ) ^ (r * f.natDegree)) - D| < ε / 4 :=
      ht₁ t (le_max_left _ _)
    have htail_lt : tail t < ε / 4 := by
      have := ht₂ t (le_max_right _ _); rw [Real.dist_eq, sub_zero] at this
      exact (le_abs_self _).trans_lt this
    have hEt_dens :=
      hasPolyDensity_polyRelRPrimeOverSet e he H r (monicIrredUpTo_monic_irred t)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hasPolyDensity_iff.mp hEt_dens)
      (ε / 4) (by linarith)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hzero_edge (ε / 4) (by linarith)
    refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
    have hEt_close := hN₁ N (le_of_max_le_left hN)
    have hzero_lt : (#H.edges : ℝ) / ((N : ℝ) + 1) ^ j < ε / 4 := by
      have := hN₂ N (le_of_max_le_right hN); rw [Real.dist_eq, sub_zero] at this
      exact (le_abs_self _).trans_lt this
    have hbox_pos : (0 : ℝ) < ((polyTupleBox e V N).card : ℝ) :=
      by exact_mod_cast polyTupleBox_card_pos e V N
    have hE_le_Et : polyBoxRatio e V E N ≤
        polyBoxRatio e V (polyRelRPrimeOverSet Fq H r (monicIrredUpTo Fq t)) N := by
      rw [polyBoxRatio_def, polyBoxRatio_def]
      have hnc : (E ∩ (polyTupleBox e V N : Set _)).ncard ≤
          (polyRelRPrimeOverSet Fq H r (monicIrredUpTo Fq t) ∩
            (polyTupleBox e V N : Set _)).ncard :=
        Set.ncard_le_ncard (Set.inter_subset_inter_left _
          (polyRelRPrimeSet_subset_polyRelRPrimeOverSet (monicIrredUpTo_monic_irred t)))
          ((Finset.finite_toSet _).inter_of_right _)
      exact div_le_div_of_nonneg_right (by exact_mod_cast hnc) hbox_pos.le
    have hEt_le_add : polyBoxRatio e V (polyRelRPrimeOverSet Fq H r (monicIrredUpTo Fq t)) N ≤
        polyBoxRatio e V E N + polyBoxRatio e V
          (polyRelRPrimeOverSet Fq H r (monicIrredUpTo Fq t) \ E) N := by
      have hsub : polyRelRPrimeOverSet Fq H r (monicIrredUpTo Fq t) ∩
          (polyTupleBox e V N : Set _) ⊆
          (E ∩ (polyTupleBox e V N : Set _)) ∪
            ((polyRelRPrimeOverSet Fq H r (monicIrredUpTo Fq t) \ E) ∩
              (polyTupleBox e V N : Set _)) := by
        rintro z ⟨hzEt, hzb⟩
        by_cases hzE : z ∈ E
        · exact Or.inl ⟨hzE, hzb⟩
        · exact Or.inr ⟨⟨hzEt, hzE⟩, hzb⟩
      have hcard_add : (polyRelRPrimeOverSet Fq H r (monicIrredUpTo Fq t) ∩
          (polyTupleBox e V N : Set _)).ncard ≤
          (E ∩ (polyTupleBox e V N : Set _)).ncard +
            ((polyRelRPrimeOverSet Fq H r (monicIrredUpTo Fq t) \ E) ∩
              (polyTupleBox e V N : Set _)).ncard :=
        (Set.ncard_le_ncard hsub (((Finset.finite_toSet _).inter_of_right _).union
          ((Finset.finite_toSet _).inter_of_right _))).trans (Set.ncard_union_le _ _)
      rw [polyBoxRatio_def, polyBoxRatio_def, polyBoxRatio_def, ← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_add) hbox_pos.le
    have hsdiff_le := polyBoxRatio_sdiff_le e he H hr hjm hsum t N
    dsimp only [q] at hPt_close
    rw [Real.dist_eq] at hEt_close ⊢
    rw [abs_lt] at hPt_close hEt_close ⊢
    constructor <;> linarith
  · have hjr : j = 1 ∧ r = 1 := by omega
    rcases hjr with ⟨rfl, rfl⟩
    by_cases hempty : H.edges = ∅
    · have hE_univ : E = Set.univ := by
        ext z; simp [E, UniformHypergraph.isRelativelyRPrime_iff, hempty]
      have hD_one : D = 1 := by
        have hfac : ∀ f : {f : Fq[X] // f.Monic ∧ Irreducible f},
            UniformHypergraph.localEulerFactor H
              (1 / (q : ℝ) ^ (1 * f.1.natDegree)) = 1 := by
          intro f
          classical
          rw [UniformHypergraph.localEulerFactor_eq_sum_bernoulliWeight H _]
          rw [Finset.filter_true_of_mem fun Q _ ↦
            TauCeti.UniformHypergraph.isStrongIndep_iff.mpr fun e he ↦ by simp [hempty] at he]
          exact TauCeti.UniformHypergraph.sum_bernoulliWeight_eq_one _
        dsimp only [D]
        simp_rw [hfac, tprod_one]
      rw [hD_one, hasPolyDensity_iff]
      refine tendsto_const_nhds.congr fun N ↦ ?_
      have hbox_pos : ((polyTupleBox e V N).card : ℝ) ≠ 0 :=
        by exact_mod_cast (polyTupleBox_card_pos e V N).ne'
      rw [polyBoxRatio_def, hE_univ, Set.univ_inter, Set.ncard_coe_finset, div_self hbox_pos]
    · have hne : H.edges.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      have hprod0 := tendsto_prod_monicIrredUpTo_zero_of_one_uniform (Fq := Fq) hne
      have hD0 : D = 0 := by
        have hprod_eq : (fun t : ℕ ↦ ∏ f ∈ monicIrredUpTo Fq t,
            UniformHypergraph.localEulerFactor H (1 / (q : ℝ) ^ (1 * f.natDegree))) =
            (fun t : ℕ ↦ ∏ f ∈ monicIrredUpTo Fq t,
              UniformHypergraph.localEulerFactor H (1 / (q : ℝ) ^ f.natDegree)) := by
          ext t; simp [one_mul]
        rw [hprod_eq] at hprod_tend
        exact tendsto_nhds_unique hprod_tend hprod0
      rw [hD0, hasPolyDensity_iff, Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨t, ht⟩ := Metric.tendsto_atTop.mp hprod0 (ε / 2) (by linarith)
      have hPt_lt : ∏ f ∈ monicIrredUpTo Fq t,
          UniformHypergraph.localEulerFactor H (1 / (q : ℝ) ^ f.natDegree) < ε / 2 := by
        have := ht t le_rfl; rw [Real.dist_eq, sub_zero] at this
        exact (le_abs_self _).trans_lt this
      have hEt_dens :=
        hasPolyDensity_polyRelRPrimeOverSet e he H 1 (monicIrredUpTo_monic_irred t)
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hasPolyDensity_iff.mp hEt_dens)
        (ε / 2) (by linarith)
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have hEt_close := hN₀ N hN
      have hbox_pos : (0 : ℝ) < ((polyTupleBox e V N).card : ℝ) :=
        by exact_mod_cast polyTupleBox_card_pos e V N
      have hE_le_Et : polyBoxRatio e V E N ≤
          polyBoxRatio e V (polyRelRPrimeOverSet Fq H 1 (monicIrredUpTo Fq t)) N := by
        rw [polyBoxRatio_def, polyBoxRatio_def]
        have hnc : (E ∩ (polyTupleBox e V N : Set _)).ncard ≤
            (polyRelRPrimeOverSet Fq H 1 (monicIrredUpTo Fq t) ∩
              (polyTupleBox e V N : Set _)).ncard :=
          Set.ncard_le_ncard (Set.inter_subset_inter_left _
            (polyRelRPrimeSet_subset_polyRelRPrimeOverSet (monicIrredUpTo_monic_irred t)))
            ((Finset.finite_toSet _).inter_of_right _)
        exact div_le_div_of_nonneg_right (by exact_mod_cast hnc) hbox_pos.le
      have hE_nonneg : 0 ≤ polyBoxRatio e V E N := polyBoxRatio_nonneg e V E N
      simp only [one_mul] at hEt_close
      dsimp only [q] at hPt_lt
      rw [Real.dist_eq] at hEt_close ⊢
      rw [sub_zero]
      rw [abs_lt] at hEt_close ⊢
      constructor <;> linarith

/-- Positivity/vanishing dichotomy for the Euler product of local hypergraph factors over
`Fq[X]`: the infinite product over monic irreducible polynomials is strictly positive if and only
if `2 ≤ j ∨ 2 ≤ r ∨ H.edges = ∅` (and equals `0` precisely when
`j = 1 ∧ r = 1 ∧ H.edges.Nonempty`). -/
theorem tprod_localEulerFactor_poly_pos_iff {Fq : Type*} [Field Fq] [Finite Fq]
    {j : ℕ} {V : Type*} [Fintype V] (H : TauCeti.UniformHypergraph j V) {r : ℕ}
    (hr : 1 ≤ r) (hj : 1 ≤ j) :
    0 < ∏' f : {f : Fq[X] // f.Monic ∧ Irreducible f},
        UniformHypergraph.localEulerFactor H
          (1 / (Nat.card Fq : ℝ) ^ (r * f.1.natDegree)) ↔
      (2 ≤ j ∨ 2 ≤ r ∨ H.edges = ∅) := by
  let q := Nat.card Fq
  have hfac_pos : ∀ f : {f : Fq[X] // f.Monic ∧ Irreducible f},
      0 < UniformHypergraph.localEulerFactor H (1 / (q : ℝ) ^ (r * f.1.natDegree)) := by
    intro f
    let x := 1 / (q : ℝ) ^ (r * f.1.natDegree)
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Finite.one_lt_card (α := Fq)
    have hexp_ne : r * f.1.natDegree ≠ 0 := (Nat.mul_pos hr f.2.2.natDegree_pos).ne'
    have hpow2 : (2 : ℝ) ≤ (q : ℝ) ^ (r * f.1.natDegree) :=
      hq2.trans (le_self_pow₀ (by linarith) hexp_ne)
    have hx0 : 0 < x := by positivity
    have hx_lt1 : x < 1 := by
      have : x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpow2
      linarith
    have hterm0_pos : 0 < (UniformHypergraph.indepSetCount H 0 : ℝ) *
        (1 - x) ^ (Fintype.card V - 0) * x ^ 0 := by
      rw [UniformHypergraph.indepSetCount_zero H hj]
      have h1x : 0 < 1 - x := sub_pos.mpr hx_lt1
      positivity
    have hterm_nonneg : ∀ k ∈ Finset.Iic (Fintype.card V),
        0 ≤ (UniformHypergraph.indepSetCount H k : ℝ) *
          (1 - x) ^ (Fintype.card V - k) * x ^ k := fun k _ ↦ by
      have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx_lt1.le
      positivity
    rw [UniformHypergraph.localEulerFactor_def]
    exact hterm0_pos.trans_le
      (Finset.single_le_sum hterm_nonneg (Finset.mem_Iic.mpr (Nat.zero_le _)))
  have hfac_le1 : ∀ f : {f : Fq[X] // f.Monic ∧ Irreducible f},
      UniformHypergraph.localEulerFactor H (1 / (q : ℝ) ^ (r * f.1.natDegree)) ≤ 1 :=
    fun f ↦ UniformHypergraph.localEulerFactor_le_one H (by positivity)
      (div_le_one_of_le₀ (one_le_pow₀ (by exact_mod_cast (Nat.card_pos (α := Fq))))
        (by positivity))
  constructor
  · intro hpos
    by_contra hnot
    push Not at hnot
    have hjr : j = 1 ∧ r = 1 := by omega
    rcases hjr with ⟨rfl, rfl⟩
    have hne : H.edges.Nonempty := hnot.2.2
    have hunit0 : ∀ f : {f : Fq[X] // f.Monic ∧ Irreducible f},
        0 ≤ UniformHypergraph.localEulerFactor H (1 / (q : ℝ) ^ (1 * f.1.natDegree)) :=
      fun f ↦ (hfac_pos f).le
    have hprod_tend := tendsto_prod_atTop_tprod_of_exhaustion hunit0 hfac_le1
      (monicIrredSubtypeUpTo_mono (Fq := Fq)) (monicIrredSubtypeUpTo_exhaust (Fq := Fq))
    have hprod_eq : (fun t : ℕ ↦ ∏ f ∈ monicIrredSubtypeUpTo Fq t,
        UniformHypergraph.localEulerFactor H (1 / (q : ℝ) ^ (1 * f.1.natDegree))) =
        (fun t : ℕ ↦ ∏ f ∈ monicIrredUpTo Fq t,
          UniformHypergraph.localEulerFactor H (1 / (q : ℝ) ^ f.natDegree)) := by
      ext t
      rw [prod_monicIrredSubtypeUpTo
        (fun f ↦ UniformHypergraph.localEulerFactor H (1 / (q : ℝ) ^ (1 * f.natDegree))) t]
      simp [one_mul]
    rw [hprod_eq] at hprod_tend
    have hzero := tendsto_nhds_unique hprod_tend
      (tendsto_prod_monicIrredUpTo_zero_of_one_uniform (Fq := Fq) hne)
    linarith
  · intro hcond
    rcases hcond with hj2 | hr2 | hempty
    · exact tprod_pos_of_summable_one_sub hfac_pos hfac_le1
        (summable_one_sub_localEulerFactor (Fq := Fq) H (Or.inl ⟨hj2, hr⟩))
    · by_cases hj2 : 2 ≤ j
      · exact tprod_pos_of_summable_one_sub hfac_pos hfac_le1
          (summable_one_sub_localEulerFactor (Fq := Fq) H (Or.inl ⟨hj2, hr⟩))
      · have hj1 : j = 1 := by omega
        exact tprod_pos_of_summable_one_sub hfac_pos hfac_le1
          (summable_one_sub_localEulerFactor (Fq := Fq) H (Or.inr ⟨hj1, hr2⟩))
    · have hfac : ∀ f : {f : Fq[X] // f.Monic ∧ Irreducible f},
          UniformHypergraph.localEulerFactor H
            (1 / (Nat.card Fq : ℝ) ^ (r * f.1.natDegree)) = 1 := by
        intro f
        classical
        rw [UniformHypergraph.localEulerFactor_eq_sum_bernoulliWeight H _]
        rw [Finset.filter_true_of_mem fun Q _ ↦
          TauCeti.UniformHypergraph.isStrongIndep_iff.mpr fun e he ↦ by simp [hempty] at he]
        exact TauCeti.UniformHypergraph.sum_bernoulliWeight_eq_one _
      simp_rw [hfac, tprod_one]
      norm_num

/-- Natural density of `j`-wise relatively `r`-prime tuples over `Fq[X]` for all `1 ≤ r`,
`1 ≤ j ≤ Fintype.card V`, and `2 ≤ r * Fintype.card V`. -/
theorem hasPolyDensity_isJWiseRelativelyRPrime {Fq : Type*} [Field Fq] [Finite Fq]
    (e : Fin (Nat.card Fq) ≃ Fq) (he : e 0 = 0) {j : ℕ} (V : Type*) [Fintype V]
    {r : ℕ} (hr : 1 ≤ r) (hj : 1 ≤ j) (hjm : j ≤ Fintype.card V)
    (hrm : 2 ≤ r * Fintype.card V) :
    HasPolyDensity e V {z : V → Fq[X] | Ideal.IsJWiseRelativelyRPrime j r z}
      (∏' f : {f : Fq[X] // f.Monic ∧ Irreducible f},
        ∑ k ∈ Finset.range j, ((Fintype.card V).choose k : ℝ) *
          (1 - 1 / (Nat.card Fq : ℝ) ^ (r * f.1.natDegree)) ^ (Fintype.card V - k) *
          (1 / (Nat.card Fq : ℝ) ^ (r * f.1.natDegree)) ^ k) := by
  have hset : {z : V → Fq[X] | Ideal.IsJWiseRelativelyRPrime j r z} =
      polyRelRPrimeSet (Fq := Fq) (TauCeti.UniformHypergraph.complete j V) r := by
    ext z
    rw [Set.mem_ofPred_eq, mem_polyRelRPrimeSet_iff]
    exact UniformHypergraph.isRelativelyRPrime_complete_iff.symm
  have hprod :
      (∏' f : {f : Fq[X] // f.Monic ∧ Irreducible f},
          UniformHypergraph.localEulerFactor (TauCeti.UniformHypergraph.complete j V)
            (1 / (Nat.card Fq : ℝ) ^ (r * f.1.natDegree))) =
        ∏' f : {f : Fq[X] // f.Monic ∧ Irreducible f},
          ∑ k ∈ Finset.range j, ((Fintype.card V).choose k : ℝ) *
            (1 - 1 / (Nat.card Fq : ℝ) ^ (r * f.1.natDegree)) ^ (Fintype.card V - k) *
            (1 / (Nat.card Fq : ℝ) ^ (r * f.1.natDegree)) ^ k := by
    refine tprod_congr fun f ↦ ?_
    exact UniformHypergraph.localEulerFactor_complete hjm _
  rw [hset, ← hprod]
  exact hasPolyDensity_polyRelRPrimeSet e he (TauCeti.UniformHypergraph.complete j V)
    hr hj hjm hrm

end MainTheorem

/-! ### 3. Section 3 Errata Witnesses -/

section Sec3ErrataWitnesses

/-- Witness over `(ZMod 2)[X]` with `V = Fin 2`, `H = complete 2 (Fin 2)`, `r = 1`, and `S = {X}`:
`Nat.card ↥(zeroIndepTupleSet H ((ZMod 2)[X] ⧸ Ideal.span {X ^ 1}) 1) = 2 ≠ 4`, and
`(polyRelRPrimeOverSet (ZMod 2) H 1 {X} ∩ polyTupleBox e (Fin 2) 1).ncard = 3`. -/
theorem sec3_residue_count_witness_zmod_two :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let H := TauCeti.UniformHypergraph.complete 2 (Fin 2)
    Nat.card ↥(UniformHypergraph.zeroIndepTupleSet H
        ((ZMod 2)[X] ⧸ Ideal.span {(Polynomial.X : (ZMod 2)[X]) ^ 1}) 1) = 2 ∧
      (2 : ℕ) ^ 1 * UniformHypergraph.indepSetCount H 1 * (2 - 1) ^ 1 = 4 ∧
      ∀ (e : Fin (Nat.card (ZMod 2)) ≃ ZMod 2), e 0 = 0 →
        (polyRelRPrimeOverSet (ZMod 2) H 1 {Polynomial.X} ∩
          (polyTupleBox e (Fin 2) 1 : Set (Fin 2 → (ZMod 2)[X]))).ncard = 3 := by
  intro _ H
  have hX : (Polynomial.X : (ZMod 2)[X]).Monic ∧ Irreducible (Polynomial.X : (ZMod 2)[X]) :=
    ⟨Polynomial.monic_X, Polynomial.irreducible_X⟩
  have hX1_ne : (Polynomial.X : (ZMod 2)[X]) ^ 1 ≠ 0 := pow_ne_zero 1 hX.1.ne_zero
  have hcard_quot :
      Nat.card ((ZMod 2)[X] ⧸ Ideal.span {(Polynomial.X : (ZMod 2)[X]) ^ 1}) = 2 := by
    rw [natCard_quotient_span_eq_polyNorm hX1_ne, (hX.1.pow 1).polyNorm, Nat.card_zmod]
    simp
  have hfin : Finite ((ZMod 2)[X] ⧸ Ideal.span {(Polynomial.X : (ZMod 2)[X]) ^ 1}) :=
    Nat.finite_of_card_ne_zero (by omega)
  have hi0 : UniformHypergraph.indepSetCount H 0 = 1 :=
    UniformHypergraph.indepSetCount_complete 0 |>.trans (by simp)
  have hi1 : UniformHypergraph.indepSetCount H 1 = 2 :=
    UniformHypergraph.indepSetCount_complete 1 |>.trans (by simp)
  have hi2 : UniformHypergraph.indepSetCount H 2 = 0 :=
    UniformHypergraph.indepSetCount_complete 2 |>.trans (by simp)
  refine ⟨?_, ?_, ?_⟩
  · rw [UniformHypergraph.natCard_zeroIndepTupleSet, hcard_quot, hi1]
    norm_num
  · rw [hi1]; norm_num
  · intro e he
    have hper := ncard_polyRelRPrimeOverSet_inter_polyTupleBox e he H 1
      (S := {(Polynomial.X : (ZMod 2)[X])}) (by simp [hX]) (b := 1) le_rfl
    have hN : 1 * Nat.card (ZMod 2) ^
        (∏ f ∈ {(Polynomial.X : (ZMod 2)[X])}, f ^ 1).natDegree - 1 = 1 := by
      simp
    rw [hN] at hper
    rw [hper, Finset.prod_singleton, Nat.card_zmod, Fintype.card_fin]
    have hIic2 : (Finset.Iic 2 : Finset ℕ) = {0, 1, 2} := by decide
    rw [hIic2, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [hi0, hi1, hi2]

/-- Witness on `H = complete 1 (Fin 2)` over `(ZMod 2)[X]`: `indepSetCount H 1 = 0`,
`1 - localEulerFactor H (1 / 2) = 3 / 4 > ((2 - 1 : ℕ) : ℝ) ^ 2 * (1 / 2) ^ 2 = 1 / 4`, and
`polyRelRPrimeSet H 1` has natural density `0`. -/
theorem sec3_j_eq_one_bernoulli_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let H := TauCeti.UniformHypergraph.complete 1 (Fin 2)
    UniformHypergraph.indepSetCount H 1 = 0 ∧
      (1 : ℝ) - UniformHypergraph.localEulerFactor H (1 / 2 : ℝ) = 3 / 4 ∧
      ((Fintype.card (Fin 2) - 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 <
        1 - UniformHypergraph.localEulerFactor H (1 / 2 : ℝ) ∧
      ∀ (e : Fin (Nat.card (ZMod 2)) ≃ ZMod 2), e 0 = 0 →
        HasPolyDensity e (Fin 2) (polyRelRPrimeSet (Fq := ZMod 2) H 1) 0 := by
  intro _ H
  have hi1 : UniformHypergraph.indepSetCount H 1 = 0 :=
    UniformHypergraph.indepSetCount_complete 1 |>.trans (by simp)
  have hEul : UniformHypergraph.localEulerFactor H (1 / 2 : ℝ) = 1 / 4 := by
    rw [UniformHypergraph.localEulerFactor_complete (by simp : 1 ≤ Fintype.card (Fin 2))]
    simp [Finset.range_one]; norm_num
  refine ⟨hi1, by rw [hEul]; norm_num, by rw [hEul]; norm_num, ?_⟩
  intro e he
  have hthm :=
    hasPolyDensity_polyRelRPrimeSet e he H (r := 1) le_rfl le_rfl (by simp) (by simp)
  have hne : H.edges.Nonempty := ⟨{0}, mem_edges_complete.mpr (by simp)⟩
  have hprod0 := tendsto_prod_monicIrredUpTo_zero_of_one_uniform (Fq := ZMod 2) hne
  have hunit0 : ∀ f : {f : (ZMod 2)[X] // f.Monic ∧ Irreducible f},
      0 ≤ UniformHypergraph.localEulerFactor H
        (1 / (Nat.card (ZMod 2) : ℝ) ^ (1 * f.1.natDegree)) :=
    fun f ↦ UniformHypergraph.localEulerFactor_nonneg H (by positivity)
      (div_le_one_of_le₀ (one_le_pow₀ (by exact_mod_cast (Nat.card_pos (α := ZMod 2))))
        (by positivity))
  have hunit1 : ∀ f : {f : (ZMod 2)[X] // f.Monic ∧ Irreducible f},
      UniformHypergraph.localEulerFactor H
        (1 / (Nat.card (ZMod 2) : ℝ) ^ (1 * f.1.natDegree)) ≤ 1 :=
    fun f ↦ UniformHypergraph.localEulerFactor_le_one H (by positivity)
      (div_le_one_of_le₀ (one_le_pow₀ (by exact_mod_cast (Nat.card_pos (α := ZMod 2))))
        (by positivity))
  have hprod_tend := tendsto_prod_atTop_tprod_of_exhaustion hunit0 hunit1
    (monicIrredSubtypeUpTo_mono (Fq := ZMod 2)) (monicIrredSubtypeUpTo_exhaust (Fq := ZMod 2))
  have hprod_eq : (fun t : ℕ ↦ ∏ f ∈ monicIrredSubtypeUpTo (ZMod 2) t,
      UniformHypergraph.localEulerFactor H
        (1 / (Nat.card (ZMod 2) : ℝ) ^ (1 * f.1.natDegree))) =
      (fun t : ℕ ↦ ∏ f ∈ monicIrredUpTo (ZMod 2) t,
        UniformHypergraph.localEulerFactor H
          (1 / (Nat.card (ZMod 2) : ℝ) ^ f.natDegree)) := by
    ext t
    rw [prod_monicIrredSubtypeUpTo
      (fun f ↦ UniformHypergraph.localEulerFactor H
        (1 / (Nat.card (ZMod 2) : ℝ) ^ (1 * f.natDegree))) t]
    simp [one_mul]
  rw [hprod_eq] at hprod_tend
  have hD0 : (∏' f : {f : (ZMod 2)[X] // f.Monic ∧ Irreducible f},
      UniformHypergraph.localEulerFactor H
        (1 / (Nat.card (ZMod 2) : ℝ) ^ (1 * f.1.natDegree))) = 0 :=
    tendsto_nhds_unique hprod_tend hprod0
  rw [hD0] at hthm
  exact hthm

/-- Joint non-vacuity witness over `(ZMod 3)[X]` with `V = Fin 3`, `H = complete 2 (Fin 3)`, and
`r = 1`: for every zero-preserving indexing `e` of `ZMod 3`, `polyRelRPrimeSet H 1` has strictly
positive natural density equal to the Euler product over monic irreducible polynomials. -/
theorem zmod3_hasPolyDensity_complete_witness :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let H := TauCeti.UniformHypergraph.complete 2 (Fin 3)
    let D := ∏' f : {f : (ZMod 3)[X] // f.Monic ∧ Irreducible f},
      UniformHypergraph.localEulerFactor H (1 / (Nat.card (ZMod 3) : ℝ) ^ (1 * f.1.natDegree))
    0 < D ∧ ∀ (e : Fin (Nat.card (ZMod 3)) ≃ ZMod 3), e 0 = 0 →
      HasPolyDensity e (Fin 3) (polyRelRPrimeSet (Fq := ZMod 3) H 1) D := by
  intro _ H D
  exact ⟨(tprod_localEulerFactor_poly_pos_iff H le_rfl (by decide)).mpr (Or.inl le_rfl),
    fun e he ↦ hasPolyDensity_polyRelRPrimeSet e he H le_rfl (by decide) (by decide) (by decide)⟩

end Sec3ErrataWitnesses

end Papers.arxiv_2106_14061

end
