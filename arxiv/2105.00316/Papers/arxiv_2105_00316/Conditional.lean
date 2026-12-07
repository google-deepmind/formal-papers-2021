module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Chakraborty, Debolina Paul,
   Swagatam Das, "t-Entropy: A New Measure of Uncertainty with Some Applications",
   arXiv:2105.00316 (v2), https://arxiv.org/abs/2105.00316. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00316.Defs
public import Mathlib.Probability.Independence.Basic

import Papers.arxiv_2105_00316.Convexity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Conditional $t$-Entropy, Subadditivity, and Strong Subadditivity

Conditional and joint $t$-entropy inequalities and equality characterizations from
Saptarshi Chakraborty, Debolina Paul, and Swagatam Das, *"t-Entropy: A New Measure of
Uncertainty with Some Applications"* (`arXiv:2105.00316v2`), proved under standard Lean axioms.

## Main declarations

- `condTEntropy_eq_sum_condTEntropyAt`, `condTEntropyRV_eq_sum_condTEntropyRVAt`:
  Property 13 (`main.tex:563-568`), $H_c(X \mid Y) = \sum_y p(y) H_c(X \mid Y = y)$.
- `condTEntropy_le_tEntropyMeasure_fst`, `condTEntropy_eq_tEntropyMeasure_fst_iff`,
  `condTEntropyRV_le_tEntropyRV`, `condTEntropyRV_eq_tEntropyRV_iff`:
  Property 9 (``, `main.tex:441-444`), conditioning reduces $t$-entropy with
  equality for $c > 0$ iff $X$ and $Y$ are independent (`IndepFun`).
- `condTEntropyRV_prod_right_le`, `condTEntropyRV_prod_right_eq_iff`:
  Remark on Strong Subadditivity (`main.tex:474-476`), $H_c(X \mid Y, Z) \le H_c(X \mid Z)$
  with equality iff $(Y, Z, X)$ satisfies Markov conditional independence.
- `tEntropyRV_le_jointTEntropyRV_left`, `tEntropyRV_le_jointTEntropyRV_right`,
  `max_tEntropyRV_le_jointTEntropyRV`, `tEntropyRV_le_pi_fin`, `sup'_tEntropyRV_le_pi_fin`:
  Property 10 (``, `main.tex:479-482`) and its $n$-variable corollary
  (`main.tex:501-503`).
- `jointTEntropyRV_le_add_condTEntropyRV`, `tEntropyRV_pi_fin_le_sum_condTEntropyRV`:
  Property 11 (``, `main.tex:509-512`) and chain-rule inequality corollary
  (`main.tex:540-542`), proved via the Mean Value Theorem rather than the flawed inverse-tangent
  addition step.
- `jointTEntropyRV_le_add`, `tEntropyRV_pi_fin_le_sum`:
  Property 12 (``, `main.tex:547-550`) and its $n$-variable subadditivity
  corollary (`main.tex:556-558`).
- `subadditivity_arctan_step_counterexample`: counterexample witness for the inverse-tangent
  addition step in `main.tex:524` when $1 / p(x, y)^c > 1$.

## Source correspondence

- `main.tex:441-472` (``): `condTEntropy_le_tEntropyMeasure_fst`,
  `condTEntropy_eq_tEntropyMeasure_fst_iff`, `condTEntropyRV_le_tEntropyRV`,
  `condTEntropyRV_eq_tEntropyRV_iff`.
- `main.tex:474-476` (`Remark`): `condTEntropyRV_prod_right_le`,
  `condTEntropyRV_prod_right_eq_iff`.
- `main.tex:479-506` (`` and Corollary): `tEntropyRV_le_jointTEntropyRV_left`,
  `tEntropyRV_le_jointTEntropyRV_right`, `max_tEntropyRV_le_jointTEntropyRV`,
  `tEntropyRV_le_pi_fin`, `sup'_tEntropyRV_le_pi_fin`.
- `main.tex:509-546` (`` and Corollary):
  `jointTEntropyRV_le_add_condTEntropyRV`, `tEntropyRV_pi_fin_le_sum_condTEntropyRV`.
- `main.tex:547-561` (`` and Corollary): `jointTEntropyRV_le_add`,
  `tEntropyRV_pi_fin_le_sum`.
- `main.tex:563-568` (Property 13): `condTEntropy_eq_sum_condTEntropyAt`,
  `condTEntropyRV_eq_sum_condTEntropyRVAt`.

## Formalization notes

- In the proof of Property 11 (`main.tex:522-524`), the equivalence between lines 523 and 524
  applies $\tan^{-1}(a) + \tan^{-1}(b) = \tan^{-1}((a + b) / (1 - a b))$ to
  $a = 1 / p(x, y)^c > 1$ and $b = 1$, where $a b > 1$ violates the identity's domain
  condition and leaves the two sides differing by $\pi$
  (`subadditivity_arctan_step_counterexample`). The theorem itself
  (`jointTEntropyRV_le_add_condTEntropyRV`) holds and is proved directly via a Mean Value Theorem
  bound on $s \mapsto \pi / 4 + \tan^{-1}(s t) - \tan^{-1}(s) - \tan^{-1}(t)$.
-/

public section

noncomputable section

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory Real

namespace Papers.arxiv_2105_00316

section MarginalHelpers

variable {Ω α β γ : Type*}

private lemma sum_measureReal_singleton_eq_one [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑ x : α, μ.real {x} = 1 := by
  simpa only [Finset.coe_univ, probReal_univ] using
    sum_measureReal_singleton (μ := μ) Finset.univ

private lemma snd_apply_singleton_eq_sum [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (ρ : Measure (α × β)) (y : β) : ρ.snd {y} = ∑ x : α, ρ {(x, y)} := by
  rw [Measure.snd_apply (measurableSet_singleton y),
    show Prod.snd ⁻¹' ({y} : Set β) =
      ((Finset.univ ×ˢ ({y} : Finset β) : Finset (α × β)) : Set (α × β)) by
      ext ⟨x', y'⟩; simp [eq_comm],
    ← sum_measure_singleton, Finset.sum_product_right, Finset.sum_singleton]

private lemma snd_real_singleton_eq_sum [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (ρ : Measure (α × β)) [IsFiniteMeasure ρ] (y : β) :
    ρ.snd.real {y} = ∑ x : α, ρ.real {(x, y)} := by
  rw [Measure.real, snd_apply_singleton_eq_sum,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _]
  rfl

private lemma fst_real_singleton_eq_sum [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (ρ : Measure (α × β)) [IsFiniteMeasure ρ] (x : α) :
    ρ.fst.real {x} = ∑ y : β, ρ.real {(x, y)} := by
  rw [← Measure.snd_map_swap, snd_real_singleton_eq_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [Measure.real, Measure.map_apply measurable_swap (measurableSet_singleton _),
      show Prod.swap ⁻¹' ({(y, x)} : Set (β × α)) = {(x, y)} by ext ⟨a, b⟩; simp [and_comm],
      Measure.real]

private lemma singleton_le_snd_real [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (ρ : Measure (α × β)) [IsFiniteMeasure ρ] (x : α) (y : β) :
    ρ.real {(x, y)} ≤ ρ.snd.real {y} := by
  rw [Measure.real, Measure.real, Measure.snd_apply (measurableSet_singleton y)]
  exact ENNReal.toReal_mono (measure_ne_top ρ _)
    (measure_mono (Set.singleton_subset_iff.mpr rfl))

private lemma singleton_le_fst_real [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] (ρ : Measure (α × β)) [IsFiniteMeasure ρ] (x : α) (y : β) :
    ρ.real {(x, y)} ≤ ρ.fst.real {x} := by
  rw [Measure.real, Measure.real, Measure.fst_apply (measurableSet_singleton x)]
  exact ENNReal.toReal_mono (measure_ne_top ρ _)
    (measure_mono (Set.singleton_subset_iff.mpr rfl))

private lemma singleton_eq_zero_of_snd_real [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {ρ : Measure (α × β)} [IsFiniteMeasure ρ] {y : β} (hy : ρ.snd.real {y} = 0) (x : α) :
    ρ.real {(x, y)} = 0 :=
  le_antisymm ((singleton_le_snd_real ρ x y).trans_eq hy) measureReal_nonneg

private lemma prod_real_singleton [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] (x : α) (y : β) :
    (μ.prod ν).real {(x, y)} = μ.real {x} * ν.real {y} := by
  rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
    Measure.real, Measure.real]

private lemma measure_eq_of_singleton [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} (h : ∀ x : α, μ {x} = ν {x}) :
    μ = ν := by
  ext s _
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun x _ ↦ h x

private lemma tEntropyMeasure_zero_param [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    tEntropyMeasure 0 μ = 0 := by
  rw [tEntropyMeasure_def, tEntropy_def]
  simp_rw [Real.rpow_zero, div_one, Real.arctan_one]
  rw [← Finset.sum_mul, sum_measureReal_singleton_eq_one, one_mul, sub_self]

/-- `tEntropyMeasure` is invariant under pushing forward along a measurable equivalence. -/
theorem tEntropyMeasure_map_equiv [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (e : α ≃ᵐ β) (c : ℝ) (μ : Measure α) :
    tEntropyMeasure c (μ.map e) = tEntropyMeasure c μ := by
  rw [tEntropyMeasure_def, tEntropyMeasure_def, tEntropy_def, tEntropy_def]
  congr 1
  refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans
    (e.toEquiv.symm.sum_comp fun a ↦ μ.real {a} * Real.arctan (1 / μ.real {a} ^ c))
  rw [Measure.real, Measure.map_apply e.measurable (measurableSet_singleton b),
    show e ⁻¹' ({b} : Set β) = {e.symm b} by ext a; simp [e.eq_symm_apply], Measure.real]
  rfl

/-- `tEntropyRV` is invariant under postcomposition with a measurable equivalence. -/
theorem tEntropyRV_comp_equiv [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure Ω} (e : α ≃ᵐ β) (c : ℝ) {X : Ω → α} (hX : AEMeasurable X P) :
    tEntropyRV c (e ∘ X) P = tEntropyRV c X P := by
  rw [tEntropyRV_def, tEntropyRV_def,
    ← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hX,
    tEntropyMeasure_map_equiv]

end MarginalHelpers

section Property13

variable {Ω α β : Type*}

/-- **Property 13** (`main.tex:563-568`), measure-level form:
`condTEntropy c ρ = ∑ y : β, ρ.snd.real {y} * condTEntropyAt c ρ y` for any probability measure
`ρ` on `α × β`. -/
theorem condTEntropy_eq_sum_condTEntropyAt [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (c : ℝ) (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    condTEntropy c ρ = ∑ y : β, ρ.snd.real {y} * condTEntropyAt c ρ y := by
  rw [condTEntropy_def]
  have hterm : ∀ y : β, ρ.snd.real {y} * condTEntropyAt c ρ y =
      (∑ x : α, ρ.real {(x, y)} *
        Real.arctan (1 / (ρ.real {(x, y)} / ρ.snd.real {y}) ^ c)) -
        ρ.snd.real {y} * (Real.pi / 4) := fun y ↦ by
    rw [condTEntropyAt_def, tEntropy_def, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hy : ρ.snd.real {y} = 0
    · simp [hy, singleton_eq_zero_of_snd_real hy]
    · rw [← mul_assoc, mul_div_cancel₀ _ hy]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_measureReal_singleton_eq_one ρ.snd, one_mul]

/-- **Property 13** (`main.tex:563-568`), random-variable form:
$H_c(X \mid Y) = \sum_{y \in \mathcal{Y}} p(y) H_c(X \mid Y = y)$. -/
theorem condTEntropyRV_eq_sum_condTEntropyRVAt [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P] (c : ℝ)
    {X : Ω → α} {Y : Ω → β} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    condTEntropyRV c X Y P = ∑ y : β, P.real (Y ⁻¹' {y}) * condTEntropyRVAt c X Y P y := by
  rw [condTEntropyRV_def, condTEntropy_eq_sum_condTEntropyAt, Measure.snd_map_prodMk₀ hX hY]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [condTEntropyRVAt_def, Measure.real,
    Measure.map_apply_of_aemeasurable hY (measurableSet_singleton y), Measure.real]

end Property13

section Property9

variable {Ω α β : Type*}

private lemma condTEntropy_fiber_le [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {c : ℝ} (hc : 0 < c) (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (x : α) :
    ∑ y : β, ρ.real {(x, y)} * Real.arctan (1 / (ρ.real {(x, y)} / ρ.snd.real {y}) ^ c) ≤
      ρ.fst.real {x} * Real.arctan (1 / ρ.fst.real {x} ^ c) := by
  set u : ℝ := ρ.fst.real {x}
  rcases (measureReal_nonneg (μ := ρ.fst) (s := {x})).eq_or_lt with hu0 | hu_pos
  · have hzero : ∀ y : β, ρ.real {(x, y)} = 0 := fun y ↦
      le_antisymm ((singleton_le_fst_real ρ x y).trans_eq hu0.symm) measureReal_nonneg
    dsimp [u]
    simp [hu0.symm, hzero]
  · have hu1 : u ≤ 1 := by
      simpa only [probReal_univ] using measureReal_mono (μ := ρ.fst) (Set.subset_univ {x})
    have hpt : ∀ y : β,
        ρ.real {(x, y)} * Real.arctan (1 / (ρ.real {(x, y)} / ρ.snd.real {y}) ^ c) ≤
          ρ.snd.real {y} * (u * Real.arctan (1 / u ^ c)) +
            tEntropyTermDeriv c u * (ρ.real {(x, y)} - ρ.snd.real {y} * u) := fun y ↦ by
      by_cases hy : ρ.snd.real {y} = 0
      · have hxy0 := singleton_eq_zero_of_snd_real hy x
        simp [hy, hxy0]
      · have hy_pos : 0 < ρ.snd.real {y} :=
          lt_of_le_of_ne measureReal_nonneg (Ne.symm hy)
        set r : ℝ := ρ.real {(x, y)} / ρ.snd.real {y}
        have hr0 : 0 ≤ r := div_nonneg measureReal_nonneg hy_pos.le
        have hr1 : r ≤ 1 := (div_le_one hy_pos).mpr (singleton_le_snd_real ρ x y)
        have htang := tEntropyTerm_tangent_le hc hu_pos hu1 hr0 hr1
        have hmul := mul_le_mul_of_nonneg_left htang hy_pos.le
        have hleft : ρ.snd.real {y} * (r * Real.arctan (1 / r ^ c)) =
            ρ.real {(x, y)} * Real.arctan (1 / r ^ c) := by
          dsimp [r]; rw [← mul_assoc, mul_div_cancel₀ _ hy]
        have hright : ρ.snd.real {y} * (u * Real.arctan (1 / u ^ c) +
            tEntropyTermDeriv c u * (r - u)) =
            ρ.snd.real {y} * (u * Real.arctan (1 / u ^ c)) +
              tEntropyTermDeriv c u * (ρ.real {(x, y)} - ρ.snd.real {y} * u) := by
          dsimp [r]; rw [mul_add, mul_left_comm (ρ.snd.real {y}) (tEntropyTermDeriv c u),
            mul_sub, mul_div_cancel₀ _ hy]
        linarith
    calc ∑ y : β, ρ.real {(x, y)} * Real.arctan (1 / (ρ.real {(x, y)} / ρ.snd.real {y}) ^ c)
        ≤ ∑ y : β, (ρ.snd.real {y} * (u * Real.arctan (1 / u ^ c)) +
            tEntropyTermDeriv c u * (ρ.real {(x, y)} - ρ.snd.real {y} * u)) :=
          Finset.sum_le_sum fun y _ ↦ hpt y
      _ = (∑ y : β, ρ.snd.real {y}) * (u * Real.arctan (1 / u ^ c)) +
            tEntropyTermDeriv c u * ((∑ y : β, ρ.real {(x, y)}) -
              (∑ y : β, ρ.snd.real {y}) * u) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = u * Real.arctan (1 / u ^ c) := by
          rw [sum_measureReal_singleton_eq_one ρ.snd, ← fst_real_singleton_eq_sum ρ x]
          change 1 * (u * Real.arctan (1 / u ^ c)) + tEntropyTermDeriv c u * (u - 1 * u) = _
          ring

/-- **Property 9** (``, `main.tex:441-444`), measure-level form:
conditioning reduces $t$-entropy, `condTEntropy c ρ ≤ tEntropyMeasure c ρ.fst`. -/
theorem condTEntropy_le_tEntropyMeasure_fst [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {c : ℝ} (hc : 0 < c) (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    condTEntropy c ρ ≤ tEntropyMeasure c ρ.fst := by
  rw [condTEntropy_def, tEntropyMeasure_def, tEntropy_def, Finset.sum_comm]
  refine sub_le_sub_right (Finset.sum_le_sum fun x _ ↦ condTEntropy_fiber_le hc ρ x) _

/-- **Property 9** (``, `main.tex:441-444`), measure-level equality
characterization: for `c > 0`,
`condTEntropy c ρ = tEntropyMeasure c ρ.fst ↔ ρ = ρ.fst.prod ρ.snd`. -/
theorem condTEntropy_eq_tEntropyMeasure_fst_iff [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {c : ℝ} (hc : 0 < c) (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    condTEntropy c ρ = tEntropyMeasure c ρ.fst ↔ ρ = ρ.fst.prod ρ.snd := by
  have hreal_iff : condTEntropy c ρ = tEntropyMeasure c ρ.fst ↔
      ∀ (x : α) (y : β), ρ.real {(x, y)} = ρ.fst.real {x} * ρ.snd.real {y} := by
    rw [condTEntropy_def, tEntropyMeasure_def, tEntropy_def, Finset.sum_comm, sub_left_inj,
      Finset.sum_eq_sum_iff_of_le fun x _ ↦ condTEntropy_fiber_le hc ρ x]
    constructor
    · intro h x y
      set u : ℝ := ρ.fst.real {x}
      rcases (measureReal_nonneg (μ := ρ.fst) (s := {x})).eq_or_lt with hu0 | hu_pos
      · have hxy0 := le_antisymm ((singleton_le_fst_real ρ x y).trans_eq hu0.symm)
          measureReal_nonneg
        dsimp [u]
        rw [hxy0, ← hu0, zero_mul]
      · by_cases hy : ρ.snd.real {y} = 0
        · rw [singleton_eq_zero_of_snd_real hy x, hy, mul_zero]
        · have hu1 : u ≤ 1 := by
            simpa only [probReal_univ] using measureReal_mono (μ := ρ.fst) (Set.subset_univ {x})
          have hy_pos : 0 < ρ.snd.real {y} :=
            lt_of_le_of_ne measureReal_nonneg (Ne.symm hy)
          have hfiber := h x (Finset.mem_univ x)
          have hsum_eq :
              ∑ y' : β, ρ.real {(x, y')} *
                Real.arctan (1 / (ρ.real {(x, y')} / ρ.snd.real {y'}) ^ c) =
              ∑ y' : β, (ρ.snd.real {y'} * (u * Real.arctan (1 / u ^ c)) +
                tEntropyTermDeriv c u * (ρ.real {(x, y')} - ρ.snd.real {y'} * u)) := by
            refine hfiber.trans ?_
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
              Finset.sum_sub_distrib, ← Finset.sum_mul,
              sum_measureReal_singleton_eq_one ρ.snd, ← fst_real_singleton_eq_sum ρ x]
            change u * Real.arctan (1 / u ^ c) =
              1 * (u * Real.arctan (1 / u ^ c)) + tEntropyTermDeriv c u * (u - 1 * u)
            ring
          have hy_eq :
              ρ.real {(x, y)} * Real.arctan (1 / (ρ.real {(x, y)} / ρ.snd.real {y}) ^ c) =
              ρ.snd.real {y} * (u * Real.arctan (1 / u ^ c)) +
                tEntropyTermDeriv c u * (ρ.real {(x, y)} - ρ.snd.real {y} * u) := by
            refine (Finset.sum_eq_sum_iff_of_le fun y' _ ↦ ?_).mp hsum_eq y (Finset.mem_univ y)
            by_cases hy' : ρ.snd.real {y'} = 0
            · simp [hy', singleton_eq_zero_of_snd_real hy' x]
            · have hy'_pos : 0 < ρ.snd.real {y'} :=
                lt_of_le_of_ne measureReal_nonneg (Ne.symm hy')
              have hr0 : 0 ≤ ρ.real {(x, y')} / ρ.snd.real {y'} :=
                div_nonneg measureReal_nonneg hy'_pos.le
              have hr1 : ρ.real {(x, y')} / ρ.snd.real {y'} ≤ 1 :=
                (div_le_one hy'_pos).mpr (singleton_le_snd_real ρ x y')
              have hmul := mul_le_mul_of_nonneg_left
                (tEntropyTerm_tangent_le hc hu_pos hu1 hr0 hr1) hy'_pos.le
              have h1 : ρ.snd.real {y'} * ((ρ.real {(x, y')} / ρ.snd.real {y'}) *
                  Real.arctan (1 / (ρ.real {(x, y')} / ρ.snd.real {y'}) ^ c)) =
                  ρ.real {(x, y')} *
                    Real.arctan (1 / (ρ.real {(x, y')} / ρ.snd.real {y'}) ^ c) := by
                rw [← mul_assoc, mul_div_cancel₀ _ hy']
              have h2 : ρ.snd.real {y'} * (u * Real.arctan (1 / u ^ c) +
                  tEntropyTermDeriv c u * (ρ.real {(x, y')} / ρ.snd.real {y'} - u)) =
                  ρ.snd.real {y'} * (u * Real.arctan (1 / u ^ c)) +
                    tEntropyTermDeriv c u * (ρ.real {(x, y')} - ρ.snd.real {y'} * u) := by
                rw [mul_add, mul_left_comm (ρ.snd.real {y'}) (tEntropyTermDeriv c u),
                  mul_sub, mul_div_cancel₀ _ hy']
              linarith
          set r : ℝ := ρ.real {(x, y)} / ρ.snd.real {y}
          have hr0 : 0 ≤ r := div_nonneg measureReal_nonneg hy_pos.le
          have hr1 : r ≤ 1 := (div_le_one hy_pos).mpr (singleton_le_snd_real ρ x y)
          have htang_eq : r * Real.arctan (1 / r ^ c) =
              u * Real.arctan (1 / u ^ c) + tEntropyTermDeriv c u * (r - u) := by
            apply mul_left_cancel₀ hy
            calc ρ.snd.real {y} * (r * Real.arctan (1 / r ^ c))
                = ρ.real {(x, y)} * Real.arctan (1 / r ^ c) := by
                  dsimp [r]; rw [← mul_assoc, mul_div_cancel₀ _ hy]
              _ = ρ.snd.real {y} * (u * Real.arctan (1 / u ^ c)) +
                    tEntropyTermDeriv c u * (ρ.real {(x, y)} - ρ.snd.real {y} * u) := hy_eq
              _ = ρ.snd.real {y} * (u * Real.arctan (1 / u ^ c) +
                    tEntropyTermDeriv c u * (r - u)) := by
                  dsimp [r]; field_simp [hy]
          have hru := (tEntropyTerm_tangent_eq_iff hc hu_pos hu1 hr0 hr1).mp htang_eq
          exact (div_eq_iff hy).mp hru
    · intro hind x _
      have hterm : ∀ y : β,
          ρ.real {(x, y)} * Real.arctan (1 / (ρ.real {(x, y)} / ρ.snd.real {y}) ^ c) =
          ρ.snd.real {y} * (ρ.fst.real {x} * Real.arctan (1 / ρ.fst.real {x} ^ c)) := fun y ↦ by
        rw [hind x y]
        by_cases hy : ρ.snd.real {y} = 0
        · simp [hy]
        · rw [mul_div_cancel_right₀ _ hy]; ring
      simp_rw [hterm, ← Finset.sum_mul, sum_measureReal_singleton_eq_one ρ.snd, one_mul]
  refine hreal_iff.trans ⟨fun h ↦ measure_eq_of_singleton fun ⟨x, y⟩ ↦ ?_, fun h x y ↦ ?_⟩
  · exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ρ _)
      (measure_ne_top (ρ.fst.prod ρ.snd) _)).mp ((h x y).trans (prod_real_singleton _ _ x y).symm)
  · conv_lhs => rw [h, prod_real_singleton]

/-- **Property 9** (``, `main.tex:441-444`), random-variable inequality:
for `c > 0`, $H_c(X \mid Y) \le H_c(X)$. -/
theorem condTEntropyRV_le_tEntropyRV [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c)
    {X : Ω → α} {Y : Ω → β} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    condTEntropyRV c X Y P ≤ tEntropyRV c X P := by
  rw [condTEntropyRV_def, tEntropyRV_def, ← Measure.fst_map_prodMk₀ hX hY]
  exact condTEntropy_le_tEntropyMeasure_fst hc _

/-- **Property 9** (``, `main.tex:441-444`), random-variable equality
characterization: for `c > 0`, $H_c(X \mid Y) = H_c(X) \iff X \perp_P Y$. -/
theorem condTEntropyRV_eq_tEntropyRV_iff [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c)
    {X : Ω → α} {Y : Ω → β} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    condTEntropyRV c X Y P = tEntropyRV c X P ↔ X ⟂ᵢ[P] Y := by
  rw [condTEntropyRV_def, tEntropyRV_def, ← Measure.fst_map_prodMk₀ hX hY,
    condTEntropy_eq_tEntropyMeasure_fst_iff hc, Measure.fst_map_prodMk₀ hX hY,
    Measure.snd_map_prodMk₀ hX hY, ← indepFun_iff_map_prod_eq_prod_map_map hX hY]

end Property9

section StrongSubadditivityRemark

variable {Ω α β γ : Type*}

private def fiberJointPMF [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (μ : Measure ((α × β) × γ)) [IsProbabilityMeasure μ] (w : γ) (hw : μ.snd {w} ≠ 0) :
    PMF (α × β) :=
  PMF.ofFintype (fun z ↦ μ {(z, w)} * (μ.snd {w})⁻¹) (by
    rw [← Finset.sum_mul, ← snd_apply_singleton_eq_sum μ w,
      ENNReal.mul_inv_cancel hw (measure_ne_top _ _)])

private lemma fiberJointPMF_real_apply [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (μ : Measure ((α × β) × γ)) [IsProbabilityMeasure μ] (w : γ) (hw : μ.snd {w} ≠ 0)
    (z : α × β) :
    (fiberJointPMF μ w hw).toMeasure.real {z} = μ.real {(z, w)} / μ.snd.real {w} := by
  rw [Measure.real,
    (fiberJointPMF μ w hw).toMeasure_apply_singleton _ (measurableSet_singleton _),
    fiberJointPMF, PMF.ofFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, Measure.real,
    Measure.real, div_eq_mul_inv]

private lemma condTEntropyRV_prod_right_fiber [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [Fintype γ] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {P : Measure Ω} [IsProbabilityMeasure P] (c : ℝ)
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    let μ := P.map fun ω ↦ ((X ω, Y ω), Z ω)
    condTEntropyRV c X (fun ω ↦ (Y ω, Z ω)) P =
      (∑ w : γ, if hw : μ.snd {w} = 0 then 0 else
        μ.snd.real {w} * (condTEntropy c (fiberJointPMF μ w hw).toMeasure + Real.pi / 4)) -
        Real.pi / 4 := by
  classical
  intro μ
  have heq : P.map (fun ω ↦ (X ω, (Y ω, Z ω))) = μ.map MeasurableEquiv.prodAssoc := by
    symm
    exact AEMeasurable.map_map_of_aemeasurable
      MeasurableEquiv.prodAssoc.measurable.aemeasurable ((hX.prodMk hY).prodMk hZ)
  have hsing : ∀ x y w, (P.map fun ω ↦ (X ω, (Y ω, Z ω))).real {(x, (y, w))} =
      μ.real {((x, y), w)} := fun x y w ↦ by
    rw [heq, Measure.real, Measure.map_apply MeasurableEquiv.prodAssoc.measurable
      (measurableSet_singleton _), show MeasurableEquiv.prodAssoc ⁻¹' ({(x, (y, w))} :
      Set (α × β × γ)) = {((x, y), w)} by
        ext ⟨⟨a, b⟩, d⟩; simp [MeasurableEquiv.prodAssoc, Prod.ext_iff, and_assoc],
      Measure.real]
  have hsnd : ∀ y w, (P.map fun ω ↦ (X ω, (Y ω, Z ω))).snd.real {(y, w)} =
      ∑ x : α, μ.real {((x, y), w)} := fun y w ↦ by
    rw [snd_real_singleton_eq_sum]
    exact Finset.sum_congr rfl fun x _ ↦ hsing x y w
  rw [condTEntropyRV_def, condTEntropy_def, Fintype.sum_prod_type_right]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs with hw
  · have hw0 : μ.snd.real {w} = 0 := by simp [Measure.real, hw]
    have hzero : ∀ x y, μ.real {((x, y), w)} = 0 := fun x y ↦
      singleton_eq_zero_of_snd_real hw0 (x, y)
    simp [hsing, hzero]
  · have hw_ne : μ.snd.real {w} ≠ 0 := (ENNReal.toReal_pos hw (measure_ne_top _ _)).ne'
    set q := (fiberJointPMF μ w hw).toMeasure
    have hq_snd : ∀ y : β, q.snd.real {y} = (∑ x : α, μ.real {((x, y), w)}) / μ.snd.real {w} :=
      fun y ↦ by
        rw [snd_real_singleton_eq_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun x _ ↦ fiberJointPMF_real_apply μ w hw (x, y)
    rw [condTEntropy_def, sub_add_cancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hsing x y w, hsnd y w, fiberJointPMF_real_apply μ w hw (x, y), hq_snd y,
      ← mul_assoc, mul_div_cancel₀ _ hw_ne, div_div_div_cancel_right₀ hw_ne]

private lemma condTEntropyRV_given_snd_fiber [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [Fintype γ] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {P : Measure Ω} [IsProbabilityMeasure P] (c : ℝ)
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    let μ := P.map fun ω ↦ ((X ω, Y ω), Z ω)
    condTEntropyRV c X Z P =
      (∑ w : γ, if hw : μ.snd {w} = 0 then 0 else
        μ.snd.real {w} * (tEntropyMeasure c (fiberJointPMF μ w hw).toMeasure.fst +
          Real.pi / 4)) - Real.pi / 4 := by
  classical
  intro μ
  have hsnd_eq : (P.map fun ω ↦ (X ω, Z ω)).snd = μ.snd := by
    rw [Measure.snd_map_prodMk₀ hX hZ, Measure.snd_map_prodMk₀ (hX.prodMk hY) hZ]
  have hsing : ∀ x w, (P.map fun ω ↦ (X ω, Z ω)).real {(x, w)} =
      ∑ y : β, μ.real {((x, y), w)} := fun x w ↦ by
    have heq : P.map (fun ω ↦ (X ω, Z ω)) =
        (P.map fun ω ↦ ((X ω, Z ω), Y ω)).fst := (Measure.fst_map_prodMk₀ (hX.prodMk hZ) hY).symm
    rw [heq, fst_real_singleton_eq_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable ((hX.prodMk hZ).prodMk hY) (measurableSet_singleton _),
      Measure.map_apply_of_aemeasurable ((hX.prodMk hY).prodMk hZ) (measurableSet_singleton _)]
    congr 2; ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]; tauto
  rw [condTEntropyRV_def, condTEntropy_def, hsnd_eq]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs with hw
  · have hw0 : μ.snd.real {w} = 0 := by simp [Measure.real, hw]
    have hzero : ∀ x, (P.map fun ω ↦ (X ω, Z ω)).real {(x, w)} = 0 := fun x ↦ by
      rw [hsing x w]
      exact Finset.sum_eq_zero fun y _ ↦ singleton_eq_zero_of_snd_real hw0 (x, y)
    simp [hzero]
  · have hw_ne : μ.snd.real {w} ≠ 0 := (ENNReal.toReal_pos hw (measure_ne_top _ _)).ne'
    set q := (fiberJointPMF μ w hw).toMeasure
    have hq_fst : ∀ x : α, q.fst.real {x} = (∑ y : β, μ.real {((x, y), w)}) / μ.snd.real {w} :=
      fun x ↦ by
        rw [fst_real_singleton_eq_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun y _ ↦ fiberJointPMF_real_apply μ w hw (x, y)
    rw [tEntropyMeasure_def, tEntropy_def, sub_add_cancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hsing x w, hq_fst x, ← mul_assoc, mul_div_cancel₀ _ hw_ne]

/-- **Remark on Strong Subadditivity** (`main.tex:474-476`):
conditioning on an additional random variable `Y` reduces conditional $t$-entropy,
$H_c(X \mid (Y, Z)) \le H_c(X \mid Z)$ for `c > 0`. -/
theorem condTEntropyRV_prod_right_le [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c)
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condTEntropyRV c X (fun ω ↦ (Y ω, Z ω)) P ≤ condTEntropyRV c X Z P := by
  set μ := P.map fun ω ↦ ((X ω, Y ω), Z ω)
  rw [condTEntropyRV_prod_right_fiber c hX hY hZ, condTEntropyRV_given_snd_fiber c hX hY hZ]
  refine sub_le_sub_right (Finset.sum_le_sum fun w _ ↦ ?_) _
  split_ifs with hw
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left
      (add_le_add (condTEntropy_le_tEntropyMeasure_fst hc _) le_rfl) measureReal_nonneg

/-- **Remark on Strong Subadditivity — Markov Equality Characterization** (`main.tex:474-476`):
for `c > 0`, $H_c(X \mid (Y, Z)) = H_c(X \mid Z)$ holds if and only if $(Y, Z, X)$ satisfies
conditional independence given $Z$, i.e.,
$P(X = x, Y = y, Z = w) P(Z = w) = P(X = x, Z = w) P(Y = y, Z = w)$ for all $x, y, w$. -/
theorem condTEntropyRV_prod_right_eq_iff [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c)
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condTEntropyRV c X (fun ω ↦ (Y ω, Z ω)) P = condTEntropyRV c X Z P ↔
      ∀ (x : α) (y : β) (w : γ),
        P.real (X ⁻¹' {x} ∩ (Y ⁻¹' {y} ∩ Z ⁻¹' {w})) * P.real (Z ⁻¹' {w}) =
          P.real (X ⁻¹' {x} ∩ Z ⁻¹' {w}) * P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {w}) := by
  set μ := P.map fun ω ↦ ((X ω, Y ω), Z ω)
  have hId : ∀ (x : α) (y : β) (w : γ),
      (P.real (X ⁻¹' {x} ∩ (Y ⁻¹' {y} ∩ Z ⁻¹' {w})) * P.real (Z ⁻¹' {w}) =
        P.real (X ⁻¹' {x} ∩ Z ⁻¹' {w}) * P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {w})) ↔
      μ.real {((x, y), w)} * μ.snd.real {w} =
        (∑ y' : β, μ.real {((x, y'), w)}) * (∑ x' : α, μ.real {((x', y), w)}) := fun x y w ↦ by
    have hZ_eq : P.real (Z ⁻¹' {w}) = μ.snd.real {w} := by
      rw [Measure.snd_map_prodMk₀ (hX.prodMk hY) hZ, Measure.real, Measure.real,
        Measure.map_apply_of_aemeasurable hZ (measurableSet_singleton w)]
    have hXYZ_eq : P.real (X ⁻¹' {x} ∩ (Y ⁻¹' {y} ∩ Z ⁻¹' {w})) = μ.real {((x, y), w)} := by
      rw [Measure.real, Measure.real,
        Measure.map_apply_of_aemeasurable ((hX.prodMk hY).prodMk hZ) (measurableSet_singleton _)]
      congr 2; ext ω; simp [Prod.ext_iff, and_assoc]
    have hXZ_eq : P.real (X ⁻¹' {x} ∩ Z ⁻¹' {w}) = ∑ y' : β, μ.real {((x, y'), w)} := by
      have hfst : P.map (fun ω ↦ (X ω, Z ω)) = (P.map fun ω ↦ ((X ω, Z ω), Y ω)).fst :=
        (Measure.fst_map_prodMk₀ (hX.prodMk hZ) hY).symm
      have hpre : P.real (X ⁻¹' {x} ∩ Z ⁻¹' {w}) = (P.map fun ω ↦ (X ω, Z ω)).real {(x, w)} := by
        rw [Measure.real, Measure.real,
          Measure.map_apply_of_aemeasurable (hX.prodMk hZ) (measurableSet_singleton _)]
        congr 2; ext ω; simp [Prod.ext_iff]
      rw [hpre, hfst, fst_real_singleton_eq_sum]
      refine Finset.sum_congr rfl fun y' _ ↦ ?_
      rw [Measure.real, Measure.real,
        Measure.map_apply_of_aemeasurable ((hX.prodMk hZ).prodMk hY) (measurableSet_singleton _),
        Measure.map_apply_of_aemeasurable ((hX.prodMk hY).prodMk hZ) (measurableSet_singleton _)]
      congr 2; ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]; tauto
    have hYZ_eq : P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {w}) = ∑ x' : α, μ.real {((x', y), w)} := by
      have hsnd : P.map (fun ω ↦ (Y ω, Z ω)) = (P.map fun ω ↦ (X ω, (Y ω, Z ω))).snd :=
        (Measure.snd_map_prodMk₀ hX (hY.prodMk hZ)).symm
      have hpre : P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {w}) = (P.map fun ω ↦ (Y ω, Z ω)).real {(y, w)} := by
        rw [Measure.real, Measure.real,
          Measure.map_apply_of_aemeasurable (hY.prodMk hZ) (measurableSet_singleton _)]
        congr 2; ext ω; simp [Prod.ext_iff]
      rw [hpre, hsnd, snd_real_singleton_eq_sum]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [Measure.real, Measure.real,
        Measure.map_apply_of_aemeasurable (hX.prodMk (hY.prodMk hZ)) (measurableSet_singleton _),
        Measure.map_apply_of_aemeasurable ((hX.prodMk hY).prodMk hZ) (measurableSet_singleton _)]
      congr 2; ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]; tauto
    rw [hZ_eq, hXYZ_eq, hXZ_eq, hYZ_eq]
  rw [condTEntropyRV_prod_right_fiber c hX hY hZ, condTEntropyRV_given_snd_fiber c hX hY hZ,
    sub_left_inj, Finset.sum_eq_sum_iff_of_le fun w _ ↦ by
      split_ifs with hw
      · exact le_rfl
      · exact mul_le_mul_of_nonneg_left
          (add_le_add (condTEntropy_le_tEntropyMeasure_fst hc _) le_rfl) measureReal_nonneg]
  constructor
  · intro h x y w
    rw [hId x y w]
    by_cases hw : μ.snd {w} = 0
    · have hw0 : μ.snd.real {w} = 0 := by simp [Measure.real, hw]
      simp [hw0, singleton_eq_zero_of_snd_real hw0]
    · have hw_ne : μ.snd.real {w} ≠ 0 := (ENNReal.toReal_pos hw (measure_ne_top _ _)).ne'
      have hw_eq := h w (Finset.mem_univ w)
      rw [dite_eq_right hw, dite_eq_right hw] at hw_eq
      have hcond_eq : condTEntropy c (fiberJointPMF μ w hw).toMeasure =
          tEntropyMeasure c (fiberJointPMF μ w hw).toMeasure.fst := by
        have := mul_left_cancel₀ hw_ne hw_eq
        linarith
      have hprod := (condTEntropy_eq_tEntropyMeasure_fst_iff hc _).mp hcond_eq
      let q := (fiberJointPMF μ w hw).toMeasure
      have hq := congrArg (fun m : Measure (α × β) ↦ m.real {(x, y)}) hprod
      rw [prod_real_singleton, fst_real_singleton_eq_sum, snd_real_singleton_eq_sum] at hq
      simp_rw [fiberJointPMF_real_apply μ w hw, ← Finset.sum_div] at hq
      have h1 : μ.real {((x, y), w)} / μ.snd.real {w} * (μ.snd.real {w} * μ.snd.real {w}) =
          (∑ y' : β, μ.real {((x, y'), w)}) / μ.snd.real {w} *
            ((∑ x' : α, μ.real {((x', y), w)}) / μ.snd.real {w}) *
            (μ.snd.real {w} * μ.snd.real {w}) := by rw [hq]
      field_simp [hw_ne] at h1
      linarith
  · intro h w _
    split_ifs with hw
    · rfl
    · have hw_ne : μ.snd.real {w} ≠ 0 := (ENNReal.toReal_pos hw (measure_ne_top _ _)).ne'
      let q := (fiberJointPMF μ w hw).toMeasure
      have hprod : q = q.fst.prod q.snd := measure_eq_of_singleton fun ⟨x, y⟩ ↦ by
        refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top q _)
          (measure_ne_top (q.fst.prod q.snd) _)).mp ?_
        change q.real {(x, y)} = (q.fst.prod q.snd).real {(x, y)}
        rw [prod_real_singleton, fst_real_singleton_eq_sum, snd_real_singleton_eq_sum]
        dsimp only [q]
        simp_rw [fiberJointPMF_real_apply μ w hw, ← Finset.sum_div]
        have heq := (hId x y w).mp (h x y w)
        field_simp [hw_ne]
        linarith
      have hcond := (condTEntropy_eq_tEntropyMeasure_fst_iff hc q).mpr hprod
      rw [hcond]

end StrongSubadditivityRemark

section Property10

variable {Ω α β : Type*}

private lemma tEntropyMeasure_fst_le [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {c : ℝ} (hc : 0 ≤ c) (ρ : Measure (α × β)) [IsFiniteMeasure ρ] :
    tEntropyMeasure c ρ.fst ≤ tEntropyMeasure c ρ := by
  rw [tEntropyMeasure_def, tEntropyMeasure_def, tEntropy_def, tEntropy_def, Fintype.sum_prod_type]
  refine sub_le_sub_right (Finset.sum_le_sum fun x _ ↦ ?_) _
  conv_lhs =>
    arg 1
    rw [fst_real_singleton_eq_sum ρ x]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rcases (measureReal_nonneg (μ := ρ) (s := {(x, y)})).eq_or_lt with h0 | hpos
  · simp [← h0]
  · refine mul_le_mul_of_nonneg_left (Real.arctan_mono ?_) hpos.le
    have hpow : ρ.real {(x, y)} ^ c ≤ ρ.fst.real {x} ^ c :=
      Real.rpow_le_rpow hpos.le (singleton_le_fst_real ρ x y) hc
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hpos c) hpow

private lemma tEntropyMeasure_snd_le [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {c : ℝ} (hc : 0 ≤ c) (ρ : Measure (α × β)) [IsFiniteMeasure ρ] :
    tEntropyMeasure c ρ.snd ≤ tEntropyMeasure c ρ := by
  rw [← tEntropyMeasure_map_equiv MeasurableEquiv.prodComm c ρ,
    show ρ.snd = (ρ.map MeasurableEquiv.prodComm).fst from Measure.fst_map_swap.symm]
  exact tEntropyMeasure_fst_le hc _

/-- **Property 10** (``, `main.tex:479-482`), left marginal bound:
$H_c(X) \le H_c(X, Y)$ for `c ≥ 0`. -/
theorem tEntropyRV_le_jointTEntropyRV_left [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsFiniteMeasure P] {c : ℝ} (hc : 0 ≤ c)
    {X : Ω → α} {Y : Ω → β} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    tEntropyRV c X P ≤ jointTEntropyRV c X Y P := by
  rw [jointTEntropyRV_def, tEntropyRV_def, tEntropyRV_def, ← Measure.fst_map_prodMk₀ hX hY]
  exact tEntropyMeasure_fst_le hc _

/-- **Property 10** (``, `main.tex:479-482`), right marginal bound:
$H_c(Y) \le H_c(X, Y)$ for `c ≥ 0`. -/
theorem tEntropyRV_le_jointTEntropyRV_right [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsFiniteMeasure P] {c : ℝ} (hc : 0 ≤ c)
    {X : Ω → α} {Y : Ω → β} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    tEntropyRV c Y P ≤ jointTEntropyRV c X Y P := by
  rw [jointTEntropyRV_def, tEntropyRV_def, tEntropyRV_def, ← Measure.snd_map_prodMk₀ hX hY]
  exact tEntropyMeasure_snd_le hc _

/-- **Property 10** (``, `main.tex:479-482`):
$\max\{H_c(X), H_c(Y)\} \le H_c(X, Y)$ for `c ≥ 0`. -/
theorem max_tEntropyRV_le_jointTEntropyRV [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsFiniteMeasure P] {c : ℝ} (hc : 0 ≤ c)
    {X : Ω → α} {Y : Ω → β} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    max (tEntropyRV c X P) (tEntropyRV c Y P) ≤ jointTEntropyRV c X Y P :=
  max_le (tEntropyRV_le_jointTEntropyRV_left hc hX hY)
    (tEntropyRV_le_jointTEntropyRV_right hc hX hY)

/-- **Corollary to Property 10** (`main.tex:501-503`), coordinatewise form:
$H_c(U_i) \le H_c(U_0, \dots, U_{n-1})$ for every `i : Fin n` and `c ≥ 0`. -/
theorem tEntropyRV_le_pi_fin [MeasurableSpace Ω] {n : ℕ} {α : Fin n → Type*}
    [∀ k, Fintype (α k)] [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)]
    {P : Measure Ω} [IsFiniteMeasure P] {c : ℝ} (hc : 0 ≤ c)
    {U : ∀ k : Fin n, Ω → α k} (hU : ∀ k, AEMeasurable (U k) P) (i : Fin n) :
    tEntropyRV c (U i) P ≤ tEntropyRV c (fun ω (k : Fin n) ↦ U k ω) P := by
  classical
  let e : (∀ k : Fin n, α k) ≃ᵐ α i × ∀ j : {k : Fin n // k ≠ i}, α j.1 :=
    { toFun := fun f ↦ (f i, fun j ↦ f j.1)
      invFun := fun p k ↦ if h : k = i then h ▸ p.1 else p.2 ⟨k, h⟩
      left_inv := fun f ↦ funext fun k ↦ by
        by_cases h : k = i
        · subst h; simp
        · simp [h]
      right_inv := fun p ↦ Prod.ext (by simp) (funext fun j ↦ by simp [j.2])
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hpi : AEMeasurable (fun ω (k : Fin n) ↦ U k ω) P := AEMeasurable.of_eval hU
  have hrest : AEMeasurable (fun ω (j : {k : Fin n // k ≠ i}) ↦ U j.1 ω) P :=
    AEMeasurable.of_eval fun j ↦ hU j.1
  have heq : tEntropyRV c (fun ω (k : Fin n) ↦ U k ω) P =
      jointTEntropyRV c (U i) (fun ω (j : {k : Fin n // k ≠ i}) ↦ U j.1 ω) P := by
    rw [jointTEntropyRV_def]
    exact (tEntropyRV_comp_equiv e c hpi).symm
  rw [heq]
  exact tEntropyRV_le_jointTEntropyRV_left hc (hU i) hrest

/-- **Corollary to Property 10** (`main.tex:501-503`):
$\max_{0 \le i < n} H_c(U_i) \le H_c(U_0, \dots, U_{n-1})$ for nonempty `Fin n` and `c ≥ 0`. -/
theorem sup'_tEntropyRV_le_pi_fin [MeasurableSpace Ω] {n : ℕ} [Nonempty (Fin n)]
    {α : Fin n → Type*} [∀ k, Fintype (α k)] [∀ k, MeasurableSpace (α k)]
    [∀ k, MeasurableSingletonClass (α k)]
    {P : Measure Ω} [IsFiniteMeasure P] {c : ℝ} (hc : 0 ≤ c)
    {U : ∀ k : Fin n, Ω → α k} (hU : ∀ k, AEMeasurable (U k) P) :
    Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦ tEntropyRV c (U k) P) ≤
      tEntropyRV c (fun ω (k : Fin n) ↦ U k ω) P :=
  Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ tEntropyRV_le_pi_fin hc hU i

end Property10

section Property11

variable {Ω α β : Type*}

private lemma arctan_add_arctan_le_pi_div_four_add_arctan_mul {s t : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht1 : t ≤ 1) :
    Real.arctan s + Real.arctan t ≤ Real.pi / 4 + Real.arctan (s * t) := by
  let g : ℝ → ℝ := fun u ↦ Real.pi / 4 + Real.arctan (u * t) - Real.arctan u - Real.arctan t
  have hg_cont : Continuous g := by fun_prop
  have hg_deriv : ∀ u : ℝ,
      HasDerivAt g (t / (1 + (u * t) ^ 2) - 1 / (1 + u ^ 2)) u := fun u ↦ by
    have hmul : HasDerivAt (fun x : ℝ ↦ x * t) t u := by
      simpa using (hasDerivAt_id u).mul_const t
    exact (((hasDerivAt_const u (Real.pi / 4)).fun_add hmul.arctan).fun_sub
      (Real.hasDerivAt_arctan u)).sub_const (Real.arctan t) |>.congr_deriv (by ring)
  have hanti : AntitoneOn g (Set.Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hg_cont.continuousOn
      (fun u _ ↦ (hg_deriv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [interior_Icc, Set.mem_Ioo] at hu
    rw [(hg_deriv u).deriv, sub_nonpos, div_le_div_iff₀ (by positivity) (by positivity)]
    have hut : u ^ 2 * t ≤ 1 := by
      have hsq : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      nlinarith [sq_nonneg u, ht1]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hut)]
  have hle := hanti ⟨hs0, hs1⟩ ⟨zero_le_one, le_rfl⟩ hs1
  have hg1 : g 1 = 0 := by dsimp [g]; rw [one_mul, Real.arctan_one]; ring
  rw [hg1] at hle
  dsimp [g] at hle
  linarith

/-- **Property 11** (``, `main.tex:509-512`), subadditivity with conditional
$t$-entropy: $H_c(X, Y) \le H_c(X) + H_c(Y \mid X)$ for `c ≥ 0`. -/
theorem jointTEntropyRV_le_add_condTEntropyRV [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P] {c : ℝ} (hc : 0 ≤ c)
    {X : Ω → α} {Y : Ω → β} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    jointTEntropyRV c X Y P ≤ tEntropyRV c X P + condTEntropyRV c Y X P := by
  set ρ := P.map fun ω ↦ (X ω, Y ω)
  have hfst : ρ.fst = P.map X := Measure.fst_map_prodMk₀ hX hY
  have hswap_snd : (P.map fun ω ↦ (Y ω, X ω)).snd = ρ.fst := by
    rw [Measure.snd_map_prodMk₀ hY hX, hfst]
  have hswap_sing : ∀ x y, (P.map fun ω ↦ (Y ω, X ω)).real {(y, x)} = ρ.real {(x, y)} := by
    intro x y
    rw [Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable (hY.prodMk hX) (measurableSet_singleton _),
      Measure.map_apply_of_aemeasurable (hX.prodMk hY) (measurableSet_singleton _)]
    congr 2; ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]; tauto
  rw [jointTEntropyRV_def, tEntropyRV_def, tEntropyRV_def, tEntropyMeasure_def,
    tEntropyMeasure_def, tEntropy_def, tEntropy_def, condTEntropyRV_def, condTEntropy_def,
    hswap_snd, ← hfst, Fintype.sum_prod_type]
  simp_rw [hswap_sing]
  have hpi : Real.pi / 4 = ∑ x : α, ∑ y : β, ρ.real {(x, y)} * (Real.pi / 4) := by
    simp_rw [← Finset.sum_mul]
    rw [← Fintype.sum_prod_type (f := fun p : α × β ↦ ρ.real {p}),
      sum_measureReal_singleton_eq_one ρ, one_mul]
  have hfst_sum : ∑ x : α, ρ.fst.real {x} * Real.arctan (1 / ρ.fst.real {x} ^ c) =
      ∑ x : α, ∑ y : β, ρ.real {(x, y)} * Real.arctan (1 / ρ.fst.real {x} ^ c) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [fst_real_singleton_eq_sum ρ x, Finset.sum_mul]
  have hterm : ∀ x y,
      ρ.real {(x, y)} * Real.arctan (1 / ρ.real {(x, y)} ^ c) +
        ρ.real {(x, y)} * (Real.pi / 4) ≤
      ρ.real {(x, y)} * Real.arctan (1 / ρ.fst.real {x} ^ c) +
        ρ.real {(x, y)} * Real.arctan (1 / (ρ.real {(x, y)} / ρ.fst.real {x}) ^ c) := by
    intro x y
    rcases (measureReal_nonneg (μ := ρ) (s := {(x, y)})).eq_or_lt with h0 | hxy_pos
    · simp [← h0]
    · have hle : ρ.real {(x, y)} ≤ ρ.fst.real {x} := singleton_le_fst_real ρ x y
      have hx_pos : 0 < ρ.fst.real {x} := lt_of_lt_of_le hxy_pos hle
      have hx_le1 : ρ.fst.real {x} ≤ 1 := by
        simpa only [probReal_univ] using measureReal_mono (μ := ρ.fst) (Set.subset_univ {x})
      set q : ℝ := ρ.real {(x, y)} / ρ.fst.real {x}
      have hq_pos : 0 < q := div_pos hxy_pos hx_pos
      have hq_le1 : q ≤ 1 := (div_le_one hx_pos).mpr hle
      set s : ℝ := ρ.fst.real {x} ^ c
      set t : ℝ := q ^ c
      have hs_pos : 0 < s := Real.rpow_pos_of_pos hx_pos c
      have hs_le1 : s ≤ 1 := Real.rpow_le_one hx_pos.le hx_le1 hc
      have ht_pos : 0 < t := Real.rpow_pos_of_pos hq_pos c
      have ht_le1 : t ≤ 1 := Real.rpow_le_one hq_pos.le hq_le1 hc
      have hprod_eq : ρ.real {(x, y)} ^ c = s * t := by
        have hmul : ρ.real {(x, y)} = ρ.fst.real {x} * q := by
          dsimp [q]; rw [mul_div_cancel₀ _ hx_pos.ne']
        rw [hmul, Real.mul_rpow hx_pos.le hq_pos.le]
      have harc_st := arctan_add_arctan_le_pi_div_four_add_arctan_mul
        hs_pos.le hs_le1 ht_le1
      have h1 : Real.arctan (1 / ρ.real {(x, y)} ^ c) = Real.pi / 2 - Real.arctan (s * t) := by
        rw [hprod_eq, one_div, Real.arctan_inv_of_pos (mul_pos hs_pos ht_pos)]
      have h2 : Real.arctan (1 / ρ.fst.real {x} ^ c) = Real.pi / 2 - Real.arctan s := by
        rw [one_div, Real.arctan_inv_of_pos hs_pos]
      have h3 : Real.arctan (1 / q ^ c) = Real.pi / 2 - Real.arctan t := by
        rw [one_div, Real.arctan_inv_of_pos ht_pos]
      have harc_ineq : Real.arctan (1 / ρ.real {(x, y)} ^ c) + Real.pi / 4 ≤
          Real.arctan (1 / ρ.fst.real {x} ^ c) + Real.arctan (1 / q ^ c) := by
        linarith
      nlinarith [mul_le_mul_of_nonneg_left harc_ineq hxy_pos.le]
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦
    Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦ hterm x y
  simp_rw [Finset.sum_add_distrib] at hsum
  linarith [hpi, hfst_sum]

private def finSnocMeasurableEquiv (m : ℕ) (α : Fin (m + 1) → Type*)
    [∀ k, Finite (α k)] [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)] :
    (∀ k : Fin (m + 1), α k) ≃ᵐ (∀ j : Fin m, α j.castSucc) × α (Fin.last m) where
  toFun f := (fun j ↦ f j.castSucc, f (Fin.last m))
  invFun p := Fin.snoc p.1 p.2
  left_inv f := funext (Fin.lastCases (Fin.snoc_last _ _) fun j ↦ Fin.snoc_castSucc _ _ j)
  right_inv p := Prod.ext (funext fun j ↦ by simp [Fin.snoc_castSucc]) (by simp [Fin.snoc_last])
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

/-- **Corollary to Property 11** (`main.tex:540-542`, chain-rule inequality):
$H_c(U_0, \dots, U_{n-1}) \le \sum_{k=0}^{n-1} H_c(U_k \mid U_0, \dots, U_{k-1})$ for `c ≥ 0`. -/
theorem tEntropyRV_pi_fin_le_sum_condTEntropyRV [MeasurableSpace Ω] {n : ℕ} {α : Fin n → Type*}
    [∀ k, Fintype (α k)] [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)]
    {P : Measure Ω} [IsProbabilityMeasure P] {c : ℝ} (hc : 0 ≤ c)
    {U : ∀ k : Fin n, Ω → α k} (hU : ∀ k, AEMeasurable (U k) P) :
    tEntropyRV c (fun ω (k : Fin n) ↦ U k ω) P ≤
      ∑ k : Fin n,
        condTEntropyRV c (U k) (fun ω (j : Fin k.val) ↦ U ⟨j.val, j.isLt.trans k.isLt⟩ ω) P := by
  induction n with
  | zero =>
    have : Unique (∀ k : Fin 0, α k) := inferInstance
    rw [Finset.univ_eq_empty, Finset.sum_empty, tEntropyRV_def, tEntropyMeasure_def, tEntropy_def,
      Finset.univ_unique, Finset.sum_singleton,
      show ({default} : Set (∀ k : Fin 0, α k)) = Set.univ by ext x; simp [Unique.eq_default x],
      probReal_univ]
    simp [Real.arctan_one]
  | succ m ih =>
    have hpi : AEMeasurable (fun ω (k : Fin (m + 1)) ↦ U k ω) P := AEMeasurable.of_eval hU
    have hprefix : AEMeasurable (fun ω (j : Fin m) ↦ U j.castSucc ω) P :=
      AEMeasurable.of_eval fun j ↦ hU j.castSucc
    have heq : tEntropyRV c (fun ω (k : Fin (m + 1)) ↦ U k ω) P =
        jointTEntropyRV c (fun ω (j : Fin m) ↦ U j.castSucc ω) (U (Fin.last m)) P := by
      rw [jointTEntropyRV_def]
      exact (tEntropyRV_comp_equiv (finSnocMeasurableEquiv m α) c hpi).symm
    rw [heq, Fin.sum_univ_castSucc]
    have hstep := jointTEntropyRV_le_add_condTEntropyRV hc hprefix (hU (Fin.last m))
    have hih : tEntropyRV c (fun ω (j : Fin m) ↦ U j.castSucc ω) P ≤
        ∑ k : Fin m, condTEntropyRV c (U k.castSucc)
          (fun ω (j : Fin k.castSucc.val) ↦
            U ⟨j.val, j.isLt.trans k.castSucc.isLt⟩ ω) P :=
      ih fun j ↦ hU j.castSucc
    have hlast : condTEntropyRV c (U (Fin.last m)) (fun ω (j : Fin m) ↦ U j.castSucc ω) P =
        condTEntropyRV c (U (Fin.last m))
          (fun ω (j : Fin (Fin.last m).val) ↦
            U ⟨j.val, j.isLt.trans (Fin.last m).isLt⟩ ω) P := rfl
    linarith [hstep, hih, hlast]

/-- Counterexample witness for the source proof step `main.tex:524`:
at `p = 1 / 2` and `c = 1`, `1 / p ^ c = 2 > 1`, so $\tan^{-1}(1 / p^c) + \tan^{-1}(1) > \pi / 2$
whereas $\tan^{-1}((1 / p^c + 1) / (1 - 1 / p^c)) < 0$ (the two expressions differ by $\pi$). -/
theorem subadditivity_arctan_step_counterexample :
    let p : ℝ := 1 / 2
    let c : ℝ := 1
    Real.pi / 2 < Real.arctan (1 / p ^ c) + Real.arctan 1 ∧
      Real.arctan ((1 / p ^ c + 1) / (1 - 1 / p ^ c)) < 0 ∧
      Real.arctan (1 / p ^ c) + Real.arctan 1 ≠
        Real.arctan ((1 / p ^ c + 1) / (1 - 1 / p ^ c)) := by
  dsimp only
  have h1 : Real.pi / 2 < Real.arctan (1 / (1 / 2 : ℝ) ^ (1 : ℝ)) + Real.arctan 1 := by
    have hlt : Real.arctan 1 < Real.arctan 2 := Real.arctan_strictMono (by norm_num)
    rw [Real.arctan_one] at hlt
    rw [Real.rpow_one, one_div_one_div, Real.arctan_one]
    linarith
  have h2 : Real.arctan ((1 / (1 / 2 : ℝ) ^ (1 : ℝ) + 1) /
      (1 - 1 / (1 / 2 : ℝ) ^ (1 : ℝ))) < 0 := by
    rw [Real.rpow_one, one_div_one_div]
    norm_num
  exact ⟨h1, h2, ne_of_gt (lt_trans h2 (lt_trans Real.pi_div_two_pos h1))⟩

end Property11

section Property12

variable {Ω α β : Type*}

/-- **Property 12** (``, `main.tex:547-550`), subadditivity of joint $t$-entropy:
$H_c(X, Y) \le H_c(X) + H_c(Y)$ for `c ≥ 0`. -/
theorem jointTEntropyRV_le_add [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P] {c : ℝ} (hc : 0 ≤ c)
    {X : Ω → α} {Y : Ω → β} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    jointTEntropyRV c X Y P ≤ tEntropyRV c X P + tEntropyRV c Y P := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [jointTEntropyRV_def, tEntropyRV_def, tEntropyRV_def, tEntropyRV_def,
      tEntropyMeasure_zero_param, tEntropyMeasure_zero_param, tEntropyMeasure_zero_param]
    norm_num
  · linarith [jointTEntropyRV_le_add_condTEntropyRV hc_pos.le hX hY,
      condTEntropyRV_le_tEntropyRV hc_pos hY hX]

/-- **Corollary to Property 12** (`main.tex:556-558`), $n$-variable subadditivity:
$H_c(U_0, \dots, U_{n-1}) \le \sum_{k=0}^{n-1} H_c(U_k)$ for `c ≥ 0`. -/
theorem tEntropyRV_pi_fin_le_sum [MeasurableSpace Ω] {n : ℕ} {α : Fin n → Type*}
    [∀ k, Fintype (α k)] [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)]
    {P : Measure Ω} [IsProbabilityMeasure P] {c : ℝ} (hc : 0 ≤ c)
    {U : ∀ k : Fin n, Ω → α k} (hU : ∀ k, AEMeasurable (U k) P) :
    tEntropyRV c (fun ω (k : Fin n) ↦ U k ω) P ≤ ∑ k : Fin n, tEntropyRV c (U k) P := by
  induction n with
  | zero =>
    have : Unique (∀ k : Fin 0, α k) := inferInstance
    rw [Finset.univ_eq_empty, Finset.sum_empty, tEntropyRV_def, tEntropyMeasure_def, tEntropy_def,
      Finset.univ_unique, Finset.sum_singleton,
      show ({default} : Set (∀ k : Fin 0, α k)) = Set.univ by ext x; simp [Unique.eq_default x],
      probReal_univ]
    simp [Real.arctan_one]
  | succ m ih =>
    have hpi : AEMeasurable (fun ω (k : Fin (m + 1)) ↦ U k ω) P := AEMeasurable.of_eval hU
    have hprefix : AEMeasurable (fun ω (j : Fin m) ↦ U j.castSucc ω) P :=
      AEMeasurable.of_eval fun j ↦ hU j.castSucc
    have heq : tEntropyRV c (fun ω (k : Fin (m + 1)) ↦ U k ω) P =
        jointTEntropyRV c (fun ω (j : Fin m) ↦ U j.castSucc ω) (U (Fin.last m)) P := by
      rw [jointTEntropyRV_def]
      exact (tEntropyRV_comp_equiv (finSnocMeasurableEquiv m α) c hpi).symm
    rw [heq, Fin.sum_univ_castSucc]
    linarith [jointTEntropyRV_le_add hc hprefix (hU (Fin.last m)), ih fun j ↦ hU j.castSucc]

end Property12

end Papers.arxiv_2105_00316
