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
public import Papers.arxiv_2105_00316.Convexity
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Fundamental Properties of Discrete $t$-Entropy

Formalization of Properties 1–8 and Property 14, the Bernoulli `Example` extrema, and the
connections to Rényi's postulates from Saptarshi Chakraborty, Debolina Paul, and Swagatam Das,
*"t-Entropy: A New Measure of Uncertainty with Some Applications"* (`arXiv:2105.00316v2`).

## Source correspondence

- `main.tex:308-321` (``, Property 1): `tEntropy_nonneg`, `tEntropy_eq_zero_iff`,
  `pmfTEntropy_nonneg`, `pmfTEntropy_eq_zero_iff`, `tEntropyMeasure_nonneg`, `tEntropyRV_nonneg`.
- `main.tex:324-329` (Property 2): `continuousOn_tEntropy_nonneg`, `continuousOn_tEntropy`,
  `continuousOn_tEntropy_isProbDist`, `continuous_tEntropy_isProbDist`.
- `main.tex:332-343` (``, Property 3): `tEntropy_comp_equiv`, `tEntropy_perm`,
  `pmfTEntropy_map_equiv`.
- `main.tex:347-353` (``, Property 4): `tEntropy_lt_pi_div_four`,
  `tEntropy_le_pi_div_four`, and `PMF` / `Measure` / random-variable / Bernoulli bounds.
- `main.tex:357-363` (``, Property 5): `strictConcaveOn_tEntropy`, `concaveOn_tEntropy`,
  `strictConcaveOn_tEntropy_isProbDist`, `strictConcaveOn_bernoulliTEntropy`.
- `main.tex:366-415` (``, ``, Properties 6–7) and `main.tex:290-293`
  (`Example`): `tEntropy_uniform`, `tEntropy_le_uniform`, `tEntropy_eq_uniform_iff`,
  `eq_uniform_of_tEntropyTermDeriv_const`, `tEntropy_uniform_strictMono`,
  `bernoulliTEntropy_le_half`, `bernoulliTEntropy_eq_half_iff`, `bernoulliTEntropy_eq_zero_iff`.
- `main.tex:419-432` (``, Property 8) and `main.tex:570-581` (Property 14):
  `tEntropy_fin_snoc_zero`, `tEntropy_option_none`, `tEntropy_sum_elim_ge_weighted_avg`,
  `tEntropy_fin_append_ge_weighted_avg`.
- `main.tex:599-600` (Rényi's postulates): Postulates 1–3 correspond to Properties 3, 2, 6, and
  Property 14 is a relaxed version of Postulate 5.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2105_00316

section Nonnegativity

variable {X Ω α : Type*}

private lemma tEntropy_term_ge_mul_pi_div_four {x c : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hc : 0 ≤ c) :
    x * (Real.pi / 4) ≤ x * Real.arctan (1 / x ^ c) := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp
  · refine mul_le_mul_of_nonneg_left ?_ hx_pos.le
    have hpow_pos : 0 < x ^ c := Real.rpow_pos_of_pos hx_pos c
    have hone_le : 1 ≤ 1 / x ^ c := (one_le_div hpow_pos).mpr (Real.rpow_le_one hx_pos.le hx1 hc)
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono.monotone hone_le

/-- At parameter `c = 0`, `tEntropy 0 p` vanishes for every probability distribution `p`. -/
theorem tEntropy_zero_eq_zero [Fintype X] {p : X → ℝ} (hp : IsProbDist p) :
    tEntropy 0 p = 0 := by
  rw [tEntropy_def]
  have hsum : (∑ x : X, p x * Real.arctan (1 / p x ^ (0 : ℝ))) = Real.pi / 4 := by
    calc (∑ x : X, p x * Real.arctan (1 / p x ^ (0 : ℝ)))
        = ∑ x : X, p x * (Real.pi / 4) :=
          Finset.sum_congr rfl fun x _ ↦ by simp [Real.arctan_one]
      _ = (∑ x : X, p x) * (Real.pi / 4) := (Finset.sum_mul ..).symm
      _ = Real.pi / 4 := by rw [hp.sum_eq_one, one_mul]
  linarith

/-- **Property 1** (``, `main.tex:308-311`): for `c ≥ 0` and any probability
distribution `p`, `0 ≤ tEntropy c p`. -/
theorem tEntropy_nonneg [Fintype X] {c : ℝ} (hc : 0 ≤ c) {p : X → ℝ} (hp : IsProbDist p) :
    0 ≤ tEntropy c p := by
  rw [tEntropy_def]
  have hle : Real.pi / 4 ≤ ∑ x : X, p x * Real.arctan (1 / p x ^ c) := by
    calc Real.pi / 4
        = (∑ x : X, p x) * (Real.pi / 4) := by rw [hp.sum_eq_one, one_mul]
      _ = ∑ x : X, p x * (Real.pi / 4) := Finset.sum_mul ..
      _ ≤ ∑ x : X, p x * Real.arctan (1 / p x ^ c) :=
          Finset.sum_le_sum fun x _ ↦
            tEntropy_term_ge_mul_pi_div_four (hp.nonneg x) (hp.le_one x) hc
  linarith

/-- Equality characterization in **Property 1** (``): for `c > 0`, `tEntropy c p = 0`
if and only if `p` is a Dirac point-mass distribution `Pi.single a 1`. -/
theorem tEntropy_eq_zero_iff [Fintype X] [DecidableEq X] {c : ℝ} (hc : 0 < c) {p : X → ℝ}
    (hp : IsProbDist p) :
    tEntropy c p = 0 ↔ ∃ a : X, p = Pi.single a 1 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ tEntropy_pi_single c a⟩
  rw [tEntropy_def] at h0
  have hsub_nonneg : ∀ x : X, 0 ≤ p x * Real.arctan (1 / p x ^ c) - p x * (Real.pi / 4) :=
    fun x ↦ sub_nonneg.mpr (tEntropy_term_ge_mul_pi_div_four (hp.nonneg x) (hp.le_one x) hc.le)
  have hsum_zero : ∑ x : X, (p x * Real.arctan (1 / p x ^ c) - p x * (Real.pi / 4)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul]
    exact h0
  have hterm_zero :
      ∀ x ∈ Finset.univ, p x * Real.arctan (1 / p x ^ c) - p x * (Real.pi / 4) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hsub_nonneg x).mp hsum_zero
  obtain ⟨a, ha_pos⟩ := hp.exists_pos
  have h_zero_or_one : ∀ x : X, p x = 0 ∨ p x = 1 := by
    intro x
    rcases (hp.nonneg x).eq_or_lt with hx0 | hx_pos
    · exact Or.inl hx0.symm
    · right
      have hmul : p x * Real.arctan (1 / p x ^ c) = p x * (Real.pi / 4) :=
        sub_eq_zero.mp (hterm_zero x (Finset.mem_univ x))
      have harc : Real.arctan (1 / p x ^ c) = Real.arctan 1 := by
        rw [Real.arctan_one]
        exact mul_left_cancel₀ hx_pos.ne' hmul
      have hpow : p x ^ c = 1 := by
        have hdiv := Real.arctan_strictMono.injective harc
        rwa [one_div, inv_eq_one] at hdiv
      by_contra hne1
      have hpow_lt := Real.rpow_lt_one (hp.nonneg x) (lt_of_le_of_ne (hp.le_one x) hne1) hc
      linarith
  have ha1 : p a = 1 := (h_zero_or_one a).resolve_left ha_pos.ne'
  refine ⟨a, funext fun x ↦ ?_⟩
  rcases eq_or_ne x a with rfl | hxa
  · simp [ha1]
  · rw [Pi.single_eq_of_ne hxa]
    refine (h_zero_or_one x).elim id fun hx1 ↦ False.elim ?_
    have hle := Finset.add_le_sum (fun y _ ↦ hp.nonneg y)
      (Finset.mem_univ a) (Finset.mem_univ x) hxa.symm
    linarith [hp.sum_eq_one]

/-- **Property 1** for `PMF`: for `c ≥ 0` and any `p : PMF X`, `0 ≤ pmfTEntropy c p`. -/
theorem pmfTEntropy_nonneg [Fintype X] {c : ℝ} (hc : 0 ≤ c) (p : PMF X) :
    0 ≤ pmfTEntropy c p := by
  rw [pmfTEntropy_def]; exact tEntropy_nonneg hc p.isProbDist_toProbDist

/-- Equality characterization in **Property 1** for `PMF`: for `c > 0`, `pmfTEntropy c p = 0`
if and only if `p = PMF.pure a` for some `a : X`. -/
theorem pmfTEntropy_eq_zero_iff [Fintype X] {c : ℝ} (hc : 0 < c) (p : PMF X) :
    pmfTEntropy c p = 0 ↔ ∃ a : X, p = PMF.pure a := by
  classical
  rw [pmfTEntropy_def, tEntropy_eq_zero_iff hc p.isProbDist_toProbDist]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, PMF.ext fun x ↦ ?_⟩
    have htoReal : (p x).toReal = (PMF.pure a x).toReal := by
      have hx := congrFun ha x
      rw [PMF.toProbDist_apply] at hx
      rw [hx, PMF.pure_apply]
      rcases eq_or_ne x a with rfl | hxa
      · simp
      · simp [hxa]
    exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top x) ((PMF.pure a).apply_ne_top x)).mp
      htoReal
  · rintro ⟨a, rfl⟩
    refine ⟨a, funext fun x ↦ ?_⟩
    rw [PMF.toProbDist_apply, PMF.pure_apply]
    rcases eq_or_ne x a with rfl | hxa
    · simp
    · simp [hxa]

/-- **Property 1** for probability measures on finite measurable singleton spaces. -/
theorem tEntropyMeasure_nonneg [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {c : ℝ} (hc : 0 ≤ c) (μ : Measure X) [IsProbabilityMeasure μ] :
    0 ≤ tEntropyMeasure c μ := by
  rw [tEntropyMeasure_def]; exact tEntropy_nonneg hc (isProbDist_measureReal μ)

/-- **Property 1** for finite-valued random variables. -/
theorem tEntropyRV_nonneg [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {c : ℝ} (hc : 0 ≤ c) {X : Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) :
    0 ≤ tEntropyRV c X P := by
  rw [tEntropyRV_def]
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  exact tEntropyMeasure_nonneg hc (P.map X)

/-- Equality between `bernoulliTEntropy c p` and `tEntropy c (binaryPrior p)`. -/
theorem bernoulliTEntropy_eq_tEntropy_binaryPrior (c p : ℝ) :
    bernoulliTEntropy c p = tEntropy c (binaryPrior p) := by
  rw [bernoulliTEntropy_def, tEntropy_def, Fin.sum_univ_two, binaryPrior_zero, binaryPrior_one]

/-- **Property 1** for binary (Bernoulli) $t$-entropy (`0 ≤ bernoulliTEntropy c p` on `[0, 1]`). -/
theorem bernoulliTEntropy_nonneg {c p : ℝ} (hc : 0 ≤ c) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ bernoulliTEntropy c p := by
  rw [bernoulliTEntropy_eq_tEntropy_binaryPrior]
  exact tEntropy_nonneg hc (isProbDist_binaryPrior hp0 hp1)

/-- Minimum characterization in the Bernoulli `Example` (`main.tex:292`): for `c > 0` and
`p ∈ [0, 1]`, `bernoulliTEntropy c p = 0` if and only if `p = 0` or `p = 1`. -/
theorem bernoulliTEntropy_eq_zero_iff {c p : ℝ} (hc : 0 < c) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliTEntropy c p = 0 ↔ p = 0 ∨ p = 1 := by
  rw [bernoulliTEntropy_eq_tEntropy_binaryPrior, tEntropy_eq_zero_iff hc
    (isProbDist_binaryPrior hp0 hp1)]
  constructor
  · rintro ⟨a, ha⟩; fin_cases a
    · exact Or.inr (by simpa [binaryPrior_zero] using congrFun ha 0)
    · exact Or.inl (by simpa [binaryPrior_zero] using congrFun ha 0)
  · rintro (rfl | rfl)
    · exact ⟨1, funext fun i ↦ by fin_cases i <;> simp [binaryPrior_zero, binaryPrior_one]⟩
    · exact ⟨0, funext fun i ↦ by fin_cases i <;> simp [binaryPrior_zero, binaryPrior_one]⟩

end Nonnegativity

section Continuity

variable {X : Type*}

private lemma continuousOn_tEntropy_term (c : ℝ) :
    ContinuousOn (fun x : ℝ ↦ x * Real.arctan (1 / x ^ c)) (Set.Ici 0) := by
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · have h_eq : Set.EqOn (fun x : ℝ ↦ x * Real.arctan (1 / x ^ c))
        (fun x : ℝ ↦ x * Real.arctan (x ^ (-c))) (Set.Ici 0) := fun x hx ↦ by
      rcases (Set.mem_Ici.mp hx).eq_or_lt with rfl | hx_pos
      · simp
      · dsimp only; rw [one_div, ← Real.rpow_neg hx_pos.le]
    refine ContinuousOn.congr (continuousOn_id.mul ?_) h_eq
    exact Real.continuous_arctan.comp_continuousOn
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (neg_pos.mpr hc_neg).le)
  · have h_eq : Set.EqOn (fun x : ℝ ↦ x * Real.arctan (1 / x ^ (0 : ℝ)))
        (fun x : ℝ ↦ x * (Real.pi / 4)) (Set.Ici 0) := fun x _ ↦ by
      dsimp only; simp [Real.arctan_one]
    exact ContinuousOn.congr (continuousOn_id.mul continuousOn_const) h_eq
  · have h_eq : Set.EqOn (fun x : ℝ ↦ x * Real.arctan (1 / x ^ c))
        (fun x : ℝ ↦ x * (Real.pi / 2 - Real.arctan (x ^ c))) (Set.Ici 0) := fun x hx ↦ by
      rcases (Set.mem_Ici.mp hx).eq_or_lt with rfl | hx_pos
      · simp
      · dsimp only; rw [one_div, Real.arctan_inv_of_pos (Real.rpow_pos_of_pos hx_pos c)]
    refine ContinuousOn.congr (continuousOn_id.mul (continuousOn_const.sub ?_)) h_eq
    exact Real.continuous_arctan.comp_continuousOn
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hc_pos.le)

/-- **Property 2** (generalized to `[0, ∞)^X`, `main.tex:324-326`): for every `c : ℝ`,
`tEntropy c` is continuous on the nonnegative orthant `{p : X → ℝ | ∀ x, 0 ≤ p x}`. -/
theorem continuousOn_tEntropy_nonneg [Fintype X] (c : ℝ) :
    ContinuousOn (tEntropy c) (Set.pi Set.univ fun _ : X ↦ Set.Ici (0 : ℝ)) := by
  have hfun : tEntropy c = fun p : X → ℝ ↦
      (∑ x : X, p x * Real.arctan (1 / p x ^ c)) - Real.pi / 4 :=
    funext fun p ↦ tEntropy_def c p
  rw [hfun]
  refine ContinuousOn.sub (continuousOn_finsetSum Finset.univ fun x _ ↦ ?_) continuousOn_const
  exact (continuousOn_tEntropy_term c).comp (continuous_apply x).continuousOn
    fun p hp ↦ hp x (Set.mem_univ x)

/-- **Property 2** (`main.tex:324-326`): for every `c : ℝ`, `tEntropy c` is continuous on the
unit hypercube `[0, 1]^X`. -/
theorem continuousOn_tEntropy [Fintype X] (c : ℝ) :
    ContinuousOn (tEntropy c) (Set.pi Set.univ fun _ : X ↦ Set.Icc (0 : ℝ) 1) :=
  (continuousOn_tEntropy_nonneg c).mono (Set.pi_mono fun _ _ ↦ Set.Icc_subset_Ici_self)

/-- **Property 2** (`main.tex:324-326`) on the probability simplex `{p : X → ℝ | IsProbDist p}`. -/
theorem continuousOn_tEntropy_isProbDist [Fintype X] (c : ℝ) :
    ContinuousOn (tEntropy c) {p : X → ℝ | IsProbDist p} :=
  (continuousOn_tEntropy c).mono fun _ hp _ _ ↦ hp.mem_Icc _

/-- Subtype continuity form of **Property 2** on `{p : X → ℝ // IsProbDist p}`. -/
theorem continuous_tEntropy_isProbDist [Fintype X] (c : ℝ) :
    Continuous (fun p : {p : X → ℝ // IsProbDist p} ↦ tEntropy c p.1) :=
  (continuousOn_tEntropy_isProbDist c).comp_continuous continuous_subtype_val fun p ↦ p.2

/-- Continuity of `bernoulliTEntropy c` on `[0, 1]`. -/
theorem continuousOn_bernoulliTEntropy (c : ℝ) :
    ContinuousOn (bernoulliTEntropy c) (Set.Icc (0 : ℝ) 1) := by
  have hfun : bernoulliTEntropy c = fun p : ℝ ↦
      (p * Real.arctan (1 / p ^ c) + (1 - p) * Real.arctan (1 / (1 - p) ^ c)) - Real.pi / 4 :=
    funext fun p ↦ bernoulliTEntropy_def c p
  rw [hfun]
  refine ContinuousOn.sub (ContinuousOn.add
    ((continuousOn_tEntropy_term c).mono Set.Icc_subset_Ici_self)
    ((continuousOn_tEntropy_term c).comp (continuousOn_const.sub continuousOn_id)
      fun p hp ↦ sub_nonneg.mpr hp.2)) continuousOn_const

end Continuity

section Symmetry

variable {X Y : Type*}

/-- **Property 3** (``, `main.tex:332-335`, equivalence form): `tEntropy` is
invariant under reindexing the finite outcome space along any equivalence `e : X ≃ Y`. -/
theorem tEntropy_comp_equiv [Fintype X] [Fintype Y] (c : ℝ) (p : Y → ℝ) (e : X ≃ Y) :
    tEntropy c (p ∘ e) = tEntropy c p := by
  rw [tEntropy_def, tEntropy_def]
  congr 1
  exact Equiv.sum_comp e fun y ↦ p y * Real.arctan (1 / p y ^ c)

/-- **Property 3** (``, `main.tex:332-335`, permutation form): `tEntropy` is
invariant under any permutation `σ : Equiv.Perm X` of the outcomes. -/
theorem tEntropy_perm [Fintype X] (c : ℝ) (p : X → ℝ) (σ : Equiv.Perm X) :
    tEntropy c (p ∘ σ) = tEntropy c p :=
  tEntropy_comp_equiv c p σ

/-- **Property 3** for `PMF`: pushing a `PMF` forward along an equivalence `e : X ≃ Y`
preserves `pmfTEntropy`. -/
theorem pmfTEntropy_map_equiv [Fintype X] [Fintype Y] (c : ℝ) (p : PMF X) (e : X ≃ Y) :
    pmfTEntropy c (p.map e) = pmfTEntropy c p := by
  rw [pmfTEntropy_def, pmfTEntropy_def]
  have hcomp : (p.map e).toProbDist = p.toProbDist ∘ e.symm := by
    ext y
    rw [PMF.toProbDist_apply, Function.comp_apply, PMF.toProbDist_apply, PMF.map_apply]
    congr 1
    rw [tsum_eq_single (e.symm y)]
    · simp
    · intro x hx
      have hyx : y ≠ e x := fun h ↦ hx (by simp [h])
      simp [hyx]
  rw [hcomp]
  exact tEntropy_comp_equiv c p.toProbDist e.symm

end Symmetry

section Boundedness

variable {X Ω α : Type*}

/-- Strict **Property 4** (``, `main.tex:347-350`): for every `c : ℝ` and every
probability distribution `p`, `tEntropy c p < Real.pi / 4`. -/
theorem tEntropy_lt_pi_div_four [Fintype X] (c : ℝ) {p : X → ℝ} (hp : IsProbDist p) :
    tEntropy c p < Real.pi / 4 := by
  rw [tEntropy_def]
  obtain ⟨a, ha_pos⟩ := hp.exists_pos
  have hle : ∀ x ∈ (Finset.univ : Finset X),
      p x * Real.arctan (1 / p x ^ c) ≤ p x * (Real.pi / 2) := fun x _ ↦
    mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two _).le (hp.nonneg x)
  have hlt_a : p a * Real.arctan (1 / p a ^ c) < p a * (Real.pi / 2) :=
    mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two _) ha_pos
  have hsum_lt := Finset.sum_lt_sum hle ⟨a, Finset.mem_univ a, hlt_a⟩
  have hpi : (∑ x : X, p x * (Real.pi / 2)) = Real.pi / 2 := by
    rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]
  linarith

/-- **Property 4** (``, `main.tex:347-350`): for every `c : ℝ` and every probability
distribution `p`, `tEntropy c p ≤ Real.pi / 4`. -/
theorem tEntropy_le_pi_div_four [Fintype X] (c : ℝ) {p : X → ℝ} (hp : IsProbDist p) :
    tEntropy c p ≤ Real.pi / 4 :=
  (tEntropy_lt_pi_div_four c hp).le

/-- Strict **Property 4** for `PMF`. -/
theorem pmfTEntropy_lt_pi_div_four [Fintype X] (c : ℝ) (p : PMF X) :
    pmfTEntropy c p < Real.pi / 4 := by
  rw [pmfTEntropy_def]; exact tEntropy_lt_pi_div_four c p.isProbDist_toProbDist

/-- **Property 4** for `PMF`. -/
theorem pmfTEntropy_le_pi_div_four [Fintype X] (c : ℝ) (p : PMF X) :
    pmfTEntropy c p ≤ Real.pi / 4 :=
  (pmfTEntropy_lt_pi_div_four c p).le

/-- Strict **Property 4** for probability measures on finite measurable singleton spaces. -/
theorem tEntropyMeasure_lt_pi_div_four [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (c : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] :
    tEntropyMeasure c μ < Real.pi / 4 := by
  rw [tEntropyMeasure_def]; exact tEntropy_lt_pi_div_four c (isProbDist_measureReal μ)

/-- **Property 4** for probability measures on finite measurable singleton spaces. -/
theorem tEntropyMeasure_le_pi_div_four [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (c : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] :
    tEntropyMeasure c μ ≤ Real.pi / 4 :=
  (tEntropyMeasure_lt_pi_div_four c μ).le

/-- Strict **Property 4** for finite-valued random variables. -/
theorem tEntropyRV_lt_pi_div_four [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (c : ℝ) {X : Ω → α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) :
    tEntropyRV c X P < Real.pi / 4 := by
  rw [tEntropyRV_def]
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  exact tEntropyMeasure_lt_pi_div_four c (P.map X)

/-- **Property 4** for finite-valued random variables. -/
theorem tEntropyRV_le_pi_div_four [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (c : ℝ) {X : Ω → α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) :
    tEntropyRV c X P ≤ Real.pi / 4 :=
  (tEntropyRV_lt_pi_div_four c hX).le

/-- Strict **Property 4** for binary (Bernoulli) $t$-entropy on `[0, 1]`. -/
theorem bernoulliTEntropy_lt_pi_div_four (c : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliTEntropy c p < Real.pi / 4 := by
  rw [bernoulliTEntropy_eq_tEntropy_binaryPrior]
  exact tEntropy_lt_pi_div_four c (isProbDist_binaryPrior hp0 hp1)

/-- **Property 4** for binary (Bernoulli) $t$-entropy on `[0, 1]`. -/
theorem bernoulliTEntropy_le_pi_div_four (c : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliTEntropy c p ≤ Real.pi / 4 :=
  (bernoulliTEntropy_lt_pi_div_four c hp0 hp1).le

end Boundedness

section Concavity

variable {X : Type*}

/-- **Property 5** (``, `main.tex:357-360`, strict form): for any `c > 0`, `tEntropy c`
is strictly concave on the unit hypercube `[0, 1]^X`. -/
theorem strictConcaveOn_tEntropy [Fintype X] {c : ℝ} (hc : 0 < c) :
    StrictConcaveOn ℝ (Set.pi Set.univ fun _ : X ↦ Set.Icc (0 : ℝ) 1) (tEntropy c) := by
  refine ⟨convex_pi fun _ _ ↦ convex_Icc 0 1, ?_⟩
  intro p hp q hq hpq a b ha hb hab
  have h_diff : ∃ x₀ : X, p x₀ ≠ q x₀ := by
    by_contra h_all
    exact hpq (funext fun x ↦ not_ne_iff.mp (fun hne ↦ h_all ⟨x, hne⟩))
  obtain ⟨x₀, hx₀⟩ := h_diff
  have hsc := strictConcaveOn_mul_arctan_inv_rpow hc
  have hle : ∀ x ∈ (Finset.univ : Finset X),
      a * (p x * Real.arctan (1 / p x ^ c)) + b * (q x * Real.arctan (1 / q x ^ c)) ≤
        (a • p + b • q) x * Real.arctan (1 / ((a • p + b • q) x) ^ c) := fun x _ ↦ by
    simpa [smul_eq_mul] using
      hsc.concaveOn.2 (hp x (Set.mem_univ x)) (hq x (Set.mem_univ x)) ha.le hb.le hab
  have hlt : a * (p x₀ * Real.arctan (1 / p x₀ ^ c)) +
        b * (q x₀ * Real.arctan (1 / q x₀ ^ c)) <
      (a • p + b • q) x₀ * Real.arctan (1 / ((a • p + b • q) x₀) ^ c) := by
    simpa [smul_eq_mul] using
      hsc.2 (hp x₀ (Set.mem_univ x₀)) (hq x₀ (Set.mem_univ x₀)) hx₀ ha hb hab
  have hsum_lt := Finset.sum_lt_sum hle ⟨x₀, Finset.mem_univ x₀, hlt⟩
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_lt
  rw [smul_eq_mul, smul_eq_mul, tEntropy_def, tEntropy_def, tEntropy_def]
  have hpi : a * (Real.pi / 4) + b * (Real.pi / 4) = Real.pi / 4 := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- **Property 5** (``, `main.tex:357-360`): for any `c > 0`, `tEntropy c` is concave
on the unit hypercube `[0, 1]^X`. -/
theorem concaveOn_tEntropy [Fintype X] {c : ℝ} (hc : 0 < c) :
    ConcaveOn ℝ (Set.pi Set.univ fun _ : X ↦ Set.Icc (0 : ℝ) 1) (tEntropy c) :=
  (strictConcaveOn_tEntropy hc).concaveOn

/-- The probability simplex `{p : X → ℝ | IsProbDist p}` is convex. -/
theorem convex_isProbDist [Fintype X] : Convex ℝ {p : X → ℝ | IsProbDist p} := by
  intro p hp q hq a b ha hb hab
  refine isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩
  · exact add_nonneg (mul_nonneg ha (hp.nonneg x)) (mul_nonneg hb (hq.nonneg x))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp.sum_eq_one, hq.sum_eq_one, mul_one]
    exact hab

/-- Strict concavity of `tEntropy c` restricted to `{p : X → ℝ | IsProbDist p}` for `c > 0`. -/
theorem strictConcaveOn_tEntropy_isProbDist [Fintype X] {c : ℝ} (hc : 0 < c) :
    StrictConcaveOn ℝ {p : X → ℝ | IsProbDist p} (tEntropy c) :=
  (strictConcaveOn_tEntropy hc).subset (fun _ hp _ _ ↦ hp.mem_Icc _) convex_isProbDist

/-- Concavity of `tEntropy c` restricted to `{p : X → ℝ | IsProbDist p}` for `c > 0`. -/
theorem concaveOn_tEntropy_isProbDist [Fintype X] {c : ℝ} (hc : 0 < c) :
    ConcaveOn ℝ {p : X → ℝ | IsProbDist p} (tEntropy c) :=
  (strictConcaveOn_tEntropy_isProbDist hc).concaveOn

/-- Strict concavity of `bernoulliTEntropy c` on `[0, 1]` for `c > 0`. -/
theorem strictConcaveOn_bernoulliTEntropy {c : ℝ} (hc : 0 < c) :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (bernoulliTEntropy c) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro p hp q hq hpq a b ha hb hab
  have hsc := strictConcaveOn_mul_arctan_inv_rpow hc
  have h1 := hsc.2 hp hq hpq ha hb hab
  have h2 := hsc.2 ⟨sub_nonneg.mpr hp.2, sub_le_self 1 hp.1⟩
    ⟨sub_nonneg.mpr hq.2, sub_le_self 1 hq.1⟩ (by intro h; apply hpq; linarith) ha hb hab
  have hcomb : 1 - (a * p + b * q) = a * (1 - p) + b * (1 - q) := by linarith
  rw [smul_eq_mul, smul_eq_mul, bernoulliTEntropy_def, bernoulliTEntropy_def,
    bernoulliTEntropy_def]
  simp only [smul_eq_mul] at h1 h2 ⊢
  rw [hcomb]
  have hpi : a * (Real.pi / 4) + b * (Real.pi / 4) = Real.pi / 4 := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- Concavity of `bernoulliTEntropy c` on `[0, 1]` for `c > 0`. -/
theorem concaveOn_bernoulliTEntropy {c : ℝ} (hc : 0 < c) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (bernoulliTEntropy c) :=
  (strictConcaveOn_bernoulliTEntropy hc).concaveOn

end Concavity

section MaximumAndUniform

variable {X Y : Type*}

/-- The uniform distribution `fun _ : X ↦ (Fintype.card X : ℝ)⁻¹` on any nonempty finite type `X`
is an `IsProbDist`. -/
theorem isProbDist_uniform [Fintype X] [Nonempty X] :
    IsProbDist (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) := by
  have hpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  refine isProbDist_iff.mpr ⟨fun _ ↦ inv_nonneg.mpr hpos.le, ?_⟩
  simp [hpos.ne']

/-- **Property 7** formula (``, `main.tex:410-413`): on any nonempty finite type `X`,
the $t$-entropy of the uniform distribution equals
`Real.arctan ((Fintype.card X : ℝ) ^ c) - π / 4`. -/
theorem tEntropy_uniform [Fintype X] [Nonempty X] (c : ℝ) :
    tEntropy c (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) =
      Real.arctan ((Fintype.card X : ℝ) ^ c) - Real.pi / 4 := by
  have hcard_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  rw [tEntropy_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpow : 1 / ((Fintype.card X : ℝ)⁻¹) ^ c = (Fintype.card X : ℝ) ^ c := by
    rw [one_div, Real.inv_rpow hcard_pos.le, inv_inv]
  rw [hpow, ← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul]

/-- Explicit `Fin n` specialization of `tEntropy_uniform` for `1 ≤ n`. -/
theorem tEntropy_uniform_fin (c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    tEntropy c (fun _ : Fin n ↦ (n : ℝ)⁻¹) = Real.arctan ((n : ℝ) ^ c) - Real.pi / 4 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa using tEntropy_uniform (X := Fin n) c

/-- Measure-level **Property 7** formula for `Measure.uniformOfFinset Finset.univ`. -/
theorem tEntropyMeasure_uniformOfFinset [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (c : ℝ) :
    tEntropyMeasure c (Measure.uniformOfFinset (Finset.univ : Finset X)) =
      Real.arctan ((Fintype.card X : ℝ) ^ c) - Real.pi / 4 := by
  rw [tEntropyMeasure_def]
  have hfun : (fun x : X ↦ (Measure.uniformOfFinset (Finset.univ : Finset X)).real {x}) =
      fun _ : X ↦ (Fintype.card X : ℝ)⁻¹ := by
    ext x
    rw [Measure.real, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ x),
      Finset.card_univ, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [hfun]
  exact tEntropy_uniform c

private lemma sum_tangent_sub_uniform_eq_zero [Fintype X] [Nonempty X] (c : ℝ) {p : X → ℝ}
    (hp : IsProbDist p) :
    ∑ x : X, tEntropyTermDeriv c (Fintype.card X : ℝ)⁻¹ * (p x - (Fintype.card X : ℝ)⁻¹) = 0 := by
  have hcard_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hp.sum_eq_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne', sub_self, mul_zero]

/-- **Property 6** (``, `main.tex:366-369`): for any `c > 0` and any probability
distribution `p` on a nonempty finite type `X`, `tEntropy c p` is bounded above by the uniform
distribution entropy `tEntropy c (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹)`. -/
theorem tEntropy_le_uniform [Fintype X] [Nonempty X] {c : ℝ} (hc : 0 < c) {p : X → ℝ}
    (hp : IsProbDist p) :
    tEntropy c p ≤ tEntropy c (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) := by
  set u : ℝ := (Fintype.card X : ℝ)⁻¹
  have hu0 : 0 < u := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦
    tEntropyTerm_tangent_le hc hu0 hu1 (hp.nonneg x) (hp.le_one x)
  rw [Finset.sum_add_distrib, sum_tangent_sub_uniform_eq_zero c hp, add_zero] at hsum
  rw [tEntropy_def, tEntropy_def]
  linarith

/-- Corollary of **Properties 6 and 7**: for `c > 0` and `IsProbDist p`,
`tEntropy c p ≤ Real.arctan ((Fintype.card X : ℝ) ^ c) - Real.pi / 4`. -/
theorem tEntropy_le_arctan_card [Fintype X] [Nonempty X] {c : ℝ} (hc : 0 < c) {p : X → ℝ}
    (hp : IsProbDist p) :
    tEntropy c p ≤ Real.arctan ((Fintype.card X : ℝ) ^ c) - Real.pi / 4 :=
  (tEntropy_le_uniform hc hp).trans_eq (tEntropy_uniform c)

/-- Uniqueness of the maximizer in **Property 6** (``): for `c > 0`, `tEntropy c p`
attains the uniform maximum if and only if `p` is the uniform distribution. -/
theorem tEntropy_eq_uniform_iff [Fintype X] [Nonempty X] {c : ℝ} (hc : 0 < c) {p : X → ℝ}
    (hp : IsProbDist p) :
    tEntropy c p = tEntropy c (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) ↔
      p = fun _ ↦ (Fintype.card X : ℝ)⁻¹ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  set u : ℝ := (Fintype.card X : ℝ)⁻¹
  have hu0 : 0 < u := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
  set gap : X → ℝ := fun x ↦
    (u * Real.arctan (1 / u ^ c) + tEntropyTermDeriv c u * (p x - u)) -
      p x * Real.arctan (1 / p x ^ c)
  have hgap_nonneg : ∀ x : X, 0 ≤ gap x := fun x ↦
    sub_nonneg.mpr (tEntropyTerm_tangent_le hc hu0 hu1 (hp.nonneg x) (hp.le_one x))
  have hlin : ∑ x : X, tEntropyTermDeriv c u * (p x - u) = 0 :=
    sum_tangent_sub_uniform_eq_zero c hp
  have hgap_sum : ∑ x : X, gap x = 0 := by
    simp only [gap, Finset.sum_sub_distrib, Finset.sum_add_distrib, hlin, add_zero]
    rw [tEntropy_def, tEntropy_def] at heq
    linarith
  have hgap_zero := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hgap_nonneg x).mp hgap_sum
  ext x
  have htan_eq : p x * Real.arctan (1 / p x ^ c) =
      u * Real.arctan (1 / u ^ c) + tEntropyTermDeriv c u * (p x - u) :=
    (sub_eq_zero.mp (hgap_zero x (Finset.mem_univ x))).symm
  exact (tEntropyTerm_tangent_eq_iff hc hu0 hu1 (hp.nonneg x) (hp.le_one x)).mp htan_eq

/-- Lagrange stationarity step in the paper's proof of **Property 6** (`main.tex:387-398`):
any strictly positive probability distribution on `X` with equal coordinate marginal derivatives
`tEntropyTermDeriv c (p x)` is uniform. -/
theorem eq_uniform_of_tEntropyTermDeriv_const [Fintype X] {c : ℝ} (hc : 0 < c) {p : X → ℝ}
    (hp : IsProbDist p) (hpos : ∀ x : X, 0 < p x)
    (hconst : ∀ x y : X, tEntropyTermDeriv c (p x) = tEntropyTermDeriv c (p y)) :
    p = fun _ ↦ (Fintype.card X : ℝ)⁻¹ := by
  have hp_const : ∀ x y : X, p x = p y := fun x y ↦
    (tEntropyTermDeriv_strictAntiOn hc).injOn ⟨hpos x, hp.le_one x⟩ ⟨hpos y, hp.le_one y⟩
      (hconst x y)
  ext x
  have hsum : (Fintype.card X : ℝ) * p x = 1 := by
    calc (Fintype.card X : ℝ) * p x
        = ∑ _y : X, p x := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ y : X, p y := Finset.sum_congr rfl fun y _ ↦ hp_const x y
      _ = 1 := hp.sum_eq_one
  exact eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hsum)

/-- **Property 6** for `PMF`: `pmfTEntropy c p ≤ Real.arctan ((Fintype.card X : ℝ) ^ c) - π / 4`.
-/
theorem pmfTEntropy_le_uniform [Fintype X] [Nonempty X] {c : ℝ} (hc : 0 < c) (p : PMF X) :
    pmfTEntropy c p ≤ tEntropy c (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) := by
  rw [pmfTEntropy_def]
  exact tEntropy_le_uniform hc p.isProbDist_toProbDist

/-- Equality characterization in **Property 6** for `PMF`. -/
theorem pmfTEntropy_eq_uniform_iff [Fintype X] [Nonempty X] {c : ℝ} (hc : 0 < c) (p : PMF X) :
    pmfTEntropy c p = tEntropy c (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) ↔
      p = isProbDist_uniform.toPMF := by
  rw [pmfTEntropy_def, tEntropy_eq_uniform_iff hc p.isProbDist_toProbDist]
  constructor
  · intro h
    refine PMF.ext fun x ↦ ?_
    have htoReal : (p x).toReal = (isProbDist_uniform.toPMF x).toReal := by
      rw [← PMF.toProbDist_apply, congrFun h x, isProbDist_uniform.toReal_toPMF_apply]
    exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top x)
      (isProbDist_uniform.toPMF.apply_ne_top x)).mp htoReal
  · rintro rfl
    exact isProbDist_uniform.toProbDist_toPMF

/-- Evaluation of binary (Bernoulli) $t$-entropy at `p = 1 / 2`:
`bernoulliTEntropy c (1 / 2) = Real.arctan ((2 : ℝ) ^ c) - Real.pi / 4`. -/
theorem bernoulliTEntropy_half (c : ℝ) :
    bernoulliTEntropy c (1 / 2) = Real.arctan ((2 : ℝ) ^ c) - Real.pi / 4 := by
  rw [bernoulliTEntropy_eq_tEntropy_binaryPrior]
  have hfun : binaryPrior (1 / 2 : ℝ) = fun _ : Fin 2 ↦ (2 : ℝ)⁻¹ := by
    ext i; fin_cases i <;> norm_num [binaryPrior_zero, binaryPrior_one]
  rw [hfun]
  simpa using tEntropy_uniform (X := Fin 2) c

/-- Maximum property in the Bernoulli `Example` (`main.tex:292`): for `c > 0` and `p ∈ [0, 1]`,
`bernoulliTEntropy c p ≤ bernoulliTEntropy c (1 / 2)`. -/
theorem bernoulliTEntropy_le_half {c p : ℝ} (hc : 0 < c) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliTEntropy c p ≤ bernoulliTEntropy c (1 / 2) := by
  rw [bernoulliTEntropy_eq_tEntropy_binaryPrior, bernoulliTEntropy_half]
  simpa using tEntropy_le_arctan_card hc (isProbDist_binaryPrior hp0 hp1)

/-- Strict uniqueness of the Bernoulli maximizer `p = 1 / 2` for `c > 0` (`Example`,
`main.tex:292`). -/
theorem bernoulliTEntropy_eq_half_iff {c p : ℝ} (hc : 0 < c) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliTEntropy c p = bernoulliTEntropy c (1 / 2) ↔ p = 1 / 2 := by
  have h_half : bernoulliTEntropy c (1 / 2) = tEntropy c (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) := by
    rw [bernoulliTEntropy_half]; simpa using (tEntropy_uniform (X := Fin 2) c).symm
  rw [bernoulliTEntropy_eq_tEntropy_binaryPrior, h_half]
  simpa [Fintype.card_fin] using
    (tEntropy_eq_uniform_iff (X := Fin 2) hc (isProbDist_binaryPrior hp0 hp1)).trans
      ⟨fun h ↦ by simpa [binaryPrior_zero, one_div] using congrFun h 0,
        fun h ↦ funext fun i ↦ by
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, binaryPrior_zero,
            binaryPrior_one, Fintype.card_fin, Nat.cast_ofNat] <;> linarith⟩

/-- **Property 7** (``, `main.tex:403-406`, general finite types): for `c > 0`, the
$t$-entropy of the uniform distribution is strictly increasing with the cardinality of the outcome
space. -/
theorem tEntropy_uniform_card_lt [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {c : ℝ}
    (hc : 0 < c) (hcard : Fintype.card X < Fintype.card Y) :
    tEntropy c (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) <
      tEntropy c (fun _ : Y ↦ (Fintype.card Y : ℝ)⁻¹) := by
  rw [tEntropy_uniform, tEntropy_uniform]
  have hpow : (Fintype.card X : ℝ) ^ c < (Fintype.card Y : ℝ) ^ c :=
    (Real.rpow_lt_rpow_iff (Nat.cast_nonneg _) (Nat.cast_nonneg _) hc).mpr
      (Nat.cast_lt.mpr hcard)
  linarith [Real.arctan_strictMono hpow]

/-- **Property 7** (``, `main.tex:403-406`, `Fin` tuple form): for `c > 0` and
`1 ≤ m < n`, the $t$-entropy of the uniform distribution on `Fin m` is strictly less than that
on `Fin n`. -/
theorem tEntropy_uniform_strictMono {c : ℝ} (hc : 0 < c) {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    tEntropy c (fun _ : Fin m ↦ (m : ℝ)⁻¹) < tEntropy c (fun _ : Fin n ↦ (n : ℝ)⁻¹) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hm.trans hmn.le⟩⟩
  simpa using tEntropy_uniform_card_lt (X := Fin m) (Y := Fin n) hc (by simpa using hmn)

/-- `StrictMonoOn` formulation of **Property 7** (``) on `Set.Ici (1 : ℕ)`. -/
theorem tEntropy_uniform_strictMonoOn {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (fun n : ℕ ↦ tEntropy c (fun _ : Fin n ↦ (n : ℝ)⁻¹)) (Set.Ici 1) :=
  fun _ hm _ _ hmn ↦ tEntropy_uniform_strictMono hc hm hmn

end MaximumAndUniform

section ZeroProbabilityAndGeneralized

variable {X Y : Type*}

/-- **Property 8** (``, `main.tex:419-422`): appending a zero-probability outcome does
not change the $t$-entropy. -/
@[simp, grind =]
theorem tEntropy_fin_snoc_zero {n : ℕ} (c : ℝ) (p : Fin n → ℝ) :
    tEntropy c (Fin.snoc p 0) = tEntropy c p := by
  rw [tEntropy_def, tEntropy_def, Fin.sum_univ_castSucc]; simp

/-- Prepending a zero-probability outcome does not change the $t$-entropy. -/
@[simp, grind =]
theorem tEntropy_fin_cons_zero {n : ℕ} (c : ℝ) (p : Fin n → ℝ) :
    tEntropy c (Fin.cons 0 p) = tEntropy c p := by
  rw [tEntropy_def, tEntropy_def, Fin.sum_univ_succ]; simp

/-- Adjoining a `none` outcome of probability zero on `Option X` does not change `tEntropy`. -/
theorem tEntropy_option_none [Fintype X] (c : ℝ) (p : X → ℝ) :
    tEntropy c (Option.elim · 0 p) = tEntropy c p := by
  rw [tEntropy_def, tEntropy_def, Fintype.sum_option]; simp

/-- Extending `p : X → ℝ` by zero on a disjoint finite type `Y` does not change `tEntropy`. -/
theorem tEntropy_sum_zero_right [Fintype X] [Fintype Y] (c : ℝ) (p : X → ℝ) :
    tEntropy c (Sum.elim p (fun _ : Y ↦ (0 : ℝ))) = tEntropy c p := by
  rw [tEntropy_def, tEntropy_def, Fintype.sum_sum_type]; simp

/-- Extending `q : Y → ℝ` by zero on the left of `X ⊕ Y` does not change `tEntropy`. -/
theorem tEntropy_sum_zero_left [Fintype X] [Fintype Y] (c : ℝ) (q : Y → ℝ) :
    tEntropy c (Sum.elim (fun _ : X ↦ (0 : ℝ)) q) = tEntropy c q := by
  rw [tEntropy_def, tEntropy_def, Fintype.sum_sum_type]; simp

private lemma tEntropy_term_nonneg_of_nonneg (c : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x * Real.arctan (1 / x ^ c) :=
  mul_nonneg hx (Real.arctan_nonneg.mpr (one_div_nonneg.mpr (Real.rpow_nonneg hx c)))

/-- Intermediate monotonicity for **Property 14** (`main.tex:574`): adjoining any nonnegative
weight vector `q : Y → ℝ` does not decrease `tEntropy c p`. -/
theorem tEntropy_sum_elim_ge_left [Fintype X] [Fintype Y] (c : ℝ) (p : X → ℝ) {q : Y → ℝ}
    (hq : ∀ y : Y, 0 ≤ q y) :
    tEntropy c p ≤ tEntropy c (Sum.elim p q) := by
  rw [tEntropy_def, tEntropy_def, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  linarith
    [Finset.sum_nonneg (s := Finset.univ) fun y _ ↦ tEntropy_term_nonneg_of_nonneg c (hq y)]

/-- Symmetric intermediate monotonicity for **Property 14** (`main.tex:574`):
`tEntropy c q ≤ tEntropy c (Sum.elim p q)` whenever `p` is nonnegative. -/
theorem tEntropy_sum_elim_ge_right [Fintype X] [Fintype Y] (c : ℝ) {p : X → ℝ} (q : Y → ℝ)
    (hp : ∀ x : X, 0 ≤ p x) :
    tEntropy c q ≤ tEntropy c (Sum.elim p q) := by
  rw [tEntropy_def, tEntropy_def, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  linarith
    [Finset.sum_nonneg (s := Finset.univ) fun x _ ↦ tEntropy_term_nonneg_of_nonneg c (hp x)]

/-- Combined intermediate bound in **Property 14** (`main.tex:574`): for nonnegative finite
vectors `p` and `q` and any `c : ℝ`,
`max (tEntropy c p) (tEntropy c q) ≤ tEntropy c (Sum.elim p q)`. -/
theorem max_tEntropy_le_sum_elim [Fintype X] [Fintype Y] (c : ℝ) {p : X → ℝ} {q : Y → ℝ}
    (hp : ∀ x : X, 0 ≤ p x) (hq : ∀ y : Y, 0 ≤ q y) :
    max (tEntropy c p) (tEntropy c q) ≤ tEntropy c (Sum.elim p q) :=
  max_le (tEntropy_sum_elim_ge_left c p hq) (tEntropy_sum_elim_ge_right c q hp)

/-- Cleared-denominator form of **Property 14** (`main.tex:570-581`) without assuming positive
total weight or `W(p) + W(q) ≤ 1`. -/
theorem tEntropy_sum_elim_mul_add_ge [Fintype X] [Fintype Y] (c : ℝ) {p : X → ℝ} {q : Y → ℝ}
    (hp : ∀ x : X, 0 ≤ p x) (hq : ∀ y : Y, 0 ≤ q y) :
    (∑ x : X, p x) * tEntropy c p + (∑ y : Y, q y) * tEntropy c q ≤
      ((∑ x : X, p x) + ∑ y : Y, q y) * tEntropy c (Sum.elim p q) := by
  have hWp : 0 ≤ ∑ x : X, p x := Finset.sum_nonneg fun x _ ↦ hp x
  have hWq : 0 ≤ ∑ y : Y, q y := Finset.sum_nonneg fun y _ ↦ hq y
  have h1 := mul_le_mul_of_nonneg_left (tEntropy_sum_elim_ge_left c p hq) hWp
  have h2 := mul_le_mul_of_nonneg_left (tEntropy_sum_elim_ge_right c q hp) hWq
  linarith

/-- **Property 14** (`main.tex:570-581`): for nonnegative generalized probability vectors `p` and
`q` with positive combined weight `0 < ∑ x, p x + ∑ y, q y`, the $t$-entropy of the union
`Sum.elim p q` dominates the weight-averaged $t$-entropy (note neither `W(p) + W(q) ≤ 1` nor
`0 ≤ c` is required). -/
theorem tEntropy_sum_elim_ge_weighted_avg [Fintype X] [Fintype Y] (c : ℝ) {p : X → ℝ}
    {q : Y → ℝ} (hp : ∀ x : X, 0 ≤ p x) (hq : ∀ y : Y, 0 ≤ q y)
    (hW : 0 < (∑ x : X, p x) + ∑ y : Y, q y) :
    ((∑ x : X, p x) * tEntropy c p + (∑ y : Y, q y) * tEntropy c q) /
        ((∑ x : X, p x) + ∑ y : Y, q y) ≤
      tEntropy c (Sum.elim p q) :=
  (div_le_iff₀ hW).mpr (by
    simpa only [mul_comm (tEntropy c (Sum.elim p q))] using
      tEntropy_sum_elim_mul_add_ge c hp hq)

/-- Concatenation `Fin.append p q` agrees with `Sum.elim p q` under `tEntropy`. -/
@[simp, grind =]
theorem tEntropy_fin_append_eq_sum_elim {m n : ℕ} (c : ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) :
    tEntropy c (Fin.append p q) = tEntropy c (Sum.elim p q) := by
  rw [← tEntropy_comp_equiv c (Fin.append p q) finSumFinEquiv]
  congr 1; ext x
  rcases x with i | j <;> simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

/-- **Property 14** (`main.tex:570-581`, `Fin`-tuple concatenation form): for nonnegative
`p : Fin m → ℝ` and `q : Fin n → ℝ` with `0 < ∑ i, p i + ∑ j, q j`,
`((∑ i, p i) * tEntropy c p + (∑ j, q j) * tEntropy c q) / (∑ i, p i + ∑ j, q j) ≤
  tEntropy c (Fin.append p q)`. -/
theorem tEntropy_fin_append_ge_weighted_avg {m n : ℕ} (c : ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : ∀ i : Fin m, 0 ≤ p i) (hq : ∀ j : Fin n, 0 ≤ q j)
    (hW : 0 < (∑ i : Fin m, p i) + ∑ j : Fin n, q j) :
    ((∑ i : Fin m, p i) * tEntropy c p + (∑ j : Fin n, q j) * tEntropy c q) /
        ((∑ i : Fin m, p i) + ∑ j : Fin n, q j) ≤
      tEntropy c (Fin.append p q) := by
  rw [tEntropy_fin_append_eq_sum_elim]
  exact tEntropy_sum_elim_ge_weighted_avg c hp hq hW

end ZeroProbabilityAndGeneralized

end Papers.arxiv_2105_00316
