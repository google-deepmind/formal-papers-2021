module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Marinov, "Exponentially sized
   pointsets with angles less than 61 degrees", arXiv:2110.02415 (v2),
   https://arxiv.org/abs/2110.02415. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2110_02415.Defs
public import TauCeti.Combinatorics.Hypergraph.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Greedy Uniform Hypergraphs, Binomial Asymptotics, and Exponent Rate Analysis

This module formalizes Section 3 (`main.tex:254–313`) of Miroslav Marinov, *Exponentially sized
pointsets with angles less than 61 degrees* (`arXiv:2110.02415v2`), covering the greedy $k$-uniform
hypergraph construction, linear-scale asymptotic calculus, Stirling binomial entropy asymptotics,
and the exponent rate analysis (together with sharp repairs and explicit counterexamples), proved
under standard Lean axioms.

## Main declarations

- `badSubsets`, `card_badSubsets_le`, `exists_uniformHypergraph_inter_lt`: forbidden-intersection
  family $B_i$, its cardinality bound, and greedy $k$-uniform hypergraph construction on `Fin d`.
- `not_linearApprox_of_isEquivalent_and_id_div_tendsto_zero`,
  `linearApprox_of_isEquivalent_and_div_id_tendsto_zero`, `linearApprox_log_of_isEquivalent`:
  counterexample to $d / f(d) \to 0 \Rightarrow f \approx g$ and both sharp repairs.
- `linearApprox_log_choose_le_one`, `linearApprox_log_choose`: Stirling binomial entropy
  asymptotics for $\log \binom{a(n)}{b(n)}$.
- `entropyRate_ge_left`, `log_five_gt`, `log_five_lt`, `log_five_sub_eight_fifths_gt`,
  `entropyRate_div_five_ge_cubic`, `log_one_add_linear_le_entropyRate_of_ge`,
  `linearGeApprox_log_hypergraphBound`: monotonicity of $H(a, b)$ on $[c, 1]$, bounds on $\log 5$,
  cubic Taylor lower bound on $H(c / 5, c)$, linear-exponent validity on $[56 / 1000, 1)$, and
  $\log A(d, \lfloor c d / 5 \rfloor, c) \gtrapprox d H(c / 5, c)$.
- `eventually_exists_hypergraphBound_ge_linear`, `eventually_exists_hypergraphBound_ge_quadratic`,
  `eventually_hypergraphBound_lt_small_c`, `not_eventually_exists_hypergraphBound_ge_small_c`,
  `not_eventually_exists_hypergraphBound_ge_unbounded_delta`: both sharp repairs and both explicit
  counterexamples for the asymptotic lower bound on $A(d, k, c)$.

## Source correspondence

- `\label{proposition:uniformhypergraph-construction}` (`main.tex:259–278`): `badSubsets`,
  `card_badSubsets_le`, `exists_uniformHypergraph_inter_lt`.
- Inline asymptotic observation (`main.tex:279`):
  `not_linearApprox_of_isEquivalent_and_id_div_tendsto_zero`,
  `linearApprox_of_isEquivalent_and_div_id_tendsto_zero`, `linearApprox_log_of_isEquivalent`.
- `\label{lemma:bullshit-binomial-approx}` (`main.tex:281–292`): `linearApprox_log_choose`,
  `linearApprox_log_choose_le_one`.
- `\label{proposition:asymptotic}` (`main.tex:294–313`): `entropyRate_ge_left`,
  `entropyRate_div_five_ge_cubic`, `log_one_add_linear_le_entropyRate_of_ge`,
  `linearGeApprox_log_hypergraphBound`, `eventually_exists_hypergraphBound_ge_linear`,
  `eventually_exists_hypergraphBound_ge_quadratic`,
  `not_eventually_exists_hypergraphBound_ge_small_c`,
  `not_eventually_exists_hypergraphBound_ge_unbounded_delta`.

## Formalization Notes

1. On `main.tex:279`, $f(d) = d^3$ and $g(d) = d^3 + d^2$ refute $f \sim g \wedge d / f(d) \to 0
   \Rightarrow f \approx g$ (`not_linearApprox_of_isEquivalent_and_id_div_tendsto_zero`). Both
   $f(d) / d \to 0 \Rightarrow f \approx g$ (`linearApprox_of_isEquivalent_and_div_id_tendsto_zero`)
   and $f \sim g \Rightarrow \log f \approx \log g$ (`linearApprox_log_of_isEquivalent`) hold.
2. In `\label{proposition:asymptotic}` (`main.tex:294–313`), $H(c / 5, c) = (\frac{\log 5}{5} -
   \frac{4}{25}) c^2 + O(c^3)$ as $c \to 0^+$, refuting the linear exponent at $c = 1 / 100$,
   $\delta = 1 / 1000$ (`not_eventually_exists_hypergraphBound_ge_small_c`), while $\delta = 10$,
   $c = 1 / 2$ refutes unbounded $\delta$ on even $d$
   (`not_eventually_exists_hypergraphBound_ge_unbounded_delta`). Both sharp repairs are proved in
   `eventually_exists_hypergraphBound_ge_linear` and
   `eventually_exists_hypergraphBound_ge_quadratic`.
-/

public section

namespace Papers.arxiv_2110_02415

open Asymptotics Filter Set
open scoped Finset Nat

/-! ### Greedy Uniform Hypergraph Construction -/

/-- The family of $k$-element subsets of `Fin d` whose intersection with at least one member of $S$
has cardinality at least $\lceil c k \rceil$. -/
noncomputable def badSubsets (d k : ℕ) (c : ℝ) (S : Finset (Finset (Fin d))) :
    Finset (Finset (Fin d)) :=
  ((Finset.univ : Finset (Fin d)).powersetCard k).filter
    fun F ↦ ∃ F' ∈ S, ⌈c * (k : ℝ)⌉₊ ≤ #(F ∩ F')

/-- Definitional unfolding of `badSubsets`. -/
theorem badSubsets_def (d k : ℕ) (c : ℝ) (S : Finset (Finset (Fin d))) :
    badSubsets d k c S = ((Finset.univ : Finset (Fin d)).powersetCard k).filter
      fun F ↦ ∃ F' ∈ S, ⌈c * (k : ℝ)⌉₊ ≤ #(F ∩ F') := by rfl

@[simp, grind =]
theorem mem_badSubsets {d k : ℕ} {c : ℝ} {S : Finset (Finset (Fin d))} {F : Finset (Fin d)} :
    F ∈ badSubsets d k c S ↔ #F = k ∧ ∃ F' ∈ S, ⌈c * (k : ℝ)⌉₊ ≤ #(F ∩ F') := by
  simp [badSubsets_def]

private lemma card_filter_inter_eq_le {d k j : ℕ} {F' : Finset (Fin d)} (hF' : #F' = k) :
    #(((Finset.univ : Finset (Fin d)).powersetCard k).filter fun F ↦ #(F ∩ F') = j) ≤
      k.choose j * (d - k).choose (k - j) := by
  let P := (F'.powersetCard j) ×ˢ ((Finset.univ \ F').powersetCard (k - j))
  let ψ : Finset (Fin d) → Finset (Fin d) × Finset (Fin d) := fun F ↦ (F ∩ F', F \ F')
  have hmaps : ∀ F ∈ ((Finset.univ : Finset (Fin d)).powersetCard k).filter
      (fun F ↦ #(F ∩ F') = j), ψ F ∈ P := by
    intro F hF; rw [Finset.mem_filter, Finset.mem_powersetCard_univ] at hF
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
    refine ⟨⟨Finset.inter_subset_right, hF.2⟩,
      ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ F) Subset.rfl, ?_⟩⟩
    dsimp [ψ]; have := Finset.card_sdiff_add_card_inter F F'; omega
  have hinj : Set.InjOn ψ
      (((Finset.univ : Finset (Fin d)).powersetCard k).filter fun F ↦ #(F ∩ F') = j) := by
    intro F₁ _ F₂ _ heq
    have h1 : F₁ ∩ F' = F₂ ∩ F' := congr_arg Prod.fst heq
    have h2 : F₁ \ F' = F₂ \ F' := congr_arg Prod.snd heq
    rw [← Finset.sdiff_union_inter F₁ F', ← Finset.sdiff_union_inter F₂ F', h1, h2]
  have hcompl : #(Finset.univ \ F') = d - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ F'), Finset.card_fin, hF']
  simpa [P, Finset.card_product, Finset.card_powersetCard, hF', hcompl] using
    Finset.card_le_card_of_injOn ψ hmaps hinj

private lemma card_badFor_le {d k : ℕ} (c : ℝ) {F' : Finset (Fin d)} (hF' : #F' = k) :
    #(((Finset.univ : Finset (Fin d)).powersetCard k).filter
        fun F ↦ ⌈c * (k : ℝ)⌉₊ ≤ #(F ∩ F')) ≤ hypergraphDenom d k c := by
  let U := (Finset.univ : Finset (Fin d)).powersetCard k
  have hsub : U.filter (fun F ↦ ⌈c * (k : ℝ)⌉₊ ≤ #(F ∩ F')) ⊆
      (Finset.Icc ⌈c * (k : ℝ)⌉₊ k).biUnion fun j ↦ U.filter (fun F ↦ #(F ∩ F') = j) := by
    intro F hF; rw [Finset.mem_filter] at hF
    have hle_k : #(F ∩ F') ≤ k :=
      (Finset.card_le_card Finset.inter_subset_left).trans (Finset.mem_powersetCard_univ.mp hF.1).le
    exact Finset.mem_biUnion.mpr ⟨#(F ∩ F'), Finset.mem_Icc.mpr ⟨hF.2, hle_k⟩,
      Finset.mem_filter.mpr ⟨hF.1, rfl⟩⟩
  rw [hypergraphDenom_def]
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun _ _ ↦ card_filter_inter_eq_le hF'))

/-- Upper bound on the number of forbidden $k$-subsets generated by a family $S$ of $k$-subsets of
`Fin d`: $|B(S)| \le |S| \sum_{j = \lceil c k \rceil}^k \binom{k}{j} \binom{d - k}{k - j}$. -/
theorem card_badSubsets_le {d k : ℕ} {c : ℝ} {S : Finset (Finset (Fin d))}
    (hS : ∀ F' ∈ S, #F' = k) :
    #(badSubsets d k c S) ≤ #S * hypergraphDenom d k c := by
  let U := (Finset.univ : Finset (Fin d)).powersetCard k
  have hsub : badSubsets d k c S ⊆
      S.biUnion fun F' ↦ U.filter (fun F ↦ ⌈c * (k : ℝ)⌉₊ ≤ #(F ∩ F')) := by
    intro F hF; rcases mem_badSubsets.mp hF with ⟨hFk, F', hF'S, hge⟩
    exact Finset.mem_biUnion.mpr
      ⟨F', hF'S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard_univ.mpr hFk, hge⟩⟩
  calc #(badSubsets d k c S)
      ≤ ∑ F' ∈ S, #(U.filter fun F ↦ ⌈c * (k : ℝ)⌉₊ ≤ #(F ∩ F')) :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _F' ∈ S, hypergraphDenom d k c :=
        Finset.sum_le_sum fun F' hF' ↦ card_badFor_le c (hS F' hF')
    _ = #S * hypergraphDenom d k c := by simp

/-- Greedy extension step: whenever fewer than $\binom{d}{k}$ subsets of cardinality $k$ are
forbidden by $S$, there exists a $k$-subset of `Fin d` outside `badSubsets d k c S`. -/
theorem exists_mem_powersetCard_notMem_badSubsets {d k : ℕ} {c : ℝ}
    {S : Finset (Finset (Fin d))} (hcard : #(badSubsets d k c S) < d.choose k) :
    ∃ F ∈ (Finset.univ : Finset (Fin d)).powersetCard k, F ∉ badSubsets d k c S :=
  Finset.exists_mem_notMem_of_card_lt_card (by simpa [Finset.card_powersetCard] using hcard)

/-- Greedy $k$-uniform hypergraph construction: for any $c \in (0, 1)$, positive integer $k \ge 1$,
and vertex count $d$, there exists a $k$-uniform hypergraph $G$ on `Fin d` whose distinct edges
satisfy $|F_1 \cap F_2| < c k$ and whose edge count satisfies $|E(G)| \ge A(d, k, c)$. -/
theorem exists_uniformHypergraph_inter_lt (d : ℕ) {k : ℕ} {c : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hk : 1 ≤ k) :
    ∃ G : TauCeti.UniformHypergraph k (Fin d),
      (∀ F₁ ∈ G.edges, ∀ F₂ ∈ G.edges, F₁ ≠ F₂ → (#(F₁ ∩ F₂) : ℝ) < c * (k : ℝ)) ∧
        hypergraphBound d k c ≤ (#G.edges : ℝ) := by
  classical
  let U := (Finset.univ : Finset (Fin d)).powersetCard k
  let valid : Finset (Finset (Fin d)) → Prop := fun S ↦
    ∀ F₁ ∈ S, ∀ F₂ ∈ S, F₁ ≠ F₂ → (#(F₁ ∩ F₂) : ℝ) < c * (k : ℝ)
  let fam := U.powerset.filter valid
  obtain ⟨S, hSfam, hSmax⟩ := Finset.exists_max_image fam Finset.card ⟨∅, by simp [fam, valid]⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hSfam
  rcases hSfam with ⟨hSU, hSvalid⟩
  have hScard : ∀ F' ∈ S, #F' = k := fun F' hF' ↦ Finset.mem_powersetCard_univ.mp (hSU hF')
  have hge_choose : d.choose k ≤ #(badSubsets d k c S) := by
    by_contra hlt
    obtain ⟨F, hFU, hFnot⟩ := exists_mem_powersetCard_notMem_badSubsets (not_le.mp hlt)
    have hFk : #F = k := Finset.mem_powersetCard_univ.mp hFU
    rw [mem_badSubsets, not_and_or] at hFnot
    have hno : ∀ F' ∈ S, (#(F ∩ F') : ℝ) < c * (k : ℝ) := by
      rcases hFnot with hne | hno
      · exact absurd hFk hne
      · push Not at hno; exact fun F' hF' ↦ Nat.lt_ceil.mp (hno F' hF')
    have hFnotS : F ∉ S := fun hFS ↦ by
      have hself := hno F hFS; rw [Finset.inter_self, hFk] at hself
      linarith [mul_lt_of_lt_one_left (Nat.cast_pos.mpr hk : (0 : ℝ) < k) hc.2]
    have hins_mem : insert F S ∈ fam := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset_iff.mpr ⟨hFU, hSU⟩, fun F₁ h₁ F₂ h₂ h₁₂ ↦ ?_⟩
      rcases Finset.mem_insert.mp h₁ with rfl | h₁S <;>
        rcases Finset.mem_insert.mp h₂ with rfl | h₂S
      · exact absurd rfl h₁₂
      · exact hno F₂ h₂S
      · rw [Finset.inter_comm]; exact hno F₁ h₁S
      · exact hSvalid F₁ h₁S F₂ h₂S h₁₂
    have hmax := hSmax (insert F S) hins_mem
    rw [Finset.card_insert_of_notMem hFnotS] at hmax; omega
  have hdenom_pos : (0 : ℝ) < (hypergraphDenom d k c : ℝ) :=
    Nat.cast_pos.mpr (hypergraphDenom_pos hc.2 hk d)
  refine ⟨⟨S, hScard⟩, hSvalid, ?_⟩
  rw [hypergraphBound_def, div_le_iff₀ hdenom_pos]
  exact_mod_cast hge_choose.trans (card_badSubsets_le hScard)

/-! ### Linear-Scale Asymptotic Algebra, Counterexample, and Sharp Repairs -/

/-- Any constant sequence satisfies $c \approx 0$ on linear scale. -/
theorem linearApprox_const (c : ℝ) : LinearApprox (fun _ : ℕ ↦ c) (fun _ ↦ 0) := by
  rw [linearApprox_iff_tendsto_div]
  simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- Scalar multiplication preserves `LinearApprox`. -/
theorem LinearApprox.const_mul {f g : ℕ → ℝ} (c : ℝ) (h : LinearApprox f g) :
    LinearApprox (fun d ↦ c * f d) (fun d ↦ c * g d) := by
  rw [linearApprox_iff_tendsto_div] at h ⊢
  have heq : (fun d : ℕ ↦ (c * f d - c * g d) / (d : ℝ)) =
      fun d : ℕ ↦ c * ((f d - g d) / (d : ℝ)) := by ext d; ring
  rw [heq]; simpa using tendsto_const_nhds.mul h

private lemma tendsto_div_of_linearApprox {f : ℕ → ℝ} {c : ℝ}
    (hf : LinearApprox f (fun n ↦ c * (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ f n / (n : ℝ)) atTop (nhds c) := by
  have hsum := (linearApprox_iff_tendsto_div.mp hf).add (tendsto_const_nhds (x := c))
  refine Tendsto.congr' ?_ (by simpa using hsum)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp; ring

/-- Polynomial counterexample showing that $f \sim g$ together with $d / f(d) \to 0$ and
$d / g(d) \to 0$ does not imply $f \approx g$: $f(d) = d^3$ and $g(d) = d^3 + d^2$ satisfy all
three asymptotic conditions while $(f(d) - g(d)) / d = -d \to -\infty$. -/
theorem not_linearApprox_of_isEquivalent_and_id_div_tendsto_zero :
    ∃ f g : ℕ → ℝ, f ~[Filter.atTop] g ∧
      Filter.Tendsto (fun d : ℕ ↦ (d : ℝ) / f d) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun d : ℕ ↦ (d : ℝ) / g d) Filter.atTop (nhds 0) ∧
      ¬ LinearApprox f g := by
  let f : ℕ → ℝ := fun d ↦ (d : ℝ) ^ 3
  let g : ℕ → ℝ := fun d ↦ (d : ℝ) ^ 3 + (d : ℝ) ^ 2
  have hinv : Tendsto (fun d : ℕ ↦ (1 : ℝ) / (d : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hequiv : f ~[atTop] g := by
    refine (Asymptotics.isEquivalent_of_tendsto_one ?_).symm
    refine Tendsto.congr' ?_ (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv)
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [f, g]; field_simp
  have hdiv_f : Tendsto (fun d : ℕ ↦ (d : ℝ) / f d) atTop (nhds 0) := by
    refine Tendsto.congr' ?_ (by simpa using hinv.mul hinv)
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [f]; field_simp
  have hdiv_g : Tendsto (fun d : ℕ ↦ (d : ℝ) / g d) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv_f
      (Eventually.of_forall fun d ↦ by dsimp [g]; positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    dsimp [f, g]
    exact div_le_div_of_nonneg_left hd_pos.le (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
  have hnot : ¬ LinearApprox f g := fun hfg ↦ by
    rw [linearApprox_iff_tendsto_div, Metric.tendsto_nhds] at hfg
    obtain ⟨d, hd_lt, hd_ge⟩ := ((hfg 1 zero_lt_one).and (eventually_ge_atTop 1)).exists
    have hd_pos : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd_ge
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    have hval : (f d - g d) / (d : ℝ) = -(d : ℝ) := by dsimp [f, g]; field_simp; ring
    rw [Real.dist_eq, hval, sub_zero, abs_neg, abs_of_pos (by positivity)] at hd_lt; linarith
  exact ⟨f, g, hequiv, hdiv_f, hdiv_g, hnot⟩

/-- Sublinear linear-scale transfer: if $f \sim g$ and $f(d) / d \to 0$ as $d \to \infty$, then
$g(d) / d \to 0$ and $f \approx g$. -/
theorem linearApprox_of_isEquivalent_and_div_id_tendsto_zero {f g : ℕ → ℝ}
    (hfg : f ~[Filter.atTop] g)
    (hf : Filter.Tendsto (fun d : ℕ ↦ f d / (d : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun d : ℕ ↦ g d / (d : ℝ)) Filter.atTop (nhds 0) ∧ LinearApprox f g := by
  obtain ⟨ψ, hψ, hgf⟩ := Asymptotics.isEquivalent_iff_exists_eq_mul.mp hfg.symm
  have hg : Tendsto (fun d : ℕ ↦ g d / (d : ℝ)) atTop (nhds 0) := by
    refine Tendsto.congr' ?_ (by simpa using hψ.mul hf)
    filter_upwards [hgf] with d hd
    simp only [Pi.mul_apply] at hd; rw [hd, mul_div_assoc]
  refine ⟨hg, linearApprox_iff_tendsto_div.mpr ?_⟩
  simpa [sub_div] using hf.sub hg

/-- Logarithmic linear-scale transfer: if $f \sim g$ and $f(d) > 0$ eventually, then
$\log f(d) \approx \log g(d)$. -/
theorem linearApprox_log_of_isEquivalent {f g : ℕ → ℝ}
    (hfg : f ~[Filter.atTop] g) (hf : ∀ᶠ d in Filter.atTop, 0 < f d) :
    LinearApprox (fun d ↦ Real.log (f d)) (fun d ↦ Real.log (g d)) := by
  obtain ⟨ψ, hψ, hgf⟩ := Asymptotics.isEquivalent_iff_exists_eq_mul.mp hfg.symm
  rw [linearApprox_iff_tendsto_div]
  have hlogψ : Tendsto (fun d : ℕ ↦ -Real.log (ψ d)) atTop (nhds 0) := by
    simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp hψ).neg
  refine Tendsto.congr' ?_ (hlogψ.div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [hf, hψ.eventually (lt_mem_nhds zero_lt_one), hgf] with d hfd hψd hgfd
  simp only [Pi.mul_apply] at hgfd; rw [hgfd, Real.log_mul hψd.ne' hfd.ne']; ring

/-! ### Stirling Factorial Sandwich and Binomial Entropy Asymptotics -/

private noncomputable def stirlingErr (m : ℕ) : ℝ :=
  Real.log (m ! : ℝ) - ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ))

private lemma stirlingErr_nonneg (m : ℕ) : 0 ≤ stirlingErr m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [stirlingErr]
  · have hlogm : 0 ≤ Real.log (m : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm))
    have hlog2pi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
    dsimp [stirlingErr]; linarith [Stirling.le_log_factorial_stirling hm]

private lemma stirlingErr_le (m : ℕ) : stirlingErr m ≤ Real.log (m + 1 : ℝ) + 2 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [stirlingErr]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hm_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hform := Stirling.log_stirlingSeq_formula (k + 1)
    have hanti : Stirling.stirlingSeq (k + 1) ≤ Stirling.stirlingSeq 1 :=
      Stirling.stirlingSeq'_antitone (Nat.zero_le k)
    have hseq_le : Stirling.stirlingSeq 1 ≤ Real.exp 1 := by
      rw [Stirling.stirlingSeq_one]
      exact div_le_self (Real.exp_pos 1).le (Real.one_le_sqrt.mpr (by norm_num))
    have hlog_seq : Real.log (Stirling.stirlingSeq (k + 1)) ≤ 1 := by
      simpa using Real.log_le_log (Stirling.stirlingSeq'_pos k) (hanti.trans hseq_le)
    have hlog_div : ((k + 1 : ℕ) : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) / Real.exp 1) =
        ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) := by
      rw [Real.log_div hm_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]; ring
    have hlog_2m : 1 / 2 * Real.log (2 * ((k + 1 : ℕ) : ℝ)) ≤
        Real.log (((k + 1 : ℕ) : ℝ) + 1) + 1 := by
      rw [Real.log_mul two_ne_zero hm_pos.ne']
      have hlogm_le : Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log (((k + 1 : ℕ) : ℝ) + 1) :=
        Real.log_le_log hm_pos (by linarith)
      have hlogm_nn : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (Nat.one_le_cast.mpr (Nat.succ_pos k))
      linarith [Real.log_two_lt_d9]
    dsimp [stirlingErr]; linarith

private lemma log_choose_eq_factorial {a b : ℕ} (hba : b ≤ a) :
    Real.log (a.choose b : ℝ) =
      Real.log (a ! : ℝ) - Real.log (b ! : ℝ) - Real.log ((a - b)! : ℝ) := by
  have hid : (a.choose b : ℝ) * (b ! : ℝ) * ((a - b)! : ℝ) = (a ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hba
  have hc_pos : (0 : ℝ) < (a.choose b : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hba)
  have hb_pos : (0 : ℝ) < (b ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos b)
  have hab_pos : (0 : ℝ) < ((a - b)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (a - b))
  have hlog := congr_arg Real.log hid
  rw [Real.log_mul (mul_pos hc_pos hb_pos).ne' hab_pos.ne',
    Real.log_mul hc_pos.ne' hb_pos.ne'] at hlog
  linarith

private lemma log_add_one_div_tendsto_zero :
    Tendsto (fun n : ℕ ↦ Real.log (n + 1 : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have hup : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) + (Real.log (n : ℝ) - 0) / (n : ℝ))
      atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).add
      (linearApprox_iff_tendsto_div.mp linearApprox_log_zero)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun n ↦ div_nonneg
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) (Nat.cast_nonneg (α := ℝ) n)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hle : Real.log (n + 1 : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_le_log (by positivity) (by linarith [Nat.one_le_cast (α := ℝ).mpr hn])
  rw [Real.log_mul two_ne_zero hn_pos.ne'] at hle
  calc Real.log (n + 1 : ℝ) / (n : ℝ)
      ≤ (1 + Real.log (n : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith [Real.log_two_lt_d9]) hn_pos.le
    _ = 1 / (n : ℝ) + (Real.log (n : ℝ) - 0) / (n : ℝ) := by ring

/-- Linear-scale Stirling asymptotics of $\log \binom{a(n)}{b(n)}$ for $0 < y < x \le 1$, covering
both strict $x < 1$ and the boundary case $x = 1$. -/
theorem linearApprox_log_choose_le_one {x y : ℝ} (hy : 0 < y) (hyx : y < x) (hx : x ≤ 1)
    {a b : ℕ → ℕ} (ha : LinearApprox (fun n ↦ (a n : ℝ)) (fun n ↦ x * (n : ℝ)))
    (hb : LinearApprox (fun n ↦ (b n : ℝ)) (fun n ↦ y * (n : ℝ))) :
    LinearApprox (fun n ↦ Real.log ((a n).choose (b n) : ℝ))
      (fun n ↦ (n : ℝ) * (x * Real.log x - y * Real.log y - (x - y) * Real.log (x - y))) := by
  have ha_div := tendsto_div_of_linearApprox ha
  have hb_div := tendsto_div_of_linearApprox hb
  have hc_div : Tendsto (fun n : ℕ ↦ ((a n : ℝ) - (b n : ℝ)) / (n : ℝ)) atTop (nhds (x - y)) := by
    simpa [sub_div] using ha_div.sub hb_div
  let mlog : ℝ → ℝ := fun t ↦ t * Real.log t
  let L : ℝ := x * Real.log x - y * Real.log y - (x - y) * Real.log (x - y)
  have hmain_tendsto :
      Tendsto (fun n : ℕ ↦ mlog ((a n : ℝ) / (n : ℝ)) - mlog ((b n : ℝ) / (n : ℝ)) -
          mlog (((a n : ℝ) - (b n : ℝ)) / (n : ℝ))) atTop (nhds L) :=
    ((Real.continuous_mul_log.tendsto x).comp ha_div |>.sub
      ((Real.continuous_mul_log.tendsto y).comp hb_div)).sub
      ((Real.continuous_mul_log.tendsto (x - y)).comp hc_div)
  have herr_bound_tendsto :
      Tendsto (fun n : ℕ ↦ (Real.log (2 * (n : ℝ) + 1) + 2) / (n : ℝ)) atTop (nhds 0) := by
    have hup : Tendsto (fun n : ℕ ↦ Real.log (n + 1 : ℝ) / (n : ℝ) + (3 : ℝ) / (n : ℝ))
        atTop (nhds 0) := by
      simpa using log_add_one_div_tendsto_zero.add
        ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun n ↦ div_nonneg (add_nonneg
        (Real.log_nonneg (le_add_of_nonneg_left (by positivity))) (by positivity))
        (Nat.cast_nonneg n)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hle := Real.log_le_log (by positivity) (by linarith : 2 * (n : ℝ) + 1 ≤ 2 * (n + 1 : ℝ))
    rw [Real.log_mul two_ne_zero (by positivity)] at hle
    exact (div_le_div_of_nonneg_right (by linarith [Real.log_two_lt_d9]) hn_pos.le).trans_eq
      (add_div _ _ _)
  have hev_bounds := ((eventually_ge_atTop 1).and (hb_div.eventually (lt_mem_nhds hy))).and
    ((hc_div.eventually (lt_mem_nhds (sub_pos.mpr hyx))).and
      (ha_div.eventually (gt_mem_nhds (by linarith : x < 2))))
  have herr_tendsto : Tendsto (fun n : ℕ ↦
      (stirlingErr (a n) - stirlingErr (b n) - stirlingErr (a n - b n)) / (n : ℝ))
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using herr_bound_tendsto.const_mul (-2)) herr_bound_tendsto ?_ ?_
    · filter_upwards [hev_bounds] with n ⟨⟨hn, _⟩, ⟨hcn, han⟩⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have han_lt : (a n : ℝ) < 2 * (n : ℝ) := (div_lt_iff₀ hn_pos).mp han
      have hba : b n ≤ a n :=
        (Nat.cast_lt.mp (sub_pos.mp ((div_pos_iff_of_pos_right hn_pos).mp hcn))).le
      have heb : stirlingErr (b n) ≤ Real.log (2 * (n : ℝ) + 1) + 2 :=
        (stirlingErr_le (b n)).trans (by gcongr; linarith [Nat.cast_le (α := ℝ).mpr hba])
      have hec : stirlingErr (a n - b n) ≤ Real.log (2 * (n : ℝ) + 1) + 2 :=
        (stirlingErr_le (a n - b n)).trans
          (by gcongr; linarith [Nat.cast_le (α := ℝ).mpr (Nat.sub_le (a n) (b n))])
      rw [show -(2 * ((Real.log (2 * (n : ℝ) + 1) + 2) / (n : ℝ))) =
          (-2 * (Real.log (2 * (n : ℝ) + 1) + 2)) / (n : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith [stirlingErr_nonneg (a n)]) hn_pos.le
    · filter_upwards [hev_bounds] with n ⟨⟨hn, _⟩, ⟨_, han⟩⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have han_lt : (a n : ℝ) < 2 * (n : ℝ) := (div_lt_iff₀ hn_pos).mp han
      have hea : stirlingErr (a n) ≤ Real.log (2 * (n : ℝ) + 1) + 2 :=
        (stirlingErr_le (a n)).trans (by gcongr)
      exact div_le_div_of_nonneg_right
        (by linarith [stirlingErr_nonneg (b n), stirlingErr_nonneg (a n - b n)]) hn_pos.le
  rw [linearApprox_iff_tendsto_div]
  refine Tendsto.congr' ?_
    (by simpa using (hmain_tendsto.sub (tendsto_const_nhds (x := L))).add herr_tendsto)
  filter_upwards [hev_bounds] with n ⟨⟨hn, hbn⟩, ⟨hcn, _⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hbn_pos : (0 : ℝ) < (b n : ℝ) := (div_pos_iff_of_pos_right hn_pos).mp hbn
  have hcn_pos : (0 : ℝ) < (a n : ℝ) - (b n : ℝ) := (div_pos_iff_of_pos_right hn_pos).mp hcn
  have han_pos : (0 : ℝ) < (a n : ℝ) := by linarith
  have hba : b n ≤ a n := (Nat.cast_lt.mp (sub_pos.mp hcn_pos)).le
  have hloga : Real.log (a n : ℝ) = Real.log ((a n : ℝ) / (n : ℝ)) + Real.log (n : ℝ) := by
    rw [← Real.log_mul (div_pos han_pos hn_pos).ne' hn0, div_mul_cancel₀ _ hn0]
  have hlogb : Real.log (b n : ℝ) = Real.log ((b n : ℝ) / (n : ℝ)) + Real.log (n : ℝ) := by
    rw [← Real.log_mul (div_pos hbn_pos hn_pos).ne' hn0, div_mul_cancel₀ _ hn0]
  have hlogc : Real.log ((a n : ℝ) - (b n : ℝ)) =
      Real.log (((a n : ℝ) - (b n : ℝ)) / (n : ℝ)) + Real.log (n : ℝ) := by
    rw [← Real.log_mul (div_pos hcn_pos hn_pos).ne' hn0, div_mul_cancel₀ _ hn0]
  rw [log_choose_eq_factorial hba]; dsimp [stirlingErr, mlog]
  rw [Nat.cast_sub hba, hloga, hlogb, hlogc]; field_simp; ring

/-- Linear-scale Stirling asymptotics of $\log \binom{a(n)}{b(n)}$ for $0 < y < x < 1$. -/
theorem linearApprox_log_choose {x y : ℝ} (hy : 0 < y) (hyx : y < x) (hx : x < 1)
    {a b : ℕ → ℕ} (ha : LinearApprox (fun n ↦ (a n : ℝ)) (fun n ↦ x * (n : ℝ)))
    (hb : LinearApprox (fun n ↦ (b n : ℝ)) (fun n ↦ y * (n : ℝ))) :
    LinearApprox (fun n ↦ Real.log ((a n).choose (b n) : ℝ))
      (fun n ↦ (n : ℝ) * (x * Real.log x - y * Real.log y - (x - y) * Real.log (x - y))) :=
  linearApprox_log_choose_le_one hy hyx hx.le ha hb

/-! ### Exponent Rate Monotonicity, $\log 5$ Bounds, and Cubic Taylor Bound -/

private lemma nonneg_of_hasDerivAt_nonneg (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hfa : f a = 0) (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, ∃ d : ℝ, HasDerivAt f d x ∧ 0 ≤ d) : 0 ≤ f b := by
  classical
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [hfa]
  · let f' : ℝ → ℝ := fun x ↦ if hx : x ∈ Set.Ioo a b then (hderiv x hx).choose else 0
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont fun x hx ↦ by
      dsimp only [f']; split_ifs; exact (hderiv x hx).choose_spec.1
    have hpos : 0 < b - a := sub_pos.mpr hlt
    have hnn : 0 ≤ f' ξ := by dsimp only [f']; split_ifs; exact (hderiv ξ hξ).choose_spec.2
    rw [hfa, sub_zero, eq_div_iff hpos.ne'] at hslope
    linarith [mul_nonneg hnn hpos.le]

private lemma continuous_entropyRate : Continuous (fun p : ℝ × ℝ ↦ entropyRate p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ entropyRate p.1 p.2) = fun p : ℝ × ℝ ↦
      -p.2 * (p.1 * Real.log p.1) - 2 * ((1 - p.1) * Real.log (1 - p.1)) +
        p.1 * (p.2 * Real.log p.2) + 2 * p.1 * ((1 - p.2) * Real.log (1 - p.2)) +
        (1 - 2 * p.1 + p.1 * p.2) * Real.log (1 - 2 * p.1 + p.1 * p.2) := by
    ext p; rw [entropyRate_def]; ring
  have hc1 : Continuous (fun p : ℝ × ℝ ↦ p.1 * Real.log p.1) :=
    Real.continuous_mul_log.comp continuous_fst
  have hc2 : Continuous (fun p : ℝ × ℝ ↦ (1 - p.1) * Real.log (1 - p.1)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_fst)
  have hc3 : Continuous (fun p : ℝ × ℝ ↦ p.2 * Real.log p.2) :=
    Real.continuous_mul_log.comp continuous_snd
  have hc4 : Continuous (fun p : ℝ × ℝ ↦ (1 - p.2) * Real.log (1 - p.2)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_snd)
  have hc5 : Continuous (fun p : ℝ × ℝ ↦
      (1 - 2 * p.1 + p.1 * p.2) * Real.log (1 - 2 * p.1 + p.1 * p.2)) :=
    Real.continuous_mul_log.comp
      ((continuous_const.sub (continuous_const.mul continuous_fst)).add
        (continuous_fst.mul continuous_snd))
  rw [heq]; fun_prop

private lemma continuous_entropyRate_right (a : ℝ) : Continuous (entropyRate a) :=
  continuous_entropyRate.comp (Continuous.prodMk_right a)

private lemma continuous_entropyRate_left (b : ℝ) : Continuous (fun a ↦ entropyRate a b) :=
  continuous_entropyRate.comp (Continuous.prodMk_left b)

private lemma hasDerivAt_entropyRate_right {a b : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hab : a < b) (hb1 : b < 1) :
    HasDerivAt (entropyRate a)
      (a * (Real.log b + Real.log (1 - 2 * a + a * b) - Real.log a - 2 * Real.log (1 - b))) b := by
  have hb0 : 0 < b := ha.trans hab
  have h1b : 0 < 1 - b := sub_pos.mpr hb1
  have hquad : 0 < 1 - 2 * a + a * b := by
    rw [show 1 - 2 * a + a * b = (1 - a) ^ 2 + a * (b - a) by ring]
    have := sub_pos.mpr ha1; have := sub_pos.mpr hab; positivity
  have heq : entropyRate a = fun t : ℝ ↦
      (-a * Real.log a) * t - 2 * (1 - a) * Real.log (1 - a) +
        a * (t * Real.log t) + (2 * a * (1 - t)) * Real.log (1 - t) +
        (1 - 2 * a + a * t) * Real.log (1 - 2 * a + a * t) := by ext t; rw [entropyRate_def]; ring
  rw [heq]
  have hd1 := (hasDerivAt_id' b).const_mul (-a * Real.log a)
  have hd2 := hasDerivAt_const b (2 * (1 - a) * Real.log (1 - a))
  have hd3 := (Real.hasDerivAt_mul_log hb0.ne').const_mul a
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) b := (hasDerivAt_id' b).const_sub 1
  have hd4 := (hsub.const_mul (2 * a)).fun_mul (hsub.log h1b.ne')
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 - 2 * a + a * t) a b :=
    (((hasDerivAt_id' b).const_mul a).const_add (1 - 2 * a)).congr_deriv (by ring)
  have hd5 := hlin.fun_mul (hlin.log hquad.ne')
  refine ((((hd1.fun_sub hd2).fun_add hd3).fun_add hd4).fun_add hd5).congr_deriv ?_
  rw [mul_div_cancel₀ _ hquad.ne', show (2 * a * (1 - b)) * (-1 / (1 - b)) = -2 * a by
    have := h1b.ne'; field_simp]; ring

/-- For $0 < a \le c < 1$, the rate function $b \mapsto H(a, b)$ attains its minimum on $[c, 1]$
at the left endpoint $b = c$. -/
theorem entropyRate_ge_left {a c b : ℝ} (ha : 0 < a) (hac : a ≤ c) (hc : c < 1)
    (hb : b ∈ Set.Icc c 1) : entropyRate a c ≤ entropyRate a b := by
  have hsub : 0 ≤ entropyRate a b - entropyRate a c := by
    refine nonneg_of_hasDerivAt_nonneg (fun t ↦ entropyRate a t - entropyRate a c)
      hb.1 (sub_self _)
      (((continuous_entropyRate_right a).sub continuous_const).continuousOn) fun ξ hξ ↦ ?_
    have haξ : a < ξ := hac.trans_lt hξ.1
    have hξ1 : ξ < 1 := hξ.2.trans_le hb.2
    refine ⟨_, (hasDerivAt_entropyRate_right ha (hac.trans_lt hc) haξ hξ1).sub_const _, ?_⟩
    have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ1
    have hquad : 0 < 1 - 2 * a + a * ξ := by
      rw [show 1 - 2 * a + a * ξ = (1 - a) ^ 2 + a * (ξ - a) by ring]
      have := sub_pos.mpr (hac.trans_lt hc); have := sub_pos.mpr haξ; positivity
    have hlog_lhs : Real.log a + 2 * Real.log (1 - ξ) = Real.log (a * (1 - ξ) ^ 2) := by
      rw [Real.log_mul ha.ne' (pow_ne_zero 2 h1ξ.ne'), Real.log_pow]; ring
    have hlog_rhs : Real.log ξ + Real.log (1 - 2 * a + a * ξ) =
        Real.log (ξ * (1 - 2 * a + a * ξ)) := (Real.log_mul (ha.trans haξ).ne' hquad.ne').symm
    have hle_log : Real.log (a * (1 - ξ) ^ 2) ≤ Real.log (ξ * (1 - 2 * a + a * ξ)) :=
      Real.log_le_log (by positivity)
        (by linarith [show ξ * (1 - 2 * a + a * ξ) - a * (1 - ξ) ^ 2 = ξ - a by ring])
    exact mul_nonneg ha.le (by linarith)
  linarith

private lemma neg_log_four_fifths_bounds :
    (0.22313 : ℝ) < -Real.log (4 / 5) ∧ -Real.log (4 / 5) < (0.223145 : ℝ) := by
  let P : ℝ → ℝ := fun x ↦ x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4 + x ^ 5 / 5
  let P' : ℝ → ℝ := fun x ↦ 1 + x + x ^ 2 + x ^ 3 + x ^ 4
  have hP_deriv : ∀ x : ℝ, HasDerivAt P (P' x) x := fun x ↦ by
    dsimp [P, P']
    exact (((((hasDerivAt_id' x).fun_add ((hasDerivAt_pow 2 x).div_const 2)).fun_add
      ((hasDerivAt_pow 3 x).div_const 3)).fun_add ((hasDerivAt_pow 4 x).div_const 4)).fun_add
      ((hasDerivAt_pow 5 x).div_const 5)).congr_deriv (by ring)
  have hlog_deriv : ∀ x : ℝ, x < 1 →
      HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t)) (1 / (1 - x)) x := fun x hx ↦
    (((hasDerivAt_id' x).const_sub 1).log (sub_pos.mpr hx).ne').neg.congr_deriv (by ring)
  have hcont_log : ContinuousOn (fun t : ℝ ↦ -Real.log (1 - t)) (Set.Icc 0 (1 / 5)) :=
    fun x hx ↦ (hlog_deriv x (by linarith [hx.2])).continuousAt.continuousWithinAt
  have hcont_P : Continuous P := by dsimp [P]; fun_prop
  have hlow : 0 ≤ -Real.log (1 - (1 / 5 : ℝ)) - P (1 / 5) := by
    refine nonneg_of_hasDerivAt_nonneg (fun x ↦ -Real.log (1 - x) - P x)
      (by norm_num) (by norm_num [P]) (hcont_log.sub hcont_P.continuousOn) fun x hx ↦ ?_
    refine ⟨_, (hlog_deriv x (by linarith [hx.2])).fun_sub (hP_deriv x), ?_⟩
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hx0 : 0 < x := hx.1
    rw [show 1 / (1 - x) - P' x = x ^ 5 / (1 - x) by dsimp [P']; field_simp; ring]; positivity
  let Q : ℝ → ℝ := fun x ↦ P x + (5 / 24 : ℝ) * x ^ 6
  have hcont_Q : Continuous Q := by dsimp [Q, P]; fun_prop
  have hhigh : 0 ≤ Q (1 / 5) - (-Real.log (1 - (1 / 5 : ℝ))) := by
    refine nonneg_of_hasDerivAt_nonneg (fun x ↦ Q x - (-Real.log (1 - x)))
      (by norm_num) (by norm_num [Q, P]) (hcont_Q.continuousOn.sub hcont_log) fun x hx ↦ ?_
    have hQ_deriv : HasDerivAt Q (P' x + (5 / 4 : ℝ) * x ^ 5) x :=
      ((hP_deriv x).fun_add ((hasDerivAt_pow 6 x).const_mul (5 / 24))).congr_deriv (by ring)
    refine ⟨_, hQ_deriv.fun_sub (hlog_deriv x (by linarith [hx.2])), ?_⟩
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hx5 : 0 < 1 - 5 * x := by linarith [hx.2]
    have hx0 : 0 < x := hx.1
    rw [show P' x + (5 / 4 : ℝ) * x ^ 5 - 1 / (1 - x) =
      x ^ 5 * (1 - 5 * x) / (4 * (1 - x)) by dsimp [P']; field_simp; ring]; positivity
  rw [show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num] at hlow hhigh
  have hP1 : (0.22313 : ℝ) < P (1 / 5) := by norm_num [P]
  have hP2 : Q (1 / 5) < (0.223145 : ℝ) := by norm_num [Q, P]
  exact ⟨by linarith, by linarith⟩

private lemma log_five_eq : Real.log 5 = 2 * Real.log 2 - Real.log (4 / 5) := by
  rw [show (5 : ℝ) = 2 ^ 2 / (4 / 5) by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow]; norm_num

private lemma log_five_lt_tight : Real.log 5 < 1.60946 := by
  rw [log_five_eq]; linarith [Real.log_two_lt_d9, neg_log_four_fifths_bounds.2]

/-- Numerical lower bound $\log 5 > 1.6094$. -/
theorem log_five_gt : (1.6094 : ℝ) < Real.log 5 := by
  rw [log_five_eq]; linarith [Real.log_two_gt_d9, neg_log_four_fifths_bounds.1]

/-- Numerical upper bound $\log 5 < 1.6095$. -/
theorem log_five_lt : Real.log 5 < (1.6095 : ℝ) := by linarith [log_five_lt_tight]

/-- Numerical positivity bound $0.0094 < \log 5 - 8 / 5$ for the exponent constant. -/
theorem log_five_sub_eight_fifths_gt : (0.0094 : ℝ) < Real.log 5 - 8 / 5 := by
  linarith [log_five_gt]

private noncomputable def diagRate (t : ℝ) : ℝ :=
  (Real.log 5 / 5) * t ^ 2 - 2 * (1 - t / 5) * Real.log (1 - t / 5) +
    (2 / 5) * (t - t ^ 2) * Real.log (1 - t) +
    (1 - 2 * t / 5 + t ^ 2 / 5) * Real.log (1 - 2 * t / 5 + t ^ 2 / 5)

private noncomputable def diagRateD1 (t : ℝ) : ℝ :=
  (2 * Real.log 5 / 5) * t + (2 / 5) * Real.log (1 - t / 5) +
    (2 / 5) * (1 - 2 * t) * Real.log (1 - t) +
    ((-2 + 2 * t) / 5) * Real.log (1 - 2 * t / 5 + t ^ 2 / 5)

private noncomputable def diagRateD2 (t : ℝ) : ℝ :=
  2 * Real.log 5 / 5 - (4 / 5) * Real.log (1 - t) +
    (2 / 5) * Real.log (1 - 2 * t / 5 + t ^ 2 / 5) -
    2 / (5 * (5 - t)) + 2 / (5 * (1 - t)) - 16 / (5 * (5 - 2 * t + t ^ 2))

private noncomputable def diagRateD3 (t : ℝ) : ℝ :=
  4 / (5 * (1 - t)) + 4 * (t - 1) / (5 * (5 - 2 * t + t ^ 2)) -
    2 / (5 * (5 - t) ^ 2) + 2 / (5 * (1 - t) ^ 2) +
    32 * (t - 1) / (5 * (5 - 2 * t + t ^ 2) ^ 2)

private lemma entropyRate_div_five_eq_diagRate {c : ℝ} (hc : 0 ≤ c) :
    entropyRate (c / 5) c = diagRate c := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp [entropyRate_def, diagRate]
  · rw [entropyRate_def, diagRate, Real.log_div hpos.ne' (by norm_num),
      show 1 - 2 * (c / 5) + c / 5 * c = 1 - 2 * c / 5 + c ^ 2 / 5 by ring]; ring

private lemma quad_pos (t : ℝ) : 0 < 5 - 2 * t + t ^ 2 := by
  rw [show 5 - 2 * t + t ^ 2 = (t - 1) ^ 2 + 4 by ring]; positivity

private lemma quad_div_five_pos (t : ℝ) : 0 < 1 - 2 * t / 5 + t ^ 2 / 5 := by
  rw [show 1 - 2 * t / 5 + t ^ 2 / 5 = (5 - 2 * t + t ^ 2) / 5 by ring]
  exact div_pos (quad_pos t) (by norm_num)

private lemma hasDerivAt_quad_div_five (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 1 - 2 * x / 5 + x ^ 2 / 5) ((-2 + 2 * t) / 5) t :=
  ((((hasDerivAt_id' t).const_mul 2).div_const 5).const_sub 1 |>.fun_add
    ((hasDerivAt_pow 2 t).div_const 5)).congr_deriv (by ring)

private lemma hasDerivAt_diagRate {t : ℝ} (ht : t < 1) :
    HasDerivAt diagRate (diagRateD1 t) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht
  have h5t : 0 < 1 - t / 5 := by linarith
  have hqt : 0 < 1 - 2 * t / 5 + t ^ 2 / 5 := quad_div_five_pos t
  have hd1 := (hasDerivAt_pow 2 t).const_mul (Real.log 5 / 5)
  have hlin5 : HasDerivAt (fun x : ℝ ↦ 1 - x / 5) (-1 / 5) t :=
    (((hasDerivAt_id' t).div_const 5).const_sub 1).congr_deriv (by ring)
  have hd2 := (hlin5.const_mul 2).fun_mul (hlin5.log h5t.ne')
  have hd3 := (((hasDerivAt_id' t).fun_sub (hasDerivAt_pow 2 t)).const_mul (2 / 5)).fun_mul
    (((hasDerivAt_id' t).const_sub 1).log h1t.ne')
  have hd4 := (hasDerivAt_quad_div_five t).fun_mul ((hasDerivAt_quad_div_five t).log hqt.ne')
  refine (((hd1.fun_sub hd2).fun_add hd3).fun_add hd4).congr_deriv ?_
  dsimp [diagRateD1]
  have := h1t.ne'; have := h5t.ne'; have : 5 - t ≠ 0 := by linarith
  have := hqt.ne'; have := (quad_pos t).ne'; field_simp; ring

private lemma hasDerivAt_diagRateD1 {t : ℝ} (ht : t < 1) :
    HasDerivAt diagRateD1 (diagRateD2 t) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht
  have h5t : 0 < 1 - t / 5 := by linarith
  have hqt : 0 < 1 - 2 * t / 5 + t ^ 2 / 5 := quad_div_five_pos t
  have hd1 := (hasDerivAt_id' t).const_mul (2 * Real.log 5 / 5)
  have hd2 := (((hasDerivAt_id' t).div_const 5).const_sub 1 |>.log h5t.ne').const_mul (2 / 5)
  have hd3 := ((((hasDerivAt_id' t).const_mul 2).const_sub 1).const_mul (2 / 5)).fun_mul
    (((hasDerivAt_id' t).const_sub 1).log h1t.ne')
  have hd4 := ((((hasDerivAt_id' t).const_mul 2).const_add (-2)).div_const 5).fun_mul
    ((hasDerivAt_quad_div_five t).log hqt.ne')
  refine (((hd1.fun_add hd2).fun_add hd3).fun_add hd4).congr_deriv ?_
  dsimp [diagRateD2]
  have := h1t.ne'; have := h5t.ne'; have : 5 - t ≠ 0 := by linarith
  have := hqt.ne'; have := (quad_pos t).ne'; field_simp; ring

private lemma hasDerivAt_diagRateD2 {t : ℝ} (ht : t < 1) :
    HasDerivAt diagRateD2 (diagRateD3 t) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht
  have h5t' : 0 < 5 - t := by linarith
  have hqt : 0 < 1 - 2 * t / 5 + t ^ 2 / 5 := quad_div_five_pos t
  have hqt' : 0 < 5 - 2 * t + t ^ 2 := quad_pos t
  have hd1 := hasDerivAt_const t (2 * Real.log 5 / 5)
  have hd2 := (((hasDerivAt_id' t).const_sub 1).log h1t.ne').const_mul (4 / 5)
  have hd3 := ((hasDerivAt_quad_div_five t).log hqt.ne').const_mul (2 / 5)
  have hd4 := (hasDerivAt_const t (2 : ℝ)).fun_div
    (((hasDerivAt_id' t).const_sub 5).const_mul 5) (by positivity)
  have hd5 := (hasDerivAt_const t (2 : ℝ)).fun_div
    (((hasDerivAt_id' t).const_sub 1).const_mul 5) (by positivity)
  have hd6 := (hasDerivAt_const t (16 : ℝ)).fun_div
    (((((hasDerivAt_id' t).const_mul 2).const_sub 5).fun_add (hasDerivAt_pow 2 t)).const_mul 5)
    (by positivity)
  refine (((((hd1.fun_sub hd2).fun_add hd3).fun_sub hd4).fun_add hd5).fun_sub hd6).congr_deriv ?_
  dsimp [diagRateD3]
  have := h1t.ne'; have := h5t'.ne'; have := hqt.ne'; have := hqt'.ne'; field_simp; ring

private lemma diagRateD3_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (96 / 125 : ℝ) ≤ diagRateD3 t := by
  have hu : 0 < 1 - t := sub_pos.mpr ht1
  have h5t : 0 < 5 - t := by linarith
  have hqt : 0 < 5 - 2 * t + t ^ 2 := quad_pos t
  have hid : diagRateD3 t - 96 / 125 =
      (32 * t * (3 * (1 - t) ^ 7 + 27 * (1 - t) ^ 6 + 99 * (1 - t) ^ 5 +
        291 * (1 - t) ^ 4 + 798 * (1 - t) ^ 3 + 1232 * (1 - t) ^ 2 + 1400 * (1 - t) + 400)) /
        (125 * (5 - t) ^ 2 * (1 - t) ^ 2 * (5 - 2 * t + t ^ 2) ^ 2) := by
    dsimp [diagRateD3]; set q := 5 - 2 * t + t ^ 2 with hq_def
    have := hqt.ne'; have := hu.ne'; have := h5t.ne'; field_simp; rw [hq_def]; ring
  have hnn : 0 ≤ diagRateD3 t - 96 / 125 := by rw [hid]; positivity
  linarith

/-- Cubic Taylor lower bound on $H(c / 5, c)$ across all $c \in [0, 1)$:
$H(c / 5, c) \ge (\frac{\log 5}{5} - \frac{4}{25}) c^2 + \frac{16}{125} c^3$. -/
theorem entropyRate_div_five_ge_cubic {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1) :
    (Real.log 5 / 5 - 4 / 25) * c ^ 2 + (16 / 125) * c ^ 3 ≤ entropyRate (c / 5) c := by
  rw [entropyRate_div_five_eq_diagRate hc.1]
  have hcont0 : ContinuousOn diagRate (Set.Icc 0 c) := fun x hx ↦
    (hasDerivAt_diagRate (hx.2.trans_lt hc.2)).continuousAt.continuousWithinAt
  have hcont1 : ContinuousOn diagRateD1 (Set.Icc 0 c) := fun x hx ↦
    (hasDerivAt_diagRateD1 (hx.2.trans_lt hc.2)).continuousAt.continuousWithinAt
  have hcont2 : ContinuousOn diagRateD2 (Set.Icc 0 c) := fun x hx ↦
    (hasDerivAt_diagRateD2 (hx.2.trans_lt hc.2)).continuousAt.continuousWithinAt
  let a₂ : ℝ := Real.log 5 / 5 - 4 / 25
  have hh2 : ∀ t ∈ Set.Icc 0 c, 0 ≤ diagRateD2 t - (2 * a₂ + (96 / 125) * t) := fun t ht ↦ by
    refine nonneg_of_hasDerivAt_nonneg (fun y ↦ diagRateD2 y - (2 * a₂ + (96 / 125) * y))
      ht.1 (by dsimp [diagRateD2, a₂]; norm_num; ring)
      ((hcont2.mono (Set.Icc_subset_Icc_right ht.2)).sub
        (by fun_prop : Continuous fun y : ℝ ↦ 2 * a₂ + (96 / 125) * y).continuousOn) fun x hx ↦ ?_
    have hx1 : x < 1 := by linarith [hx.2, ht.2, hc.2]
    exact ⟨_, (hasDerivAt_diagRateD2 hx1).fun_sub
      ((((hasDerivAt_id' x).const_mul (96 / 125)).const_add (2 * a₂)).congr_deriv (by ring)),
      sub_nonneg.mpr (diagRateD3_ge hx.1.le hx1)⟩
  have hh1 : ∀ t ∈ Set.Icc 0 c, 0 ≤ diagRateD1 t - (2 * a₂ * t + (48 / 125) * t ^ 2) :=
      fun t ht ↦ by
    refine nonneg_of_hasDerivAt_nonneg (fun y ↦ diagRateD1 y - (2 * a₂ * y + (48 / 125) * y ^ 2))
      ht.1 (by dsimp [diagRateD1]; norm_num)
      ((hcont1.mono (Set.Icc_subset_Icc_right ht.2)).sub
        (by fun_prop : Continuous fun y : ℝ ↦ 2 * a₂ * y + (48 / 125) * y ^ 2).continuousOn)
      fun x hx ↦ ?_
    have hx1 : x < 1 := by linarith [hx.2, ht.2, hc.2]
    exact ⟨_, (hasDerivAt_diagRateD1 hx1).fun_sub
      ((((hasDerivAt_id' x).const_mul (2 * a₂)).fun_add
        ((hasDerivAt_pow 2 x).const_mul (48 / 125))).congr_deriv (by ring)),
      hh2 x ⟨hx.1.le, hx.2.le.trans ht.2⟩⟩
  have hh0 : 0 ≤ diagRate c - (a₂ * c ^ 2 + (16 / 125) * c ^ 3) := by
    refine nonneg_of_hasDerivAt_nonneg (fun y ↦ diagRate y - (a₂ * y ^ 2 + (16 / 125) * y ^ 3))
      hc.1 (by dsimp [diagRate]; norm_num)
      (hcont0.sub
        (by fun_prop : Continuous fun y : ℝ ↦ a₂ * y ^ 2 + (16 / 125) * y ^ 3).continuousOn)
      fun x hx ↦ ⟨_, (hasDerivAt_diagRate (hx.2.trans hc.2)).fun_sub
        ((((hasDerivAt_pow 2 x).const_mul a₂).fun_add
          ((hasDerivAt_pow 3 x).const_mul (16 / 125))).congr_deriv (by ring)),
        hh1 x ⟨hx.1.le, hx.2.le⟩⟩
  dsimp [a₂] at hh0; linarith

/-- For every $c \in [56 / 1000, 1)$, the linear-exponent threshold
$\log(1 + (\log 5 - 8 / 5) c) \le H(c / 5, c)$ holds unconditionally. -/
theorem log_one_add_linear_le_entropyRate_of_ge {c : ℝ} (hc : c ∈ Set.Ico (56 / 1000 : ℝ) 1) :
    Real.log (1 + (Real.log 5 - 8 / 5) * c) ≤ entropyRate (c / 5) c := by
  have hc0 : (0 : ℝ) < c := by linarith [hc.1]
  have hcub := entropyRate_div_five_ge_cubic ⟨hc0.le, hc.2⟩
  have hl5_gt := log_five_gt
  have hl5_lt := log_five_lt_tight
  have hpos : 0 < 1 + (Real.log 5 - 8 / 5) * c :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by linarith) hc0.le)
  have hm1 : (1.6094 / 5 - 4 / 25) * (56 / 1000) ≤ (Real.log 5 / 5 - 4 / 25) * c :=
    mul_le_mul (by linarith) hc.1 (by norm_num) (by linarith)
  have hm2 : (56 / 1000 : ℝ) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by norm_num) hc.1 2
  have hslope : Real.log 5 - 8 / 5 ≤ (Real.log 5 / 5 - 4 / 25) * c + (16 / 125) * c ^ 2 := by
    linarith
  have hlin_cub := mul_le_mul_of_nonneg_right hslope hc0.le
  rw [show ((Real.log 5 / 5 - 4 / 25) * c + (16 / 125) * c ^ 2) * c =
    (Real.log 5 / 5 - 4 / 25) * c ^ 2 + (16 / 125) * c ^ 3 by ring] at hlin_cub
  linarith [Real.log_le_sub_one_of_pos hpos]

/-! ### Asymptotic Lower Bound on $A(d, k, c)$ and Sharp Repairs -/

private noncomputable def binEnt (p : ℝ) : ℝ :=
  -p * Real.log p - (1 - p) * Real.log (1 - p)

private lemma continuous_binEnt : Continuous binEnt := by
  have heq : binEnt = fun p : ℝ ↦ -(p * Real.log p) - (1 - p) * Real.log (1 - p) := by
    ext p; dsimp [binEnt]; ring
  have hc1 : Continuous (fun p : ℝ ↦ p * Real.log p) := Real.continuous_mul_log
  have hc2 : Continuous (fun p : ℝ ↦ (1 - p) * Real.log (1 - p)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  rw [heq]; fun_prop

private lemma log_choose_le_mul_binEnt {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : ℓ ≤ m) :
    Real.log (m.choose ℓ : ℝ) ≤ (m : ℝ) * binEnt ((ℓ : ℝ) / (m : ℝ)) := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · simp [binEnt]
  rcases eq_or_lt_of_le hℓ with rfl | hℓlt
  · have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ0
    simp [binEnt, div_self hℓ_ne]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hℓ0)
  let p : ℝ := (ℓ : ℝ) / (m : ℝ)
  have hp0 : 0 < p := div_pos hℓ_pos hm_pos
  have hp1 : 0 < 1 - p := by dsimp [p]; rw [sub_pos, div_lt_one hm_pos]; exact_mod_cast hℓlt
  have hbinom : ∑ i ∈ Finset.range (m + 1), p ^ i * (1 - p) ^ (m - i) * (m.choose i : ℝ) = 1 := by
    rw [← add_pow p (1 - p) m, add_sub_cancel, one_pow]
  have hterm : p ^ ℓ * (1 - p) ^ (m - ℓ) * (m.choose ℓ : ℝ) ≤ 1 :=
    (Finset.single_le_sum (f := fun i ↦ p ^ i * (1 - p) ^ (m - i) * (m.choose i : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega))).trans hbinom.le
  have hc_pos : (0 : ℝ) < (m.choose ℓ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hℓlt.le)
  have hlog := Real.log_le_log (by positivity) hterm
  rw [Real.log_one, Real.log_mul (by positivity) hc_pos.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  have hℓ_eq : (ℓ : ℝ) = (m : ℝ) * p := by dsimp [p]; field_simp
  have hmℓ_eq : ((m - ℓ : ℕ) : ℝ) = (m : ℝ) * (1 - p) := by
    rw [Nat.cast_sub hℓlt.le]; dsimp [p]; field_simp
  rw [hℓ_eq, hmℓ_eq] at hlog
  change Real.log (m.choose ℓ : ℝ) ≤ (m : ℝ) * (-p * Real.log p - (1 - p) * Real.log (1 - p))
  linarith

private lemma binEnt_sub_eq_entropyRate {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb1 : b ≤ 1) (hquad : 0 < 1 - 2 * a + a * b) :
    binEnt a - (a * binEnt b + (1 - a) * binEnt (a * (1 - b) / (1 - a))) =
      entropyRate a b := by
  rcases eq_or_lt_of_le hb1 with rfl | hblt
  · simp [binEnt, entropyRate_def, show 1 - 2 * a + a = 1 - a by ring]; ring
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have h1b : 0 < 1 - b := sub_pos.mpr hblt
  have h1q_eq : 1 - a * (1 - b) / (1 - a) = (1 - 2 * a + a * b) / (1 - a) := by
    have := h1a.ne'; field_simp; ring
  dsimp [binEnt]
  rw [entropyRate_def, h1q_eq, Real.log_div (mul_pos ha0 h1b).ne' h1a.ne',
    Real.log_mul ha0.ne' h1b.ne', Real.log_div hquad.ne' h1a.ne']
  have := h1a.ne'; field_simp; ring

/-- Linear-scale lower bound $\log A(d, \lfloor (c / 5) d \rfloor, c) \gtrapprox d H(c / 5, c)$
for every $c \in (0, 1)$. -/
theorem linearGeApprox_log_hypergraphBound {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    LinearGeApprox (fun d ↦ Real.log (hypergraphBound d ⌊(c / 5) * (d : ℝ)⌋₊ c))
      (fun d ↦ (d : ℝ) * entropyRate (c / 5) c) := by
  let k : ℕ → ℕ := fun d ↦ ⌊(c / 5) * (d : ℝ)⌋₊
  have ha0 : 0 < c / 5 := by linarith [hc.1]
  have ha1 : c / 5 < 1 := by linarith [hc.2]
  have hk_approx : LinearApprox (fun d ↦ (k d : ℝ)) (fun d ↦ (c / 5) * (d : ℝ)) := by
    rw [linearApprox_iff_tendsto_div]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((tendsto_const_nhds (x := (-1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with d hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      exact div_le_div_of_nonneg_right (by linarith [Nat.sub_one_lt_floor ((c / 5) * (d : ℝ))])
        hd_pos.le
    · filter_upwards [eventually_ge_atTop 1] with d hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      exact div_nonpos_of_nonpos_of_nonneg
        (by linarith [Nat.floor_le (by positivity : 0 ≤ (c / 5) * (d : ℝ))]) hd_pos.le
  have hd_approx : LinearApprox (fun d : ℕ ↦ (d : ℝ)) (fun d : ℕ ↦ 1 * (d : ℝ)) := by
    simpa using LinearApprox.refl (fun d : ℕ ↦ (d : ℝ))
  have hchoose_approx : LinearApprox (fun d ↦ Real.log (d.choose (k d) : ℝ))
      (fun d ↦ (d : ℝ) * binEnt (c / 5)) := by
    simpa [binEnt] using linearApprox_log_choose_le_one ha0 ha1 le_rfl hd_approx hk_approx
  have had_tendsto : Tendsto (fun d : ℕ ↦ (k d : ℝ) / (d : ℝ)) atTop (nhds (c / 5)) := by
    have hsum := (linearApprox_iff_tendsto_div.mp hk_approx).add (tendsto_const_nhds (x := c / 5))
    refine Tendsto.congr' ?_ (by simpa using hsum)
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp; ring
  let errSeq : ℕ → ℝ := fun d ↦
    (Real.log (d.choose (k d) : ℝ) - (d : ℝ) * binEnt (c / 5)) / (d : ℝ) +
      (binEnt (c / 5) - binEnt ((k d : ℝ) / (d : ℝ))) +
      (entropyRate ((k d : ℝ) / (d : ℝ)) c - entropyRate (c / 5) c) -
      Real.log (d + 1 : ℝ) / (d : ℝ)
  have herr_tendsto : Tendsto errSeq atTop (nhds 0) := by
    have h1 := linearApprox_iff_tendsto_div.mp hchoose_approx
    have h2 : Tendsto (fun d : ℕ ↦ binEnt (c / 5) - binEnt ((k d : ℝ) / (d : ℝ)))
        atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := binEnt (c / 5))).sub
        ((continuous_binEnt.tendsto (c / 5)).comp had_tendsto)
    have h3 : Tendsto (fun d : ℕ ↦ entropyRate ((k d : ℝ) / (d : ℝ)) c - entropyRate (c / 5) c)
        atTop (nhds 0) := by
      simpa using (((continuous_entropyRate_left c).tendsto (c / 5)).comp had_tendsto).sub
        (tendsto_const_nhds (x := entropyRate (c / 5) c))
    simpa [errSeq] using ((h1.add h2).add h3).sub log_add_one_div_tendsto_zero
  rw [linearGeApprox_iff]
  intro δ hδ
  filter_upwards [herr_tendsto.eventually (lt_mem_nhds (neg_lt_zero.mpr hδ)),
    eventually_ge_atTop (⌈10 / c⌉₊ + 2)] with d herr hd_ge
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcd_ge : 10 ≤ c * (d : ℝ) := by
    have h1 : (⌈10 / c⌉₊ : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : ⌈10 / c⌉₊ ≤ d)
    have h2 : 10 ≤ (⌈10 / c⌉₊ : ℝ) * c := (div_le_iff₀ hc.1).mp (Nat.le_ceil _)
    exact h2.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h1 hc.1.le)
  have hk_ge2 : 2 ≤ k d := Nat.le_floor (by linarith)
  have hk_pos : 1 ≤ k d := by omega
  have hk_le_cd : (k d : ℝ) ≤ (c / 5) * (d : ℝ) := Nat.floor_le (by positivity)
  have h2k_lt_d : 2 * k d < d := by
    have hc5 : (c / 5) * (d : ℝ) < (1 / 5) * (d : ℝ) :=
      mul_lt_mul_of_pos_right (by linarith [hc.2]) hd_pos
    exact_mod_cast (show (2 : ℝ) * (k d : ℝ) < (d : ℝ) by linarith)
  have hdk_pos : 1 ≤ d - k d := by omega
  have hceil_le : ⌈c * (k d : ℝ)⌉₊ ≤ k d :=
    Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) hc.2.le)
  let I := Finset.Icc ⌈c * (k d : ℝ)⌉₊ (k d)
  obtain ⟨j, hjI, hjmax⟩ := Finset.exists_max_image I
    (fun j ↦ (k d).choose j * (d - k d).choose (k d - j))
    ⟨k d, Finset.mem_Icc.mpr ⟨hceil_le, le_rfl⟩⟩
  rw [Finset.mem_Icc] at hjI
  have hdenom_le : (hypergraphDenom d (k d) c : ℝ) ≤
      (d + 1 : ℝ) * (((k d).choose j : ℝ) * ((d - k d).choose (k d - j) : ℝ)) := by
    have hnat : hypergraphDenom d (k d) c ≤
        (d + 1) * ((k d).choose j * (d - k d).choose (k d - j)) := by
      rw [hypergraphDenom_def]
      calc ∑ i ∈ I, (k d).choose i * (d - k d).choose (k d - i)
          ≤ ∑ _i ∈ I, (k d).choose j * (d - k d).choose (k d - j) := Finset.sum_le_sum hjmax
        _ = #I * ((k d).choose j * (d - k d).choose (k d - j)) := by simp
        _ ≤ (d + 1) * ((k d).choose j * (d - k d).choose (k d - j)) := by
            gcongr; rw [Nat.card_Icc]; omega
    exact_mod_cast hnat
  have hkj_le : k d - j ≤ d - k d := by omega
  have hprod_pos : (0 : ℝ) < ((k d).choose j : ℝ) * ((d - k d).choose (k d - j) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hjI.2)) (Nat.cast_pos.mpr (Nat.choose_pos hkj_le))
  have hdenom_pos : (0 : ℝ) < (hypergraphDenom d (k d) c : ℝ) :=
    Nat.cast_pos.mpr (hypergraphDenom_pos hc.2 hk_pos d)
  let ad : ℝ := (k d : ℝ) / (d : ℝ)
  let bd : ℝ := (j : ℝ) / (k d : ℝ)
  have had_pos : 0 < ad := div_pos (Nat.cast_pos.mpr hk_pos) hd_pos
  have had_le_c5 : ad ≤ c / 5 := (div_le_iff₀ hd_pos).mpr hk_le_cd
  have had_le_c : ad ≤ c := by linarith
  have had_lt1 : ad < 1 := by linarith [hc.2]
  have hbd_ge_c : c ≤ bd :=
    (le_div_iff₀ (Nat.cast_pos.mpr hk_pos)).mpr ((Nat.le_ceil _).trans (Nat.cast_le.mpr hjI.1))
  have hbd_le1 : bd ≤ 1 := (div_le_one (Nat.cast_pos.mpr hk_pos)).mpr (Nat.cast_le.mpr hjI.2)
  have hlog_kj := log_choose_le_mul_binEnt hk_pos hjI.2
  have hlog_dkj := log_choose_le_mul_binEnt hdk_pos hkj_le
  have harg_eq : ((k d - j : ℕ) : ℝ) / ((d - k d : ℕ) : ℝ) = ad * (1 - bd) / (1 - ad) := by
    rw [Nat.cast_sub hjI.2, Nat.cast_sub (by omega : k d ≤ d)]; dsimp [ad, bd]
    have hd0 : (d : ℝ) ≠ 0 := hd_pos.ne'
    have hkd0 : (k d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'
    have h1ad : 1 - (k d : ℝ) / (d : ℝ) ≠ 0 := sub_ne_zero.mpr had_lt1.ne'
    have hdk0 : (d : ℝ) - (k d : ℝ) ≠ 0 := by
      linarith [show (k d : ℝ) < (d : ℝ) by exact_mod_cast (by omega : k d < d)]
    field_simp
  rw [harg_eq] at hlog_dkj
  have hlog_prod : Real.log (((k d).choose j : ℝ) * ((d - k d).choose (k d - j) : ℝ)) ≤
      (d : ℝ) * (binEnt ad - entropyRate ad c) := by
    rw [Real.log_mul (Nat.cast_pos.mpr (Nat.choose_pos hjI.2)).ne'
      (Nat.cast_pos.mpr (Nat.choose_pos hkj_le)).ne']
    have hsum_le :
        (k d : ℝ) * binEnt bd + ((d - k d : ℕ) : ℝ) * binEnt (ad * (1 - bd) / (1 - ad)) =
          (d : ℝ) * (ad * binEnt bd + (1 - ad) * binEnt (ad * (1 - bd) / (1 - ad))) := by
      rw [Nat.cast_sub (by omega : k d ≤ d)]; dsimp [ad]
      have := hd_pos.ne'; field_simp
    have hquad_ad : 0 < 1 - 2 * ad + ad * bd := by
      have hnn : 0 ≤ ad * bd := mul_nonneg had_pos.le (hc.1.le.trans hbd_ge_c)
      linarith [hc.2]
    have hd_id : (d : ℝ) * (ad * binEnt bd + (1 - ad) * binEnt (ad * (1 - bd) / (1 - ad))) =
        (d : ℝ) * binEnt ad - (d : ℝ) * entropyRate ad bd := by
      rw [← binEnt_sub_eq_entropyRate had_pos had_lt1 hbd_le1 hquad_ad]; ring
    have hdmul : (d : ℝ) * entropyRate ad c ≤ (d : ℝ) * entropyRate ad bd :=
      mul_le_mul_of_nonneg_left (entropyRate_ge_left had_pos had_le_c hc.2 ⟨hbd_ge_c, hbd_le1⟩)
        hd_pos.le
    linarith
  have hlog_denom : Real.log (hypergraphDenom d (k d) c : ℝ) ≤
      Real.log (d + 1 : ℝ) + (d : ℝ) * (binEnt ad - entropyRate ad c) := by
    calc Real.log (hypergraphDenom d (k d) c : ℝ)
        ≤ Real.log ((d + 1 : ℝ) * (((k d).choose j : ℝ) * ((d - k d).choose (k d - j) : ℝ))) :=
          Real.log_le_log hdenom_pos hdenom_le
      _ = Real.log (d + 1 : ℝ) +
          Real.log (((k d).choose j : ℝ) * ((d - k d).choose (k d - j) : ℝ)) :=
          Real.log_mul (by positivity) hprod_pos.ne'
      _ ≤ Real.log (d + 1 : ℝ) + (d : ℝ) * (binEnt ad - entropyRate ad c) := by linarith
  have hlog_bound : (d : ℝ) * errSeq d ≤
      Real.log (hypergraphBound d (k d) c) - (d : ℝ) * entropyRate (c / 5) c := by
    rw [hypergraphBound_def,
      Real.log_div (Nat.cast_pos.mpr (Nat.choose_pos (by omega : k d ≤ d))).ne' hdenom_pos.ne']
    have hexpand : (d : ℝ) * errSeq d =
        Real.log (d.choose (k d) : ℝ) - Real.log (d + 1 : ℝ) -
          (d : ℝ) * (binEnt ad - entropyRate ad c) - (d : ℝ) * entropyRate (c / 5) c := by
      dsimp [errSeq, ad]; have := hd_pos.ne'; field_simp; ring
    linarith
  linarith [mul_lt_mul_of_pos_left herr hd_pos]

private lemma eventually_exists_hypergraphBound_ge_of_le_entropyRate {c B B' : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hB0 : 0 < B)
    (hHB : Real.log B ≤ entropyRate (c / 5) c) (hB' : |B'| < B) :
    ∀ᶠ d : ℕ in Filter.atTop, ∃ k : ℕ, 1 ≤ k ∧ k ≤ d ∧ B' ^ d ≤ hypergraphBound d k c := by
  let M : ℝ := max |B'| (B / 2)
  have hM_pos : 0 < M := lt_of_lt_of_le (half_pos hB0) (le_max_right _ _)
  have hM_lt : M < B := max_lt hB' (half_lt_self hB0)
  let δ₀ : ℝ := Real.log B - Real.log M
  have hδ₀ : 0 < δ₀ := sub_pos.mpr (Real.log_lt_log hM_pos hM_lt)
  filter_upwards [(linearGeApprox_iff.mp (linearGeApprox_log_hypergraphBound hc)) δ₀ hδ₀,
    eventually_ge_atTop (⌈5 / c⌉₊ + 1)] with d hd_approx hd_ge
  let kd : ℕ := ⌊(c / 5) * (d : ℝ)⌋₊
  have hc_pos : 0 < c := hc.1
  have hkd_pos : 1 ≤ kd := by
    have h1 : 5 ≤ (⌈5 / c⌉₊ : ℝ) * c := (div_le_iff₀ hc_pos).mp (Nat.le_ceil _)
    have h2 : (⌈5 / c⌉₊ : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : ⌈5 / c⌉₊ ≤ d)
    have h3 : 5 ≤ c * (d : ℝ) :=
      h1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 hc_pos.le)
    exact Nat.le_floor (by linarith)
  have hkd_le : kd ≤ d := by
    have hle : (kd : ℝ) ≤ (d : ℝ) := (Nat.floor_le (by positivity)).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg d) (by linarith [hc.2]))
    exact_mod_cast hle
  have hlog_gt : Real.log (M ^ d) < Real.log (hypergraphBound d kd c) := by
    rw [Real.log_pow]; dsimp [δ₀] at hd_approx
    linarith [mul_le_mul_of_nonneg_left hHB (Nat.cast_nonneg (α := ℝ) d)]
  have hpow_lt : M ^ d < hypergraphBound d kd c :=
    (Real.log_lt_log_iff (pow_pos hM_pos d) (hypergraphBound_pos hc.2 hkd_pos hkd_le)).mp hlog_gt
  have hB'_pow : B' ^ d ≤ M ^ d :=
    (le_abs_self _).trans ((abs_pow B' d).le.trans
      (pow_le_pow_left₀ (abs_nonneg B') (le_max_left _ _) d))
  exact ⟨kd, hkd_pos, hkd_le, hB'_pow.trans hpow_lt.le⟩

/-- First sharp repair of the asymptotic hypergraph size bound: for any $c \in (0, 1)$ satisfying
$\log(1 + (\log 5 - 8 / 5) c) \le H(c / 5, c)$ (which holds for all $c \in [56 / 1000, 1)$ by
`log_one_add_linear_le_entropyRate_of_ge`) and any $\delta > 0$ with
$-(1 + (\log 5 - 8 / 5) c) < 1 + (\log 5 - 8 / 5 - \delta) c$, every sufficiently large $d$ admits
$1 \le k \le d$ with $A(d, k, c) \ge (1 + (\log 5 - 8 / 5 - \delta) c)^d$. -/
theorem eventually_exists_hypergraphBound_ge_linear {c δ : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hH : Real.log (1 + (Real.log 5 - 8 / 5) * c) ≤ entropyRate (c / 5) c) (hδ : 0 < δ)
    (hlow : -(1 + (Real.log 5 - 8 / 5) * c) < 1 + (Real.log 5 - 8 / 5 - δ) * c) :
    ∀ᶠ d : ℕ in Filter.atTop, ∃ k : ℕ,
      1 ≤ k ∧ k ≤ d ∧ (1 + (Real.log 5 - 8 / 5 - δ) * c) ^ d ≤ hypergraphBound d k c := by
  have hl5_pos : 0 < Real.log 5 - 8 / 5 := by linarith [log_five_sub_eight_fifths_gt]
  have hB0 : 0 < 1 + (Real.log 5 - 8 / 5) * c := by linarith [mul_pos hl5_pos hc.1]
  have habs : |1 + (Real.log 5 - 8 / 5 - δ) * c| < 1 + (Real.log 5 - 8 / 5) * c :=
    abs_lt.mpr ⟨hlow, by linarith [mul_pos hδ hc.1]⟩
  exact eventually_exists_hypergraphBound_ge_of_le_entropyRate hc hB0 hH habs

/-- Second sharp repair of the asymptotic hypergraph size bound, valid across the entire interval
$c \in (0, 1)$: for any $c \in (0, 1)$ and $\delta > 0$ with
$-(1 + (\frac{\log 5}{5} - \frac{4}{25}) c^2) < 1 + (\frac{\log 5}{5} - \frac{4}{25} - \delta)
c^2$, every sufficiently large $d$ admits $1 \le k \le d$ with
$A(d, k, c) \ge (1 + (\frac{\log 5}{5} - \frac{4}{25} - \delta) c^2)^d$. -/
theorem eventually_exists_hypergraphBound_ge_quadratic {c δ : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : 0 < δ)
    (hlow : -(1 + (Real.log 5 / 5 - 4 / 25) * c ^ 2) <
      1 + (Real.log 5 / 5 - 4 / 25 - δ) * c ^ 2) :
    ∀ᶠ d : ℕ in Filter.atTop, ∃ k : ℕ, 1 ≤ k ∧ k ≤ d ∧
      (1 + (Real.log 5 / 5 - 4 / 25 - δ) * c ^ 2) ^ d ≤ hypergraphBound d k c := by
  have hB0 : 0 < 1 + (Real.log 5 / 5 - 4 / 25) * c ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (by linarith [log_five_gt]) (sq_nonneg c))
  have hHB : Real.log (1 + (Real.log 5 / 5 - 4 / 25) * c ^ 2) ≤ entropyRate (c / 5) c := by
    have hc3 : 0 ≤ (16 / 125) * c ^ 3 := by have := hc.1; positivity
    linarith [Real.log_le_sub_one_of_pos hB0, entropyRate_div_five_ge_cubic ⟨hc.1.le, hc.2⟩]
  have habs : |1 + (Real.log 5 / 5 - 4 / 25 - δ) * c ^ 2| <
      1 + (Real.log 5 / 5 - 4 / 25) * c ^ 2 :=
    abs_lt.mpr ⟨hlow, by linarith [mul_pos hδ (sq_pos_of_pos hc.1)]⟩
  exact eventually_exists_hypergraphBound_ge_of_le_entropyRate hc hB0 hHB habs

/-! ### Counterexamples to the Literal Statement of Proposition 3.3 -/

private lemma neg_mul_log_le_half {x : ℝ} (hx : 0 < x) : -x * Real.log x ≤ 1 / 2 := by
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / (Real.exp 1 * x))
  rw [one_div, Real.log_inv, Real.log_mul hexp_pos.ne' hx.ne', Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hx.le
  have hsimp : x * (Real.exp 1 * x)⁻¹ = 1 / Real.exp 1 := by
    have := hx.ne'; have := hexp_pos.ne'; field_simp
  have hinv_le : 1 / Real.exp 1 ≤ 1 / 2 :=
    one_div_le_one_div_of_le zero_lt_two (by linarith [Real.add_one_le_exp (1 : ℝ)])
  rw [mul_sub, mul_one, hsimp] at hmul
  linarith

private lemma neg_two_one_sub_mul_log_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    -2 * (1 - a) * Real.log (1 - a) ≤ 2 * a - a ^ 2 := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (2 * t - t ^ 2) + 2 * (1 - t) * Real.log (1 - t))
      (Set.Icc 0 a) := by
    have hc2 : Continuous (fun t : ℝ ↦ (1 - t) * Real.log (1 - t)) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    exact (by fun_prop : Continuous fun t : ℝ ↦
      (2 * t - t ^ 2) + 2 * ((1 - t) * Real.log (1 - t))).continuousOn.congr fun t _ ↦ by ring
  have hnn : 0 ≤ (2 * a - a ^ 2) + 2 * (1 - a) * Real.log (1 - a) := by
    refine nonneg_of_hasDerivAt_nonneg
      (fun t ↦ (2 * t - t ^ 2) + 2 * (1 - t) * Real.log (1 - t)) ha0 (by simp) hcont fun t ht ↦ ?_
    have h1t : 0 < 1 - t := by linarith [ht.2, ha1]
    have hd1 : HasDerivAt (fun x : ℝ ↦ 2 * x - x ^ 2) (2 - 2 * t) t :=
      (((hasDerivAt_id' t).const_mul 2).fun_sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := (hasDerivAt_id' t).const_sub 1
    have hd2 : HasDerivAt (fun x : ℝ ↦ 2 * (1 - x) * Real.log (1 - x))
        (-2 * Real.log (1 - t) - 2) t :=
      ((hsub.const_mul 2).fun_mul (hsub.log h1t.ne')).congr_deriv (by
        have := h1t.ne'; field_simp; ring)
    exact ⟨_, hd1.fun_add hd2, by linarith [Real.log_le_sub_one_of_pos h1t]⟩
  linarith

private lemma log_one_sub_le_quad {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log (1 - u) ≤ -u - u ^ 2 / 2 := by
  have hlog_deriv : ∀ t : ℝ, t < 1 →
      HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - t)) t := fun t ht ↦
    ((hasDerivAt_id' t).const_sub 1).log (sub_pos.mpr ht).ne'
  have hcont_log : ContinuousOn (fun x : ℝ ↦ Real.log (1 - x)) (Set.Icc 0 u) :=
    fun t ht ↦ (hlog_deriv t (ht.2.trans_lt hu1)).continuousAt.continuousWithinAt
  have hnn : 0 ≤ -u - u ^ 2 / 2 - Real.log (1 - u) := by
    refine nonneg_of_hasDerivAt_nonneg (fun t ↦ -t - t ^ 2 / 2 - Real.log (1 - t))
      hu0 (by simp)
      ((by fun_prop : Continuous fun t : ℝ ↦ -t - t ^ 2 / 2).continuousOn.sub hcont_log)
      fun t ht ↦ ?_
    have h1t : 0 < 1 - t := by linarith [ht.2, hu1]
    have hd1 : HasDerivAt (fun x : ℝ ↦ -x - x ^ 2 / 2) (-1 - t) t :=
      ((hasDerivAt_id' t).neg.fun_sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring)
    refine ⟨_, hd1.fun_sub (hlog_deriv t (by linarith [ht.2, hu1])), ?_⟩
    have hid : -1 - t - (-1 / (1 - t)) = t ^ 2 / (1 - t) := by have := h1t.ne'; field_simp; ring
    rw [hid]; positivity
  linarith

private lemma entropyRate_small_c_lt {a b : ℝ} (ha0 : 0 < a) (ha_ub : a < 1 / 95)
    (hb_lb : 1 / 100 ≤ b) (hb_ub : b ≤ 101 / 10000) :
    entropyRate a b < 7 / 100000 := by
  have hb0 : 0 < b := by linarith
  have ha1 : a < 1 := by linarith
  have h1b : 0 < 1 - b := by linarith
  have hab_pos : 0 < a * b := mul_pos ha0 hb0
  have hab_lt : a * b < a := mul_lt_of_lt_one_right ha0 (by linarith)
  let u : ℝ := 2 * a - a * b
  have hu0 : 0 < u := by dsimp [u]; linarith
  have hu_le_2a : u ≤ 2 * a := by dsimp [u]; linarith
  have hu_ub : u < 2 / 95 := by linarith
  have hu1 : u < 1 := by linarith
  have hterm1 : -a * b * Real.log a + a * b * Real.log b ≤ b ^ 2 / 2 := by
    have hhalf := neg_mul_log_le_half (div_pos ha0 hb0)
    rw [Real.log_div ha0.ne' hb0.ne'] at hhalf
    have hmul := mul_le_mul_of_nonneg_left hhalf (sq_nonneg b)
    have hid : b ^ 2 * (-(a / b) * (Real.log a - Real.log b)) =
        -a * b * Real.log a + a * b * Real.log b := by have := hb0.ne'; field_simp; ring
    linarith
  have hterm2 : -2 * (1 - a) * Real.log (1 - a) ≤ 2 * a - a ^ 2 :=
    neg_two_one_sub_mul_log_le ha0.le ha1
  have hterm3 : 2 * a * (1 - b) * Real.log (1 - b) ≤ -2 * a * b + 2 * a * b ^ 2 := by
    have hlog1b : Real.log (1 - b) ≤ -b := by linarith [Real.log_le_sub_one_of_pos h1b]
    have hm := mul_le_mul_of_nonneg_left hlog1b (by positivity : 0 ≤ 2 * a * (1 - b))
    linarith [show 2 * a * (1 - b) * (-b) = -2 * a * b + 2 * a * b ^ 2 by ring]
  have hterm4 : (1 - u) * Real.log (1 - u) ≤ -(2 * a - a * b) + u ^ 2 / 2 + u ^ 3 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left (log_one_sub_le_quad hu0.le hu1) (sub_nonneg.mpr hu1.le)
    linarith [show (1 - u) * (-u - u ^ 2 / 2) = -(2 * a - a * b) + u ^ 2 / 2 + u ^ 3 / 2 by
      dsimp [u]; ring]
  have hu2_le : u ^ 2 ≤ 4 * a ^ 2 := by
    calc u ^ 2 ≤ (2 * a) ^ 2 := pow_le_pow_left₀ hu0.le hu_le_2a 2
      _ = 4 * a ^ 2 := by ring
  have hu3_le : u ^ 3 ≤ (8 / 95) * a ^ 2 := by
    calc u ^ 3 = u * u ^ 2 := by ring
      _ ≤ (2 / 95) * (4 * a ^ 2) := mul_le_mul hu_ub.le hu2_le (sq_nonneg u) (by positivity)
      _ = (8 / 95) * a ^ 2 := by ring
  have ha2_le : a ^ 2 ≤ (1 / 95) * a := by
    calc a ^ 2 = a * a := sq a
      _ ≤ (1 / 95) * a := mul_le_mul_of_nonneg_right ha_ub.le ha0.le
  have hab_ge : (1 / 100) * a ≤ a * b := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hb_lb ha0.le
  have hb_sq : b ^ 2 ≤ (101 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ hb0.le hb_ub 2
  have hab2_le : 2 * a * b ^ 2 ≤ (2 * (101 / 10000 : ℝ) ^ 2) * a := by
    calc 2 * a * b ^ 2 = (2 * a) * b ^ 2 := by ring
      _ ≤ (2 * a) * (101 / 10000 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hb_sq (by positivity)
      _ = (2 * (101 / 10000 : ℝ) ^ 2) * a := by ring
  have hsum_eq : entropyRate a b =
      (-a * b * Real.log a + a * b * Real.log b) + (-2 * (1 - a) * Real.log (1 - a)) +
        (2 * a * (1 - b) * Real.log (1 - b)) + (1 - u) * Real.log (1 - u) := by
    rw [entropyRate_def]; dsimp [u]
    rw [show 1 - (2 * a - a * b) = 1 - 2 * a + a * b by ring]; ring
  rw [hsum_eq]; linarith

private lemma vandermonde_sum_choose {d k : ℕ} (hkd : k ≤ d) :
    ∑ j ∈ Finset.range (k + 1), k.choose j * (d - k).choose (k - j) = d.choose k := by
  have hv := Nat.add_choose_eq k (d - k) k
  rw [Nat.add_sub_of_le hkd, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ k.choose i * (d - k).choose j)] at hv
  exact hv.symm

private lemma hypergraphBound_le_add_one_of_large_k {d k : ℕ} (hd : 200000 ≤ d)
    (hkd : k ≤ d) (hk_large : d ≤ 95 * k) :
    hypergraphBound d k (1 / 100) ≤ (d + 1 : ℝ) := by
  let m : ℕ := ⌈(1 / 100 : ℝ) * (k : ℝ)⌉₊
  let T : ℕ → ℕ := fun j ↦ k.choose j * (d - k).choose (k - j)
  have hk_ge : 2105 ≤ k := by omega
  have hm_le_k : m ≤ k := Nat.ceil_le.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hstep : ∀ j < m, T j ≤ T (j + 1) := by
    intro j hjm
    have hjk : j < k := hjm.trans_le hm_le_k
    by_cases hlt : d - k < k - j
    · dsimp [T]; rw [Nat.choose_eq_zero_of_lt hlt, mul_zero]; exact Nat.zero_le _
    · push Not at hlt
      let q : ℕ := (d + j + 1) - 2 * k
      have h1 := Nat.choose_succ_right_eq k j
      have h2 := Nat.choose_succ_right_eq (d - k) (k - (j + 1))
      rw [show k - (j + 1) + 1 = k - j by omega,
        show (d - k) - (k - (j + 1)) = q by dsimp [q]; omega] at h2
      have hmul_eq : T j * ((k - j) * (k - j)) = T (j + 1) * ((j + 1) * q) := by
        dsimp [T]
        calc k.choose j * (d - k).choose (k - j) * ((k - j) * (k - j))
            = (k.choose j * (k - j)) * ((d - k).choose (k - j) * (k - j)) := by ring
          _ = (k.choose (j + 1) * (j + 1)) *
              ((d - k).choose (k - (j + 1)) * q) := by rw [← h1, ← h2]
          _ = k.choose (j + 1) * (d - k).choose (k - (j + 1)) * ((j + 1) * q) := by ring
      have hj_lt_r : (j : ℝ) < (1 / 100 : ℝ) * (k : ℝ) := Nat.lt_ceil.mp hjm
      have hineq_r : ((j + 1 : ℕ) : ℝ) * (q : ℝ) ≤ ((k - j : ℕ) : ℝ) * ((k - j : ℕ) : ℝ) := by
        have hcast2 : (q : ℝ) = (d : ℝ) - 2 * (k : ℝ) + (j : ℝ) + 1 := by
          dsimp [q]; rw [Nat.cast_sub (by omega : 2 * k ≤ d + j + 1)]; push_cast; ring
        rw [Nat.cast_sub hjk.le, hcast2, Nat.cast_add, Nat.cast_one]
        have h95 : (d : ℝ) ≤ 95 * (k : ℝ) := by exact_mod_cast hk_large
        have hk_r : (2105 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
        have hm1 : ((j : ℝ) + 1) * ((d : ℝ) + 2) ≤
            ((1 / 100 : ℝ) * (k : ℝ) + 1) * (95 * (k : ℝ) + 2) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        have hprod : 0 ≤ ((k : ℝ) - 2000) * ((k : ℝ) + 139) :=
          mul_nonneg (by linarith) (by positivity)
        have hid1 : ((k : ℝ) - (j : ℝ)) * ((k : ℝ) - (j : ℝ)) -
            ((j : ℝ) + 1) * ((d : ℝ) - 2 * (k : ℝ) + (j : ℝ) + 1) =
            ((k : ℝ) + 1) ^ 2 - ((j : ℝ) + 1) * ((d : ℝ) + 2) := by ring
        have hid2 : ((k : ℝ) + 1) ^ 2 -
            ((1 / 100 : ℝ) * (k : ℝ) + 1) * (95 * (k : ℝ) + 2) =
            (1 / 20) * (((k : ℝ) - 2000) * ((k : ℝ) + 139)) + (3 / 100) * (k : ℝ) + 13899 := by
          ring
        linarith
      have hineq_n : (j + 1) * q ≤ (k - j) * (k - j) := by exact_mod_cast hineq_r
      have hpos_B : 0 < (j + 1) * q := Nat.mul_pos (Nat.succ_pos j) (by dsimp [q]; omega)
      exact Nat.le_of_mul_le_mul_right
        ((Nat.mul_le_mul_left (T j) hineq_n).trans hmul_eq.le) hpos_B
  have hle_m : ∀ j ≤ m, T j ≤ T m := by
    have haux : ∀ j t, j + t ≤ m → T j ≤ T (j + t) := by
      intro j t; induction t with
      | zero => intro _; simp
      | succ t ih => intro hjt; exact (ih (by omega)).trans (hstep (j + t) (by omega))
    intro j hjm; obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hjm
    simpa [← ht] using haux j t (by omega)
  have hall_le_denom : ∀ j ∈ Finset.range (k + 1), T j ≤ hypergraphDenom d k (1 / 100) := by
    intro j hj; rw [Finset.mem_range] at hj; rw [hypergraphDenom_def]
    by_cases hjm : j ≤ m
    · exact (hle_m j hjm).trans (Finset.single_le_sum (f := T) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_Icc.mpr ⟨le_rfl, hm_le_k⟩))
    · exact Finset.single_le_sum (f := T) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hchoose_le : d.choose k ≤ (d + 1) * hypergraphDenom d k (1 / 100) := by
    rw [← vandermonde_sum_choose hkd]
    calc ∑ j ∈ Finset.range (k + 1), T j
        ≤ ∑ _j ∈ Finset.range (k + 1), hypergraphDenom d k (1 / 100) :=
          Finset.sum_le_sum hall_le_denom
      _ = (k + 1) * hypergraphDenom d k (1 / 100) := by simp
      _ ≤ (d + 1) * hypergraphDenom d k (1 / 100) := by gcongr
  have hdenom_pos : (0 : ℝ) < (hypergraphDenom d k (1 / 100) : ℝ) :=
    Nat.cast_pos.mpr (hypergraphDenom_pos (by norm_num) (by omega) d)
  rw [hypergraphBound_def, div_le_iff₀ hdenom_pos]; exact_mod_cast hchoose_le

private lemma mul_binEnt_sub_le_log_choose {m ℓ : ℕ} (hℓ0 : 1 ≤ ℓ) (hℓm : ℓ < m) :
    (m : ℝ) * binEnt ((ℓ : ℝ) / (m : ℝ)) - 2 * (Real.log (m + 1 : ℝ) + 2) ≤
      Real.log (m.choose ℓ : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ0
  have hmℓ_pos : (0 : ℝ) < ((m - ℓ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1p : 1 - (ℓ : ℝ) / (m : ℝ) = ((m - ℓ : ℕ) : ℝ) / (m : ℝ) := by
    rw [Nat.cast_sub hℓm.le]; have := hm_pos.ne'; field_simp
  have hid : Real.log (m.choose ℓ : ℝ) - (m : ℝ) * binEnt ((ℓ : ℝ) / (m : ℝ)) =
      stirlingErr m - stirlingErr ℓ - stirlingErr (m - ℓ) := by
    rw [log_choose_eq_factorial hℓm.le]; dsimp [binEnt, stirlingErr]
    rw [h1p, Real.log_div hℓ_pos.ne' hm_pos.ne', Real.log_div hmℓ_pos.ne' hm_pos.ne',
      Nat.cast_sub hℓm.le]
    have := hm_pos.ne'; field_simp; ring
  have hem : 0 ≤ stirlingErr m := stirlingErr_nonneg m
  have heℓ : stirlingErr ℓ ≤ Real.log (m + 1 : ℝ) + 2 := (stirlingErr_le ℓ).trans (by gcongr)
  have hemℓ : stirlingErr (m - ℓ) ≤ Real.log (m + 1 : ℝ) + 2 :=
    (stirlingErr_le (m - ℓ)).trans (by have := Nat.sub_le m ℓ; gcongr)
  linarith

private lemma choose_le_succ_pow (d : ℕ) : ∀ k : ℕ, d.choose k ≤ (d + 1) ^ k
  | 0 => by simp
  | k + 1 => by
    have hmul : d.choose (k + 1) * (k + 1) ≤ (d + 1) ^ (k + 1) * (k + 1) := by
      rw [Nat.choose_succ_right_eq, pow_succ]
      calc d.choose k * (d - k)
          ≤ (d + 1) ^ k * (d + 1) := Nat.mul_le_mul (choose_le_succ_pow d k) (by omega)
        _ ≤ (d + 1) ^ k * (d + 1) * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)

/-- Pointwise small-$c$ upper bound on $A(d, k, 1 / 100)$: for all sufficiently large $d$ and
every integer $k \ge 1$, $A(d, k, 1 / 100) < (1 + (\log 5 - 8 / 5 - 1 / 1000) / 100)^d$. -/
theorem eventually_hypergraphBound_lt_small_c :
    ∀ᶠ d : ℕ in Filter.atTop, ∀ k : ℕ, 1 ≤ k →
      hypergraphBound d k (1 / 100) <
        (1 + (Real.log 5 - 8 / 5 - 1 / 1000) * (1 / 100)) ^ d := by
  let B : ℝ := 1 + (Real.log 5 - 8 / 5 - 1 / 1000) * (1 / 100)
  have hB_gt : (1 + 84 / 1000000 : ℝ) < B := by dsimp [B]; linarith [log_five_gt]
  have hB_pos : 0 < B := by linarith
  have hlogB_gt : (8 / 100000 : ℝ) < Real.log B := by
    let x : ℝ := 1 + 84 / 1000000
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < x⁻¹)
    rw [Real.log_inv] at h1
    have h2 : (8 / 100000 : ℝ) < 1 - x⁻¹ := by norm_num [x]
    linarith [Real.log_lt_log (by positivity) hB_gt]
  filter_upwards [log_add_one_div_tendsto_zero.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000000000)),
    eventually_ge_atTop 1000000] with d hlog_div hd_ge k hk
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_r : (1000000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge
  have hlog_d1 : Real.log (d + 1 : ℝ) < (d : ℝ) / 1000000000 := by
    rwa [div_lt_iff₀ hd_pos, one_div_mul_eq_div] at hlog_div
  have hd_logB : (d : ℝ) * (8 / 100000) < (d : ℝ) * Real.log B :=
    mul_lt_mul_of_pos_left hlogB_gt hd_pos
  by_cases hkd : d < k
  · rw [hypergraphBound_def, Nat.choose_eq_zero_of_lt hkd, Nat.cast_zero, zero_div]
    exact pow_pos hB_pos d
  push Not at hkd
  have hA_pos : 0 < hypergraphBound d k (1 / 100) := hypergraphBound_pos (by norm_num) hk hkd
  suffices hlog_lt : Real.log (hypergraphBound d k (1 / 100)) < Real.log (B ^ d) by
    exact (Real.log_lt_log_iff hA_pos (pow_pos hB_pos d)).mp hlog_lt
  rw [Real.log_pow]
  by_cases hk_small : k ≤ 10000
  · have hlog_le : Real.log (hypergraphBound d k (1 / 100)) ≤ (k : ℝ) * Real.log (d + 1 : ℝ) := by
      have hden1 : (1 : ℝ) ≤ (hypergraphDenom d k (1 / 100) : ℝ) :=
        Nat.one_le_cast.mpr (hypergraphDenom_pos (by norm_num) hk d)
      have hch_pow : (d.choose k : ℝ) ≤ (d + 1 : ℝ) ^ k := by
        exact_mod_cast choose_le_succ_pow d k
      have hA_le : hypergraphBound d k (1 / 100) ≤ (d + 1 : ℝ) ^ k := by
        rw [hypergraphBound_def]; exact (div_le_self (Nat.cast_nonneg _) hden1).trans hch_pow
      simpa [Real.log_pow] using Real.log_le_log hA_pos hA_le
    have hk_r : (k : ℝ) ≤ 10000 := by exact_mod_cast hk_small
    have hmul_k : (k : ℝ) * Real.log (d + 1 : ℝ) ≤ 10000 * Real.log (d + 1 : ℝ) :=
      mul_le_mul_of_nonneg_right hk_r (Real.log_nonneg (by linarith))
    linarith
  push Not at hk_small
  by_cases hk_large : d ≤ 95 * k
  · have hlog_le := Real.log_le_log hA_pos
      (hypergraphBound_le_add_one_of_large_k (by omega) hkd hk_large)
    linarith
  push Not at hk_large
  let j : ℕ := ⌈(1 / 100 : ℝ) * (k : ℝ)⌉₊
  have hk_r : (10001 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_small
  have hj_ge_r : (1 / 100 : ℝ) * (k : ℝ) ≤ (j : ℝ) := Nat.le_ceil _
  have hj_lt_r : (j : ℝ) < (1 / 100 : ℝ) * (k : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hj_pos : 1 ≤ j := by exact_mod_cast (show (1 : ℝ) ≤ (j : ℝ) by linarith)
  have hjk : j < k := by exact_mod_cast (show (j : ℝ) < (k : ℝ) by linarith)
  have hkj_pos : 1 ≤ k - j := by omega
  have hkj_lt : k - j < d - k := by omega
  let ad : ℝ := (k : ℝ) / (d : ℝ)
  let bd : ℝ := (j : ℝ) / (k : ℝ)
  have had0 : 0 < ad := div_pos (by positivity) hd_pos
  have had_ub : ad < 1 / 95 := by
    dsimp [ad]; rw [div_lt_iff₀ hd_pos]
    linarith [show (95 * k : ℝ) < (d : ℝ) by exact_mod_cast hk_large]
  have had1 : ad < 1 := by linarith
  have hbd_lb : 1 / 100 ≤ bd := by
    dsimp [bd]; rwa [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))]
  have hbd_ub : bd ≤ 101 / 10000 := by
    dsimp [bd]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))]; linarith
  have hbd1 : bd ≤ 1 := by linarith
  have hH_lt : entropyRate ad bd < 7 / 100000 := entropyRate_small_c_lt had0 had_ub hbd_lb hbd_ub
  have hden_ge : k.choose j * (d - k).choose (k - j) ≤ hypergraphDenom d k (1 / 100) := by
    rw [hypergraphDenom_def]
    exact Finset.single_le_sum (f := fun i ↦ k.choose i * (d - k).choose (k - i))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, hjk.le⟩)
  have hch1 := mul_binEnt_sub_le_log_choose hj_pos hjk
  have hch2 := mul_binEnt_sub_le_log_choose hkj_pos hkj_lt
  have harg_eq : ((k - j : ℕ) : ℝ) / ((d - k : ℕ) : ℝ) = ad * (1 - bd) / (1 - ad) := by
    rw [Nat.cast_sub hjk.le, Nat.cast_sub hkd]; dsimp [ad, bd]
    have hd0 : (d : ℝ) ≠ 0 := hd_pos.ne'
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have h1ad : 1 - (k : ℝ) / (d : ℝ) ≠ 0 := sub_ne_zero.mpr had1.ne'
    have hdk0 : (d : ℝ) - (k : ℝ) ≠ 0 := by
      linarith [show (k : ℝ) < (d : ℝ) by exact_mod_cast (by omega : k < d)]
    field_simp
  rw [harg_eq] at hch2
  have hlog_k1 : Real.log (k + 1 : ℝ) ≤ Real.log (d + 1 : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hkd 1)
  have hlog_dk1 : Real.log ((d - k : ℕ) + 1 : ℝ) ≤ Real.log (d + 1 : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right (Nat.sub_le d k) 1)
  have hprod_pos : (0 : ℝ) < (k.choose j : ℝ) * ((d - k).choose (k - j) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hjk.le))
      (Nat.cast_pos.mpr (Nat.choose_pos hkj_lt.le))
  have hlog_den_ge :
      (d : ℝ) * (binEnt ad - entropyRate ad bd) - 4 * Real.log (d + 1 : ℝ) - 8 ≤
        Real.log (hypergraphDenom d k (1 / 100) : ℝ) := by
    have hle_log : Real.log ((k.choose j : ℝ) * ((d - k).choose (k - j) : ℝ)) ≤
        Real.log (hypergraphDenom d k (1 / 100) : ℝ) :=
      Real.log_le_log hprod_pos (by exact_mod_cast hden_ge)
    rw [Real.log_mul (Nat.cast_pos.mpr (Nat.choose_pos hjk.le)).ne'
      (Nat.cast_pos.mpr (Nat.choose_pos hkj_lt.le)).ne'] at hle_log
    have hsum_eq :
        (k : ℝ) * binEnt bd + ((d - k : ℕ) : ℝ) * binEnt (ad * (1 - bd) / (1 - ad)) =
          (d : ℝ) * (ad * binEnt bd + (1 - ad) * binEnt (ad * (1 - bd) / (1 - ad))) := by
      rw [Nat.cast_sub hkd]; dsimp [ad]; have := hd_pos.ne'; field_simp
    have hquad : 0 < 1 - 2 * ad + ad * bd := by
      have hnn : 0 ≤ ad * bd := mul_nonneg had0.le (by linarith)
      linarith
    have hid := binEnt_sub_eq_entropyRate had0 had1 hbd1 hquad
    have hd_id : (d : ℝ) * (ad * binEnt bd + (1 - ad) * binEnt (ad * (1 - bd) / (1 - ad))) =
        (d : ℝ) * (binEnt ad - entropyRate ad bd) := by rw [← hid]; ring
    linarith
  have hlog_num_le : Real.log (d.choose k : ℝ) ≤ (d : ℝ) * binEnt ad :=
    log_choose_le_mul_binEnt (by omega) hkd
  have hden_pos : (0 : ℝ) < (hypergraphDenom d k (1 / 100) : ℝ) :=
    Nat.cast_pos.mpr (hypergraphDenom_pos (by norm_num) hk d)
  have hd_H : (d : ℝ) * entropyRate ad bd < (d : ℝ) * (7 / 100000) :=
    mul_lt_mul_of_pos_left hH_lt hd_pos
  rw [hypergraphBound_def,
    Real.log_div (Nat.cast_pos.mpr (Nat.choose_pos hkd)).ne' hden_pos.ne']
  linarith

/-- Small-$c$ refutation of the linear exponential bound on $A(d, k, c)$: at
$c = 1 / 100 \in (0, 1)$ and $\delta = 1 / 1000 > 0$, it is false that eventually in $d$ there
exists $k \ge 1$ with $A(d, k, 1 / 100) \ge (1 + (\log 5 - 8 / 5 - 1 / 1000) / 100)^d$. -/
theorem not_eventually_exists_hypergraphBound_ge_small_c :
    ¬ ∀ᶠ d : ℕ in Filter.atTop, ∃ k : ℕ, 1 ≤ k ∧
      (1 + (Real.log 5 - 8 / 5 - 1 / 1000) * (1 / 100)) ^ d ≤
        hypergraphBound d k (1 / 100) := by
  intro hev
  obtain ⟨d, ⟨k, hk, hge⟩, hlt⟩ := (hev.and eventually_hypergraphBound_lt_small_c).exists
  linarith [hlt k hk]

/-- Unbounded-$\delta$ refutation of the linear exponential bound on $A(d, k, c)$: at
$c = 1 / 2 \in (0, 1)$ and $\delta = 10 > 0$, even dimensions $d = 2 m$ force
$(1 + (\log 5 - 8 / 5 - 10) / 2)^{2 m} > 9^m > 4^m \ge \binom{2 m}{k} \ge A(2 m, k, 1 / 2)$. -/
theorem not_eventually_exists_hypergraphBound_ge_unbounded_delta :
    ¬ ∀ᶠ d : ℕ in Filter.atTop, ∃ k : ℕ, 1 ≤ k ∧
      (1 + (Real.log 5 - 8 / 5 - 10) * (1 / 2)) ^ d ≤ hypergraphBound d k (1 / 2) := by
  intro hev
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let m : ℕ := N + 1
  obtain ⟨k, hk, hge⟩ := hN (2 * m) (by omega)
  have hch_le : (2 * m).choose k ≤ 2 ^ (2 * m) := by
    by_cases hlt : 2 * m < k
    · simp [Nat.choose_eq_zero_of_lt hlt]
    · rw [← Nat.sum_range_choose (2 * m)]
      exact Finset.single_le_sum (f := fun i ↦ (2 * m).choose i) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
  have hbound_le : hypergraphBound (2 * m) k (1 / 2) ≤ (2 : ℝ) ^ (2 * m) := by
    have hden : (1 : ℝ) ≤ (hypergraphDenom (2 * m) k (1 / 2) : ℝ) :=
      Nat.one_le_cast.mpr (hypergraphDenom_pos (by norm_num) hk (2 * m))
    rw [hypergraphBound_def]
    exact (div_le_self (Nat.cast_nonneg _) hden).trans (by exact_mod_cast hch_le)
  have hneg : (3 : ℝ) < -(1 + (Real.log 5 - 8 / 5 - 10) * (1 / 2)) := by linarith [log_five_lt]
  have hsq_gt : (2 : ℝ) ^ 2 < (1 + (Real.log 5 - 8 / 5 - 10) * (1 / 2)) ^ 2 := by
    calc (2 : ℝ) ^ 2 < 3 ^ 2 := by norm_num
      _ < (-(1 + (Real.log 5 - 8 / 5 - 10) * (1 / 2))) ^ 2 :=
          pow_lt_pow_left₀ hneg (by norm_num) two_ne_zero
      _ = (1 + (Real.log 5 - 8 / 5 - 10) * (1 / 2)) ^ 2 := neg_sq _
  have hpow_gt : (2 : ℝ) ^ (2 * m) <
      (1 + (Real.log 5 - 8 / 5 - 10) * (1 / 2)) ^ (2 * m) := by
    rw [pow_mul, pow_mul]
    exact pow_lt_pow_left₀ hsq_gt (by positivity) (by omega)
  linarith

end Papers.arxiv_2110_02415
