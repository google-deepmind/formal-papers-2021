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
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Hypergraph-Restricted Relative `r`-Primality, Local Euler Factors, and Convergence Helpers

This module formalizes the foundational definitions, reductions, local residue-tuple counts, and
analytic convergence helpers for Brian D. Sittinger and Vickie V. Chen, *The Density of Tuples
Restricted by Relatively `r`-Prime Conditions* (`arXiv:2106.14061v2`):

1. **Graph-wise relative primality**: `SimpleGraph.IsGraphRelativelyPrime` and extremal cases `⊥`
   and `⊤`.
2. **Relative `r`-primality in commutative rings and Dedekind domains**:
   `Ideal.IsRelativelyRPrime`, `Ideal.IsJWiseRelativelyRPrime`, and height-one prime spectrum
   characterizations on Dedekind domains that are not fields.
3. **Hypergraph-restricted relative `r`-primality and reductions**:
   `TauCeti.UniformHypergraph.IsRelativelyRPrime`, recovering graph-wise relative primality over `ℤ`
   at `r = 1` and `j`-wise relative `r`-primality on complete uniform hypergraphs.
4. **Independent set counts and local Euler factors**:
   `TauCeti.UniformHypergraph.indepSetCount` (`i_k(H)`) and
   `TauCeti.UniformHypergraph.localEulerFactor`, Bernoulli-weight representations, `[0, 1]` bounds,
   empty/complete/`1`-uniform evaluations, first-moment bounds, and Bernoulli lower bounds.
5. **Zero-component cylinder sets and analytic convergence helpers**:
   `TauCeti.UniformHypergraph.zeroIndepTupleSet` (`A_k`), residue-quotient cardinalities and
   normalized local Euler factor identities, periodic block-squeeze limit lemmas, and `[0, 1]`-
   valued infinite product convergence and positivity lemmas.

## Main declarations

- `Papers.arxiv_2106_14061.SimpleGraph.IsGraphRelativelyPrime`,
  `Papers.arxiv_2106_14061.SimpleGraph.isGraphRelativelyPrime_top_iff`,
  `Papers.arxiv_2106_14061.SimpleGraph.isRelativelyRPrime_toUniformHypergraph_int_iff`
- `Papers.arxiv_2106_14061.Ideal.IsRelativelyRPrime`,
  `Papers.arxiv_2106_14061.Ideal.isRelativelyRPrime_one_iff_span_eq_top`,
  `Papers.arxiv_2106_14061.Ideal.isRelativelyRPrime_iff_ne_bot`,
  `Papers.arxiv_2106_14061.Ideal.isRelativelyRPrime_iff_heightOneSpectrum`,
  `Papers.arxiv_2106_14061.Ideal.isRelativelyRPrime_iff_forall_not_mem_pow`,
  `Papers.arxiv_2106_14061.Ideal.IsJWiseRelativelyRPrime`
- `Papers.arxiv_2106_14061.UniformHypergraph.IsRelativelyRPrime`,
  `Papers.arxiv_2106_14061.UniformHypergraph.isRelativelyRPrime_iff_span_image`,
  `Papers.arxiv_2106_14061.UniformHypergraph.isRelativelyRPrime_iff_heightOneSpectrum`,
  `Papers.arxiv_2106_14061.UniformHypergraph.isRelativelyRPrime_complete_iff`
- `Papers.arxiv_2106_14061.UniformHypergraph.indepSetCount`,
  `Papers.arxiv_2106_14061.UniformHypergraph.indepSetCount_complete`,
  `Papers.arxiv_2106_14061.UniformHypergraph.localEulerFactor`,
  `Papers.arxiv_2106_14061.UniformHypergraph.localEulerFactor_eq_sum_bernoulliWeight`,
  `Papers.arxiv_2106_14061.UniformHypergraph.localEulerFactor_complete`,
  `Papers.arxiv_2106_14061.UniformHypergraph.localEulerFactor_one_uniform`,
  `Papers.arxiv_2106_14061.UniformHypergraph.one_sub_localEulerFactor_le`,
  `Papers.arxiv_2106_14061.UniformHypergraph.bernoulli_le_localEulerFactor`
- `Papers.arxiv_2106_14061.UniformHypergraph.zeroIndepTupleSet`,
  `Papers.arxiv_2106_14061.UniformHypergraph.mem_biUnion_zeroIndepTupleSet_iff`,
  `Papers.arxiv_2106_14061.UniformHypergraph.natCard_zeroIndepTupleSet`,
  `Papers.arxiv_2106_14061.UniformHypergraph.natCard_biUnion_zeroIndepTupleSet`,
  `Papers.arxiv_2106_14061.UniformHypergraph.natCard_biUnion_zeroIndepTupleSet_div`
- `Papers.arxiv_2106_14061.tendsto_div_mul_pow_atTop_of_periodic_mul`,
  `Papers.arxiv_2106_14061.tendsto_div_add_one_pow_atTop_of_periodic_mul_sub_one`,
  `Papers.arxiv_2106_14061.hasProd_ciInf_of_unit_interval`,
  `Papers.arxiv_2106_14061.multipliable_of_unit_interval`,
  `Papers.arxiv_2106_14061.tprod_eq_ciInf_of_unit_interval`,
  `Papers.arxiv_2106_14061.tprod_nonneg_of_unit_interval`,
  `Papers.arxiv_2106_14061.tprod_le_prod_of_unit_interval`,
  `Papers.arxiv_2106_14061.tendsto_prod_atTop_tprod_of_exhaustion`,
  `Papers.arxiv_2106_14061.tprod_pos_of_summable_one_sub`

## Source correspondence

- `main.tex` (`arXiv:2106.14061v2`):
  - Section 1, Definitions 1.1–1.4 and remarks (`main.tex` lines 57–83, 295–296):
    `SimpleGraph.IsGraphRelativelyPrime`, `Ideal.IsRelativelyRPrime`,
    `UniformHypergraph.IsRelativelyRPrime`, `Ideal.IsJWiseRelativelyRPrime`,
    `SimpleGraph.isRelativelyRPrime_toUniformHypergraph_int_iff`,
    `UniformHypergraph.isRelativelyRPrime_complete_iff`,
    `UniformHypergraph.indepSetCount`, `UniformHypergraph.indepSetCount_complete`.
  - Sections 2–3, Lemmas 2.2, 2.4, 3.2, 3.4, and Theorem 1.6 proof (`main.tex` lines 134–137,
    170–171, 221–223, 333–336, 363–364, 395–398, 429–434):
    `UniformHypergraph.localEulerFactor`,
    `UniformHypergraph.bernoulli_le_localEulerFactor`,
    `UniformHypergraph.zeroIndepTupleSet`, `tendsto_div_mul_pow_atTop_of_periodic_mul`,
    `hasProd_ciInf_of_unit_interval`, `tendsto_prod_atTop_tprod_of_exhaustion`.

## Formalization Notes

- In `arXiv:2106.14061v2`, the intermediate residue-tuple count displays for $A_k^{(\mathfrak{p})}$
  and $A_k^{(f)}$ (`main.tex` lines 171 and 364, echoed in lines 141, 176, 183, 205, 340, 367,
  373) include a superfluous factor $\mathfrak{N}(\mathfrak{p}^r)^k$ (respectively
  $(q^{r \deg f})^k$). Fixing the $k$-element zero-coordinate set in $Q^m$ leaves
  $(|Q| - 1)^{m - k}$ choices (`natCard_zeroIndepTupleSet`), and dividing by $|Q|^m$ yields the
  stated local Euler factor (`natCard_biUnion_zeroIndepTupleSet_div`).
-/

public section

namespace Papers.arxiv_2106_14061

open Finset Filter TauCeti.UniformHypergraph
open scoped Topology

/-! ### Graph-wise relative primality -/

namespace SimpleGraph

section GraphRelativelyPrime

variable {V : Type*}

/-- A vertex-labelled tuple `a : V → ℕ` is **`G`-wise relatively prime** with respect to a simple
graph `G : SimpleGraph V` if `Nat.Coprime (a i) (a j)` holds for every pair of adjacent vertices
`i` and `j` of `G`. -/
def IsGraphRelativelyPrime (G : _root_.SimpleGraph V) (a : V → ℕ) : Prop :=
  ∀ ⦃i j : V⦄, G.Adj i j → Nat.Coprime (a i) (a j)

/-- Definitional unfolding of `SimpleGraph.IsGraphRelativelyPrime`. -/
lemma isGraphRelativelyPrime_def (G : _root_.SimpleGraph V) (a : V → ℕ) :
    IsGraphRelativelyPrime G a = ∀ ⦃i j : V⦄, G.Adj i j → Nat.Coprime (a i) (a j) := by rfl

/-- Adjacency-wise characterization of `SimpleGraph.IsGraphRelativelyPrime`. -/
@[simp, grind =]
lemma isGraphRelativelyPrime_iff {G : _root_.SimpleGraph V} {a : V → ℕ} :
    IsGraphRelativelyPrime G a ↔ ∀ ⦃i j : V⦄, G.Adj i j → Nat.Coprime (a i) (a j) := by rfl

/-- Every tuple `a : V → ℕ` is vacuously `⊥`-wise relatively prime. -/
lemma isGraphRelativelyPrime_bot (a : V → ℕ) :
    IsGraphRelativelyPrime (⊥ : _root_.SimpleGraph V) a := by
  rw [isGraphRelativelyPrime_iff]; simp

/-- On the complete simple graph `⊤`, `G`-wise relative primality coincides with pairwise
coprimality on distinct vertices. -/
theorem isGraphRelativelyPrime_top_iff {a : V → ℕ} :
    IsGraphRelativelyPrime (⊤ : _root_.SimpleGraph V) a ↔
      Pairwise fun i j ↦ Nat.Coprime (a i) (a j) := by
  simp [Pairwise]

/-- `G`-wise relative primality is antitone with respect to subgraph inclusion. -/
lemma IsGraphRelativelyPrime.mono {G G' : _root_.SimpleGraph V} {a : V → ℕ} (h : G' ≤ G)
    (ha : IsGraphRelativelyPrime G a) : IsGraphRelativelyPrime G' a :=
  fun _ _ hadj ↦ ha (h hadj)

end GraphRelativelyPrime

end SimpleGraph

/-! ### Relative `r`-primality in commutative rings and Dedekind domains -/

namespace Ideal

section CommRing

variable {D V : Type*} [CommRing D]

/-- A tuple `β : V → D` of elements in a commutative ring `D` is **relatively `r`-prime** if no
`r`-th power `𝔭 ^ r` of a prime ideal `𝔭` of `D` divides the ideal `Ideal.span (Set.range β)`
generated by the entries of `β`. -/
def IsRelativelyRPrime (r : ℕ) (β : V → D) : Prop :=
  ∀ 𝔭 : Ideal D, 𝔭.IsPrime → ¬ 𝔭 ^ r ∣ Ideal.span (Set.range β)

/-- Definitional unfolding of `Ideal.IsRelativelyRPrime`. -/
lemma isRelativelyRPrime_def (r : ℕ) (β : V → D) :
    Ideal.IsRelativelyRPrime r β =
      ∀ 𝔭 : Ideal D, 𝔭.IsPrime → ¬ 𝔭 ^ r ∣ Ideal.span (Set.range β) := by rfl

/-- Prime-ideal non-divisibility characterization of `Ideal.IsRelativelyRPrime`. -/
@[simp, grind =]
lemma isRelativelyRPrime_iff {r : ℕ} {β : V → D} :
    Ideal.IsRelativelyRPrime r β ↔
      ∀ 𝔭 : Ideal D, 𝔭.IsPrime → ¬ 𝔭 ^ r ∣ Ideal.span (Set.range β) := by rfl

end CommRing

section JWiseCommRing

variable {V D : Type*} [CommRing D]

/-- A tuple `β : V → D` in a commutative ring `D` is **`j`-wise relatively `r`-prime** if the
restriction of `β` to every `j`-element subset of `V` is relatively `r`-prime. -/
def IsJWiseRelativelyRPrime (j r : ℕ) (β : V → D) : Prop :=
  ∀ e : Finset V, e.card = j → Ideal.IsRelativelyRPrime r (fun v : e ↦ β v.1)

/-- Definitional unfolding of `Ideal.IsJWiseRelativelyRPrime`. -/
lemma isJWiseRelativelyRPrime_def (j r : ℕ) (β : V → D) :
    Ideal.IsJWiseRelativelyRPrime j r β =
      ∀ e : Finset V, e.card = j → Ideal.IsRelativelyRPrime r (fun v : e ↦ β v.1) := by rfl

/-- Subset-wise characterization of `Ideal.IsJWiseRelativelyRPrime`. -/
@[simp, grind =]
lemma isJWiseRelativelyRPrime_iff {j r : ℕ} {β : V → D} :
    Ideal.IsJWiseRelativelyRPrime j r β ↔
      ∀ e : Finset V, e.card = j → Ideal.IsRelativelyRPrime r (fun v : e ↦ β v.1) := by rfl

end JWiseCommRing

section DedekindDomain

variable {D V : Type*} [CommRing D] [IsDedekindDomain D]

/-- At exponent `r = 1`, a tuple `β : V → D` in a Dedekind domain `D` is relatively `1`-prime if
and only if its entries generate the unit ideal `⊤`. -/
theorem isRelativelyRPrime_one_iff_span_eq_top {β : V → D} :
    Ideal.IsRelativelyRPrime 1 β ↔ Ideal.span (Set.range β) = ⊤ := by
  rw [isRelativelyRPrime_iff]
  refine ⟨fun h ↦ ?_, fun htop 𝔭 h𝔭 hdvd ↦ ?_⟩
  · by_contra hne
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal (Ideal.span (Set.range β)) hne
    exact h 𝔪 h𝔪.isPrime (by rw [pow_one, Ideal.dvd_iff_le]; exact hle)
  · rw [htop, pow_one, Ideal.dvd_iff_le, top_le_iff] at hdvd
    exact h𝔭.ne_top hdvd

/-- In a Dedekind domain `D` that is not a field, testing relative `r`-primality over all prime
ideals is equivalent to testing over all nonzero prime ideals. -/
theorem isRelativelyRPrime_iff_ne_bot (hD : ¬ IsField D) {r : ℕ} {β : V → D} :
    Ideal.IsRelativelyRPrime r β ↔
      ∀ 𝔭 : Ideal D, 𝔭.IsPrime → 𝔭 ≠ ⊥ → ¬ 𝔭 ^ r ∣ Ideal.span (Set.range β) := by
  rw [isRelativelyRPrime_iff]
  refine ⟨fun h 𝔭 h𝔭 _ ↦ h 𝔭 h𝔭, fun h 𝔭 h𝔭 ↦ ?_⟩
  by_cases hbot : 𝔭 = ⊥
  · subst hbot; intro hdvd
    obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal D
    have h𝔪_ne_bot : 𝔪 ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField h𝔪 hD
    have hpow_le : (⊥ : Ideal D) ^ r ≤ 𝔪 ^ r := by
      rcases r with _ | k
      · simp
      · rw [← Submodule.zero_eq_bot, zero_pow (Nat.succ_ne_zero k), Submodule.zero_eq_bot]
        exact bot_le
    exact h 𝔪 h𝔪.isPrime h𝔪_ne_bot
      (Ideal.dvd_iff_le.mpr ((Ideal.dvd_iff_le.mp hdvd).trans hpow_le))
  · exact h 𝔭 h𝔭 hbot

/-- In a Dedekind domain `D` that is not a field, `β : V → D` is relatively `r`-prime if and only
if no `r`-th power of a height-one prime ideal divides `Ideal.span (Set.range β)`. -/
theorem isRelativelyRPrime_iff_heightOneSpectrum (hD : ¬ IsField D) {r : ℕ} {β : V → D} :
    Ideal.IsRelativelyRPrime r β ↔
      ∀ 𝔭 : IsDedekindDomain.HeightOneSpectrum D,
        ¬ 𝔭.asIdeal ^ r ∣ Ideal.span (Set.range β) := by
  rw [isRelativelyRPrime_iff_ne_bot hD]
  exact ⟨fun h 𝔭 ↦ h 𝔭.asIdeal 𝔭.isPrime 𝔭.ne_bot, fun h 𝔭 h𝔭 hne ↦ h ⟨𝔭, h𝔭, hne⟩⟩

/-- In a Dedekind domain `D` that is not a field, `β : V → D` is relatively `r`-prime if and only
if for every height-one prime `𝔭`, not all coordinates of `β` lie in `𝔭.asIdeal ^ r`. -/
theorem isRelativelyRPrime_iff_forall_not_mem_pow (hD : ¬ IsField D) {r : ℕ} {β : V → D} :
    Ideal.IsRelativelyRPrime r β ↔
      ∀ 𝔭 : IsDedekindDomain.HeightOneSpectrum D, ¬ (∀ v : V, β v ∈ 𝔭.asIdeal ^ r) := by
  rw [isRelativelyRPrime_iff_heightOneSpectrum hD]
  refine forall_congr' fun 𝔭 ↦ not_congr ?_
  rw [Ideal.dvd_iff_le, Ideal.span_le, Set.range_subset_iff]; rfl

end DedekindDomain

end Ideal

/-! ### Hypergraph-wise relative `r`-primality and reductions -/

namespace UniformHypergraph

section HypergraphRelativelyRPrime

variable {j : ℕ} {V D : Type*} [CommRing D]

/-- A tuple `β : V → D` is **`H`-wise relatively `r`-prime** with respect to a `j`-uniform
hypergraph `H` on `V` if the restriction of `β` to every hyperedge `e ∈ H.edges` is relatively
`r`-prime. -/
def IsRelativelyRPrime (H : TauCeti.UniformHypergraph j V) (r : ℕ) (β : V → D) : Prop :=
  ∀ e ∈ H.edges, Ideal.IsRelativelyRPrime r (fun v : e ↦ β v.1)

/-- Definitional unfolding of `UniformHypergraph.IsRelativelyRPrime`. -/
lemma isRelativelyRPrime_def (H : TauCeti.UniformHypergraph j V) (r : ℕ) (β : V → D) :
    IsRelativelyRPrime H r β =
      ∀ e ∈ H.edges, Ideal.IsRelativelyRPrime r (fun v : e ↦ β v.1) := by rfl

/-- Hyperedge-wise characterization of `UniformHypergraph.IsRelativelyRPrime`. -/
@[simp, grind =]
lemma isRelativelyRPrime_iff {H : TauCeti.UniformHypergraph j V} {r : ℕ} {β : V → D} :
    IsRelativelyRPrime H r β ↔
      ∀ e ∈ H.edges, Ideal.IsRelativelyRPrime r (fun v : e ↦ β v.1) := by rfl

/-- Every tuple `β : V → D` is vacuously `H`-wise relatively `r`-prime over the empty hypergraph. -/
lemma isRelativelyRPrime_empty (r : ℕ) (β : V → D) : IsRelativelyRPrime (empty j V) r β := by
  rw [isRelativelyRPrime_iff]; simp

/-- Characterization of `IsRelativelyRPrime H r β` in terms of `Ideal.span (β '' (e : Set V))` for
each hyperedge `e ∈ H.edges`. -/
theorem isRelativelyRPrime_iff_span_image {H : TauCeti.UniformHypergraph j V} {r : ℕ} {β : V → D} :
    IsRelativelyRPrime H r β ↔
      ∀ e ∈ H.edges, ∀ 𝔭 : Ideal D, 𝔭.IsPrime → ¬ 𝔭 ^ r ∣ Ideal.span (β '' (e : Set V)) := by
  rw [isRelativelyRPrime_iff]
  refine forall₂_congr fun e _ ↦ ?_
  have hrng : Set.range (fun v : e ↦ β v.1) = β '' (e : Set V) := by ext x; simp
  rw [Ideal.isRelativelyRPrime_iff, hrng]

/-- In a Dedekind domain `D` that is not a field, `β : V → D` is `H`-wise relatively `r`-prime if
and only if for every height-one prime `𝔭` and every hyperedge `e ∈ H.edges`, not all vertices of
`e` map into `𝔭.asIdeal ^ r`. -/
theorem isRelativelyRPrime_iff_heightOneSpectrum [IsDedekindDomain D] (hD : ¬ IsField D)
    {H : TauCeti.UniformHypergraph j V} {r : ℕ} {β : V → D} :
    IsRelativelyRPrime H r β ↔
      ∀ 𝔭 : IsDedekindDomain.HeightOneSpectrum D,
        ∀ e ∈ H.edges, ¬ (∀ v ∈ e, β v ∈ 𝔭.asIdeal ^ r) := by
  rw [isRelativelyRPrime_iff]
  trans ∀ e ∈ H.edges, ∀ 𝔭 : IsDedekindDomain.HeightOneSpectrum D,
      ¬ (∀ v ∈ e, β v ∈ 𝔭.asIdeal ^ r)
  · refine forall₂_congr fun e _ ↦ ?_
    rw [Ideal.isRelativelyRPrime_iff_forall_not_mem_pow hD]
    exact forall_congr' fun _ ↦ not_congr Subtype.forall
  · exact ⟨fun h 𝔭 e he ↦ h e he 𝔭, fun h e he 𝔭 ↦ h 𝔭 e he⟩

/-- Over the complete `j`-uniform hypergraph on a finite vertex type `V`, `H`-wise relative
`r`-primality coincides with `j`-wise relative `r`-primality. -/
theorem isRelativelyRPrime_complete_iff [Fintype V] {r : ℕ} {β : V → D} :
    IsRelativelyRPrime (complete j V) r β ↔ Ideal.IsJWiseRelativelyRPrime j r β := by
  simp [Ideal.isJWiseRelativelyRPrime_iff]

end HypergraphRelativelyRPrime

end UniformHypergraph

namespace SimpleGraph

/-- Over `ℤ` at exponent `r = 1`, `H`-wise relative `1`-primality with respect to the `2`-uniform
hypergraph `G.toUniformHypergraph` of a finite simple graph `G` coincides with `G`-wise relative
primality. -/
theorem isRelativelyRPrime_toUniformHypergraph_int_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {a : V → ℕ} :
    UniformHypergraph.IsRelativelyRPrime G.toUniformHypergraph 1 (fun i ↦ (a i : ℤ)) ↔
      IsGraphRelativelyPrime G a := by
  have hpair (i j : V) :
      Ideal.IsRelativelyRPrime 1 (fun v : ({i, j} : Finset V) ↦ (a v.1 : ℤ)) ↔
        Nat.Coprime (a i) (a j) := by
    have hrng : Set.range (fun v : ({i, j} : Finset V) ↦ (a v.1 : ℤ)) =
        {(a i : ℤ)} ∪ {(a j : ℤ)} := by
      ext x
      simp only [Set.mem_range, Subtype.exists, Finset.mem_insert, Finset.mem_singleton,
        exists_prop, Set.union_singleton, Set.mem_insert_iff]
      grind
    rw [Ideal.isRelativelyRPrime_one_iff_span_eq_top, hrng, Ideal.span_union,
      ← Ideal.isCoprime_iff_sup_eq, Ideal.isCoprime_span_singleton_iff, Nat.isCoprime_iff_coprime]
  rw [UniformHypergraph.isRelativelyRPrime_iff, isGraphRelativelyPrime_iff]
  refine ⟨fun h i j hadj ↦ ?_, fun h e he ↦ ?_⟩
  · exact (hpair i j).mp
      (h {i, j} (_root_.SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr hadj))
  · obtain ⟨i, j, -, rfl⟩ := card_eq_two.mp (G.toUniformHypergraph.edge_card e he)
    exact (hpair i j).mpr (h (_root_.SimpleGraph.insert_mem_toUniformHypergraph_edges.mp he))

end SimpleGraph

/-! ### Strong independent set counts `i_k(H)` -/

namespace UniformHypergraph

section IndepSetCount

variable {j : ℕ} {V : Type*} [Fintype V]

/-- The number `i_k(H)` of `k`-element strong independent vertex subsets of a `j`-uniform
hypergraph `H` on a finite vertex type `V`. -/
noncomputable def indepSetCount (H : TauCeti.UniformHypergraph j V) (k : ℕ) : ℕ := by
  classical exact #((Finset.univ.powersetCard k).filter H.IsStrongIndep)

/-- Definitional unfolding of `UniformHypergraph.indepSetCount`. -/
lemma indepSetCount_def (H : TauCeti.UniformHypergraph j V) (k : ℕ) :
    indepSetCount H k =
      #(@Finset.filter (Finset V) H.IsStrongIndep (Classical.decPred _)
        (Finset.univ.powersetCard k)) := by
  unfold indepSetCount; congr

/-- Whenever `H.IsStrongIndep` is decidable, `indepSetCount H k` equals the cardinality of
`(Finset.univ.powersetCard k).filter H.IsStrongIndep`. -/
theorem indepSetCount_eq_card_filter (H : TauCeti.UniformHypergraph j V) (k : ℕ)
    [DecidablePred H.IsStrongIndep] :
    indepSetCount H k = #((Finset.univ.powersetCard k).filter H.IsStrongIndep) := by
  unfold indepSetCount; congr

/-- Cardinality characterization of `indepSetCount H k` as `Nat.card` of the subtype of `k`-element
strong independent subsets of `V`. -/
theorem indepSetCount_eq_natCard (H : TauCeti.UniformHypergraph j V) (k : ℕ) :
    indepSetCount H k = Nat.card {S : Finset V // S.card = k ∧ H.IsStrongIndep S} := by
  classical
  rw [indepSetCount_eq_card_filter, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun S ↦ by simp [Finset.mem_powersetCard])

/-- The number `indepSetCount H k` of `k`-element strong independent sets is at most
`(Fintype.card V).choose k`. -/
theorem indepSetCount_le_choose (H : TauCeti.UniformHypergraph j V) (k : ℕ) :
    indepSetCount H k ≤ (Fintype.card V).choose k := by
  classical
  rw [indepSetCount_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_powersetCard, Finset.card_univ])

/-- When `Fintype.card V < k`, there are no `k`-element subsets of `V`, so `indepSetCount H k = 0`.
-/
theorem indepSetCount_eq_zero_of_lt (H : TauCeti.UniformHypergraph j V) {k : ℕ}
    (hk : Fintype.card V < k) : indepSetCount H k = 0 :=
  Nat.le_zero.mp ((indepSetCount_le_choose H k).trans_eq (Nat.choose_eq_zero_of_lt hk))

/-- For `1 ≤ j`, the empty vertex set is the unique `0`-element strong independent set of `H`. -/
theorem indepSetCount_zero (H : TauCeti.UniformHypergraph j V) (hj : 1 ≤ j) :
    indepSetCount H 0 = 1 := by
  classical
  rw [indepSetCount_eq_card_filter, Finset.powersetCard_zero, Finset.filter_true_of_mem,
    Finset.card_singleton]
  intro S hS; rw [Finset.mem_singleton.mp hS]; exact H.isStrongIndep_empty hj

/-- For `2 ≤ j`, every singleton vertex subset is strongly independent in `H`, so
`indepSetCount H 1 = Fintype.card V`. -/
theorem indepSetCount_one (H : TauCeti.UniformHypergraph j V) (hj : 2 ≤ j) :
    indepSetCount H 1 = Fintype.card V := by
  classical
  rw [indepSetCount_eq_card_filter, Finset.filter_true_of_mem, Finset.card_powersetCard,
    Finset.card_univ, Nat.choose_one_right]
  intro S hS
  have hScard : S.card = 1 := (Finset.mem_powersetCard.mp hS).2
  rw [isStrongIndep_iff]; intro e he hsub
  have hle : j ≤ 1 := by simpa [H.edge_card e he, hScard] using Finset.card_le_card hsub
  omega

/-- Every `k`-element vertex subset is strongly independent in the empty hypergraph. -/
@[simp]
theorem indepSetCount_empty (k : ℕ) :
    indepSetCount (empty j V) k = (Fintype.card V).choose k := by
  classical
  rw [indepSetCount_eq_card_filter, Finset.filter_true_of_mem (by simp),
    Finset.card_powersetCard, Finset.card_univ]

/-- On the complete `j`-uniform hypergraph, a `k`-element vertex subset is strongly independent if
and only if `k < j`, yielding `(Fintype.card V).choose k` when `k < j` and `0` otherwise. -/
theorem indepSetCount_complete (k : ℕ) :
    indepSetCount (complete j V) k = if k < j then (Fintype.card V).choose k else 0 := by
  classical
  rw [indepSetCount_eq_card_filter]
  split_ifs with hkj
  · rw [Finset.filter_true_of_mem, Finset.card_powersetCard, Finset.card_univ]
    intro S hS
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    rw [isStrongIndep_iff]; intro e he hsub
    have hle : j ≤ k := by simpa [mem_edges_complete.mp he, hScard] using Finset.card_le_card hsub
    omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    obtain ⟨e, he⟩ := Finset.powersetCard_nonempty.mpr (by omega : j ≤ S.card)
    rcases Finset.mem_powersetCard.mp he with ⟨heS, hecard⟩
    rw [isStrongIndep_iff]; push Not
    exact ⟨e, mem_edges_complete.mpr hecard, heS⟩

end IndepSetCount

/-! ### Local Euler factors -/

section LocalEulerFactor

variable {j : ℕ} {V : Type*} [Fintype V]

/-- The local Euler factor `∑_{k = 0}^{|V|} i_k(H) (1 - x)^{|V| - k} x^k` of a `j`-uniform
hypergraph `H` on a finite vertex type `V` evaluated at `x : ℝ`. -/
noncomputable def localEulerFactor (H : TauCeti.UniformHypergraph j V) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Iic (Fintype.card V),
    (indepSetCount H k : ℝ) * (1 - x) ^ (Fintype.card V - k) * x ^ k

/-- Definitional unfolding of `UniformHypergraph.localEulerFactor`. -/
lemma localEulerFactor_def (H : TauCeti.UniformHypergraph j V) (x : ℝ) :
    localEulerFactor H x =
      ∑ k ∈ Finset.Iic (Fintype.card V),
        (indepSetCount H k : ℝ) * (1 - x) ^ (Fintype.card V - k) * x ^ k := by rfl

/-- Partitioning strong independent subsets by cardinality identifies `localEulerFactor H x` with
the total `bernoulliWeight x` mass of strong independent vertex sets. -/
theorem localEulerFactor_eq_sum_bernoulliWeight [DecidableEq V] (H : TauCeti.UniformHypergraph j V)
    [DecidablePred H.IsStrongIndep] (x : ℝ) :
    localEulerFactor H x = ∑ Q : Finset V with H.IsStrongIndep Q, bernoulliWeight x Q := by
  have hmaps : ∀ Q ∈ Finset.univ.filter H.IsStrongIndep, Q.card ∈ Finset.Iic (Fintype.card V) :=
    fun Q _ ↦ Finset.mem_Iic.mpr (Finset.card_le_univ Q)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, localEulerFactor_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfiber :
      {Q ∈ Finset.univ.filter H.IsStrongIndep | Q.card = k} =
        (Finset.univ.powersetCard k).filter H.IsStrongIndep := by
    ext Q; simp [Finset.mem_powersetCard, and_comm]
  have hterm : ∀ Q ∈ (Finset.univ.powersetCard k).filter H.IsStrongIndep,
      bernoulliWeight x Q = (1 - x) ^ (Fintype.card V - k) * x ^ k := fun Q hQ ↦ by
    have hcard : Q.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).2
    rw [bernoulliWeight_def, Finset.card_sdiff_of_subset (Finset.subset_univ Q),
      Finset.card_univ, hcard, mul_comm]
  rw [hfiber, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    ← indepSetCount_eq_card_filter H k, mul_assoc]

/-- For `x ∈ [0, 1]`, the local Euler factor `localEulerFactor H x` is nonnegative. -/
theorem localEulerFactor_nonneg (H : TauCeti.UniformHypergraph j V) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) : 0 ≤ localEulerFactor H x := by
  classical
  rw [localEulerFactor_eq_sum_bernoulliWeight H x]
  exact Finset.sum_nonneg fun Q _ ↦ bernoulliWeight_nonneg hx0 hx1 Q

/-- For `x ∈ [0, 1]`, the local Euler factor `localEulerFactor H x` is at most `1`. -/
theorem localEulerFactor_le_one (H : TauCeti.UniformHypergraph j V) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) : localEulerFactor H x ≤ 1 := by
  classical
  rw [localEulerFactor_eq_sum_bernoulliWeight H x, ← sum_bernoulliWeight_eq_one (V := V) x]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun Q _ _ ↦ bernoulliWeight_nonneg hx0 hx1 Q

/-- On the empty hypergraph, the local Euler factor is identically `1`. -/
@[simp]
theorem localEulerFactor_empty (x : ℝ) : localEulerFactor (empty j V) x = 1 := by
  classical
  rw [localEulerFactor_eq_sum_bernoulliWeight (empty j V) x,
    Finset.filter_true_of_mem (by simp), sum_bernoulliWeight_eq_one]

/-- On the complete `j`-uniform hypergraph with `j ≤ Fintype.card V`, the local Euler factor
truncates to the binomial tail `∑_{k < j} (|V|.choose k) (1 - x)^{|V| - k} x^k`. -/
theorem localEulerFactor_complete (hjm : j ≤ Fintype.card V) (x : ℝ) :
    localEulerFactor (complete j V) x =
      ∑ k ∈ Finset.range j,
        ((Fintype.card V).choose k : ℝ) * (1 - x) ^ (Fintype.card V - k) * x ^ k := by
  rw [localEulerFactor_def]
  have hsub : Finset.range j ⊆ Finset.Iic (Fintype.card V) :=
    fun k hk ↦ Finset.mem_Iic.mpr ((Finset.mem_range.mp hk).le.trans hjm)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k < j := Finset.mem_range.mp hk
    simp [indepSetCount_complete, hkj]
  · intro k _ hknot
    have hkj : ¬ k < j := by simpa [Finset.mem_range] using hknot
    simp [indepSetCount_complete, hkj]

/-- On any `1`-uniform hypergraph `H`, each edge is a singleton blocking one vertex from every
strong independent set, so `localEulerFactor H x = (1 - x) ^ #H.edges`. -/
theorem localEulerFactor_one_uniform (H : TauCeti.UniformHypergraph 1 V) (x : ℝ) :
    localEulerFactor H x = (1 - x) ^ #H.edges := by
  classical
  rw [localEulerFactor_eq_sum_bernoulliWeight H x]
  let U : Finset V := H.edges.biUnion id
  have hdisj : (H.edges : Set (Finset V)).PairwiseDisjoint id := by
    intro e₁ he₁ e₂ he₂ hne
    change Disjoint e₁ e₂; rw [Finset.disjoint_left]; intro v hv₁ hv₂
    obtain ⟨w₁, rfl⟩ := Finset.card_eq_one.mp (H.edge_card e₁ he₁)
    obtain ⟨w₂, rfl⟩ := Finset.card_eq_one.mp (H.edge_card e₂ he₂)
    rw [Finset.mem_singleton] at hv₁ hv₂; exact hne (by rw [← hv₁, ← hv₂])
  have hUcard : #U = #H.edges := by
    rw [Finset.card_biUnion hdisj]
    exact (Finset.sum_congr rfl fun e he ↦ H.edge_card e he).trans (by simp)
  have hindep (Q : Finset V) : H.IsStrongIndep Q ↔ U ⊆ Finset.univ \ Q := by
    rw [isStrongIndep_iff, Finset.biUnion_subset_iff_forall_subset]
    refine forall₂_congr fun e he ↦ ?_
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (H.edge_card e he); simp
  have hbij :
      (∑ Q : Finset V with H.IsStrongIndep Q, bernoulliWeight x Q) =
        ∑ R : Finset V with U ⊆ R, bernoulliWeight (1 - x) R := by
    refine Finset.sum_bij (fun Q _ ↦ Finset.univ \ Q) ?_ ?_ ?_ ?_
    · exact fun Q hQ ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hindep Q).mp (Finset.mem_filter.mp hQ).2⟩
    · intro Q₁ _ Q₂ _ hEq
      rw [← Finset.sdiff_sdiff_eq_self (Finset.subset_univ Q₁),
        ← Finset.sdiff_sdiff_eq_self (Finset.subset_univ Q₂), hEq]
    · intro R hR
      refine ⟨Finset.univ \ R, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ R)⟩
      rw [hindep, Finset.sdiff_sdiff_eq_self (Finset.subset_univ R)]
      exact (Finset.mem_filter.mp hR).2
    · intro Q _
      rw [bernoulliWeight_def, bernoulliWeight_def,
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ Q), sub_sub_cancel, mul_comm]
  convert hbij.trans (sum_bernoulliWeight_superset U (1 - x)) using 1; rw [hUcard]

/-- First-moment union bound on `1 - localEulerFactor H x`: for `x ∈ [0, 1]`, the probability that
a `x`-Bernoulli random vertex subset fails to be strongly independent is at most
`(#H.edges : ℝ) * x ^ j`. -/
theorem one_sub_localEulerFactor_le (H : TauCeti.UniformHypergraph j V) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - localEulerFactor H x ≤ (#H.edges : ℝ) * x ^ j := by
  classical
  have hcompl :
      1 - localEulerFactor H x =
        ∑ Q : Finset V with ¬ H.IsStrongIndep Q, bernoulliWeight x Q := by
    rw [localEulerFactor_eq_sum_bernoulliWeight H x, ← sum_bernoulliWeight_eq_one (V := V) x]
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (p := fun Q : Finset V ↦ H.IsStrongIndep Q) (f := bernoulliWeight x)
    linarith
  rw [hcompl, mul_comm, ← H.sum_bernoulliWeight_mul_card_edges_induce x, Finset.sum_filter]
  refine Finset.sum_le_sum fun Q _ ↦ ?_
  have hw : 0 ≤ bernoulliWeight x Q := bernoulliWeight_nonneg hx0 hx1 Q
  split_ifs with hQ
  · exact mul_nonneg hw (Nat.cast_nonneg _)
  · have hne : (H.induce Q).edges.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mt isStrongIndep_induce_edges_eq_empty_iff.mp hQ)
    have hpos : (1 : ℝ) ≤ (#(H.induce Q).edges : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
    simpa using mul_le_mul_of_nonneg_left hpos hw

/-- Quadratic Bernoulli lower bound on `localEulerFactor H x`: when `2 ≤ j` and `x ∈ [0, 1]`,
keeping the `k = 0` and `k = 1` terms gives
`1 - (|V| - 1)^2 x^2 ≤ localEulerFactor H x`. -/
theorem bernoulli_le_localEulerFactor (H : TauCeti.UniformHypergraph j V) (hj : 2 ≤ j) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - ((Fintype.card V - 1 : ℕ) : ℝ) ^ 2 * x ^ 2 ≤ localEulerFactor H x := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hm0 | hmpos
  · have hIic0 : Finset.Iic 0 = {0} := by decide
    rw [localEulerFactor_def, hm0, hIic0, Finset.sum_singleton, indepSetCount_zero H (by omega)]
    simp
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hmpos
    rw [localEulerFactor_def]
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.Iic (Fintype.card V) := fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> exact Finset.mem_Iic.mpr (by omega)
    have hnonneg : ∀ k ∈ Finset.Iic (Fintype.card V), k ∉ ({0, 1} : Finset ℕ) →
        0 ≤ (indepSetCount H k : ℝ) * (1 - x) ^ (Fintype.card V - k) * x ^ k := fun k _ _ ↦ by
      have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
      positivity
    have h01 :
        ∑ k ∈ ({0, 1} : Finset ℕ),
            (indepSetCount H k : ℝ) * (1 - x) ^ (Fintype.card V - k) * x ^ k =
          (1 - x) ^ d * (1 + (d : ℝ) * x) := by
      rw [Finset.sum_pair (by decide), indepSetCount_zero H (by omega), indepSetCount_one H hj, hd]
      simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, pow_one, Nat.cast_one, Nat.cast_add]
      ring
    have hbern : 1 - (d : ℝ) * x ≤ (1 - x) ^ d := by
      simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow (a := -x) (by linarith) d
    calc
      1 - ((Fintype.card V - 1 : ℕ) : ℝ) ^ 2 * x ^ 2
          = (1 - (d : ℝ) * x) * (1 + (d : ℝ) * x) := by rw [hd, Nat.add_sub_cancel]; ring
      _ ≤ (1 - x) ^ d * (1 + (d : ℝ) * x) := mul_le_mul_of_nonneg_right hbern (by positivity)
      _ = ∑ k ∈ ({0, 1} : Finset ℕ),
            (indepSetCount H k : ℝ) * (1 - x) ^ (Fintype.card V - k) * x ^ k := h01.symm
      _ ≤ ∑ k ∈ Finset.Iic (Fintype.card V),
            (indepSetCount H k : ℝ) * (1 - x) ^ (Fintype.card V - k) * x ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg

end LocalEulerFactor

/-! ### Zero-component cylinder sets `A_k` -/

section ZeroIndepTupleSet

variable {j : ℕ} {V : Type*}

/-- The cylinder set `A_k` of tuples `z : V → Q` whose zero-component set `{v : V | z v = 0}` has
cardinality `k` and forms a strong independent vertex set of `H`. -/
def zeroIndepTupleSet (H : TauCeti.UniformHypergraph j V) (Q : Type*) [Zero Q] (k : ℕ) :
    Set (V → Q) :=
  {z : V → Q | ∃ S : Finset V, S.card = k ∧ H.IsStrongIndep S ∧ ∀ v : V, z v = 0 ↔ v ∈ S}

/-- Definitional unfolding of `UniformHypergraph.zeroIndepTupleSet`. -/
lemma zeroIndepTupleSet_def (H : TauCeti.UniformHypergraph j V) (Q : Type*) [Zero Q] (k : ℕ) :
    zeroIndepTupleSet H Q k =
      {z : V → Q | ∃ S : Finset V, S.card = k ∧ H.IsStrongIndep S ∧ ∀ v : V, z v = 0 ↔ v ∈ S} := by
  rfl

/-- Membership characterization of `zeroIndepTupleSet H Q k`. -/
@[simp, grind =]
lemma mem_zeroIndepTupleSet_iff {H : TauCeti.UniformHypergraph j V} {Q : Type*} [Zero Q] {k : ℕ}
    {z : V → Q} :
    z ∈ zeroIndepTupleSet H Q k ↔
      ∃ S : Finset V, S.card = k ∧ H.IsStrongIndep S ∧ ∀ v : V, z v = 0 ↔ v ∈ S := by rfl

/-- The cylinder sets `zeroIndepTupleSet H Q k` are pairwise disjoint across distinct zero-locus
cardinalities `k`. -/
theorem pairwiseDisjoint_zeroIndepTupleSet (H : TauCeti.UniformHypergraph j V) (Q : Type*)
    [Zero Q] :
    Pairwise fun k₁ k₂ ↦ Disjoint (zeroIndepTupleSet H Q k₁) (zeroIndepTupleSet H Q k₂) := by
  intro k₁ k₂ hne; rw [Set.disjoint_left]
  rintro z ⟨S₁, hS₁_card, -, hS₁_mem⟩ ⟨S₂, hS₂_card, -, hS₂_mem⟩
  have hEq : S₁ = S₂ := by ext v; rw [← hS₁_mem v, hS₂_mem v]
  exact hne (hS₁_card ▸ hS₂_card ▸ congrArg Finset.card hEq)

/-- On a finite vertex type `V`, a tuple `z : V → Q` lies in the union
`⋃ k ≤ |V|, zeroIndepTupleSet H Q k` if and only if no hyperedge `e ∈ H.edges` has all coordinates
equal to `0`. -/
theorem mem_biUnion_zeroIndepTupleSet_iff [Fintype V] (H : TauCeti.UniformHypergraph j V)
    {Q : Type*} [Zero Q] {z : V → Q} :
    (z ∈ ⋃ k ∈ Finset.Iic (Fintype.card V), zeroIndepTupleSet H Q k) ↔
      ∀ e ∈ H.edges, ¬ (∀ v ∈ e, z v = 0) := by
  classical
  simp only [Set.mem_iUnion, Finset.mem_Iic, mem_zeroIndepTupleSet_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨k, -, S, -, hSindep, hSz⟩ e he hall
    exact H.isStrongIndep_iff.mp hSindep e he fun v hv ↦ (hSz v).mp (hall v hv)
  · let S : Finset V := Finset.univ.filter fun v ↦ z v = 0
    refine ⟨S.card, Finset.card_le_univ S, S, rfl, ?_, fun v ↦ by simp [S]⟩
    exact H.isStrongIndep_iff.mpr fun e he hsub ↦
      h e he fun v hv ↦ (Finset.mem_filter.mp (hsub hv)).2

/-- For finite `V` and `Q`, the zero-component cylinder set `zeroIndepTupleSet H Q k` has
cardinality `indepSetCount H k * (Nat.card Q - 1) ^ (Fintype.card V - k)`. -/
theorem natCard_zeroIndepTupleSet [Fintype V] (H : TauCeti.UniformHypergraph j V) (Q : Type*)
    [Zero Q] [Finite Q] (k : ℕ) :
    Nat.card ↥(zeroIndepTupleSet H Q k) =
      indepSetCount H k * (Nat.card Q - 1) ^ (Fintype.card V - k) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  have hcard_nz : Fintype.card {q : Q // q ≠ 0} = Nat.card Q - 1 := by
    have hcompl := Fintype.card_congr (Equiv.sumCompl (fun q : Q ↦ q ≠ 0))
    have hzero : Fintype.card {q : Q // ¬ q ≠ 0} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨0, not_not.mpr rfl⟩, fun ⟨q, hq⟩ ↦ Subtype.ext (not_not.mp hq)⟩
    rw [Fintype.card_sum, hzero, ← Nat.card_eq_fintype_card (α := Q)] at hcompl; omega
  let target : Finset (Finset V) := (Finset.univ.powersetCard k).filter H.IsStrongIndep
  let zeroSet (z : V → Q) : Finset V := Finset.univ.filter fun v ↦ z v = 0
  have hmaps : ∀ z ∈ (zeroIndepTupleSet H Q k).toFinset, zeroSet z ∈ target := fun z hz ↦ by
    rcases mem_zeroIndepTupleSet_iff.mp (Set.mem_toFinset.mp hz) with ⟨S, hScard, hSindep, hSz⟩
    have hEq : zeroSet z = S := by ext v; simp [zeroSet, hSz v]
    exact hEq ▸ Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, hSindep⟩
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, Finset.card_eq_sum_ones,
    ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber (S : Finset V) (hS : S ∈ target) :
      #{z ∈ (zeroIndepTupleSet H Q k).toFinset | zeroSet z = S} =
        (Nat.card Q - 1) ^ (Fintype.card V - k) := by
    rcases Finset.mem_filter.mp hS with ⟨hSpow, hSindep⟩
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hSpow).2
    have hmem_iff (z : V → Q) :
        z ∈ {z ∈ (zeroIndepTupleSet H Q k).toFinset | zeroSet z = S} ↔ zeroSet z = S := by
      simp only [Finset.mem_filter, Set.mem_toFinset, mem_zeroIndepTupleSet_iff,
        and_iff_right_iff_imp]
      exact fun hzS ↦ ⟨S, hScard, hSindep, fun v ↦ by rw [← hzS]; simp [zeroSet]⟩
    let eS : {z : V → Q // z ∈ {z ∈ (zeroIndepTupleSet H Q k).toFinset | zeroSet z = S}} ≃
        (↥(Finset.univ \ S) → {q : Q // q ≠ 0}) :=
      { toFun := fun ⟨z, hz⟩ ⟨v, hv⟩ ↦
          ⟨z v, fun hz0 ↦ (Finset.mem_sdiff.mp hv).2 <|
            (hmem_iff z).mp hz ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hz0⟩⟩
        invFun := fun f ↦
          ⟨fun v ↦ if hv : v ∈ Finset.univ \ S then (f ⟨v, hv⟩).1 else 0, by
            rw [hmem_iff]; ext v
            by_cases hvS : v ∈ S <;> simp [zeroSet, hvS, fun hv ↦ (f ⟨v, hv⟩).2]⟩
        left_inv := fun ⟨z, hz⟩ ↦ by
          ext v
          by_cases hvS : v ∈ S
          · have hvZ : v ∈ zeroSet z := by rwa [(hmem_iff z).mp hz]
            simp [hvS, (Finset.mem_filter.mp hvZ).2]
          · simp [hvS]
        right_inv := fun f ↦ by funext ⟨v, hv⟩; ext; simp [(Finset.mem_sdiff.mp hv).2] }
    rw [← Fintype.card_coe, Fintype.card_congr eS, Fintype.card_fun, hcard_nz, Fintype.card_coe,
      Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hScard]
  have hsum : ∀ S ∈ target,
      (∑ _z ∈ {z ∈ (zeroIndepTupleSet H Q k).toFinset | zeroSet z = S}, 1) =
        (Nat.card Q - 1) ^ (Fintype.card V - k) :=
    fun S hS ↦ by rw [← Finset.card_eq_sum_ones, hfiber S hS]
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul]
  dsimp only [target]
  rw [← indepSetCount_eq_card_filter H k]

/-- For finite `V` and `Q`, the disjoint union `⋃ k ≤ |V|, zeroIndepTupleSet H Q k` has cardinality
`∑_{k = 0}^{|V|} i_k(H) (|Q| - 1)^{|V| - k}`. -/
theorem natCard_biUnion_zeroIndepTupleSet [Fintype V] (H : TauCeti.UniformHypergraph j V)
    (Q : Type*) [Zero Q] [Finite Q] :
    Nat.card ↥(⋃ k ∈ Finset.Iic (Fintype.card V), zeroIndepTupleSet H Q k) =
      ∑ k ∈ Finset.Iic (Fintype.card V),
        indepSetCount H k * (Nat.card Q - 1) ^ (Fintype.card V - k) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  have hdisj :
      (Finset.Iic (Fintype.card V) : Set ℕ).PairwiseDisjoint
        fun k ↦ (zeroIndepTupleSet H Q k).toFinset := by
    intro k₁ _ k₂ _ hne
    change Disjoint (zeroIndepTupleSet H Q k₁).toFinset (zeroIndepTupleSet H Q k₂).toFinset
    exact Set.disjoint_toFinset.mpr (pairwiseDisjoint_zeroIndepTupleSet H Q hne)
  have htoFinset :
      (⋃ k ∈ Finset.Iic (Fintype.card V), zeroIndepTupleSet H Q k).toFinset =
        (Finset.Iic (Fintype.card V)).biUnion fun k ↦ (zeroIndepTupleSet H Q k).toFinset := by
    ext z; simp
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, htoFinset, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, natCard_zeroIndepTupleSet H Q k]

/-- Dividing the cardinality of `⋃ k ≤ |V|, zeroIndepTupleSet H Q k` by `(|Q| : ℝ)^{|V|}` yields
`localEulerFactor H (1 / |Q|)`. -/
theorem natCard_biUnion_zeroIndepTupleSet_div [Fintype V] (H : TauCeti.UniformHypergraph j V)
    (Q : Type*) [Zero Q] [Finite Q] :
    (Nat.card ↥(⋃ k ∈ Finset.Iic (Fintype.card V), zeroIndepTupleSet H Q k) : ℝ) /
        (Nat.card Q : ℝ) ^ Fintype.card V =
      localEulerFactor H (1 / (Nat.card Q : ℝ)) := by
  have hq1 : 1 ≤ Nat.card Q := Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
  have hqR : (Nat.card Q : ℝ) ≠ 0 := by positivity
  rw [natCard_biUnion_zeroIndepTupleSet H Q, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul,
    localEulerFactor_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hpow_split :
      (Nat.card Q : ℝ) ^ Fintype.card V =
        (Nat.card Q : ℝ) ^ (Fintype.card V - k) * (Nat.card Q : ℝ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel (Finset.mem_Iic.mp hk)]
  have hsub_div : ((Nat.card Q - 1 : ℕ) : ℝ) / (Nat.card Q : ℝ) = 1 - 1 / (Nat.card Q : ℝ) := by
    rw [Nat.cast_sub hq1, Nat.cast_one, sub_div, div_self hqR]
  rw [← div_eq_mul_inv, Nat.cast_mul, Nat.cast_pow, hpow_split, ← hsub_div, div_pow, one_div_pow]
  field_simp [hqR]

end ZeroIndepTupleSet

end UniformHypergraph

/-! ### Periodic block-squeeze convergence and `[0, 1]`-valued infinite products -/

section PeriodicBlockSqueeze

/-- **Periodic block-squeeze convergence**: if `g : ℕ → ℝ` is monotone on `[1, ∞)` and satisfies
`g (q * N) = D * (c * (q * N))^d` at all positive multiples of `N ≥ 1` (with `c > 0`), then
`g M / (c * M)^d → D` as `M → ∞`. -/
theorem tendsto_div_mul_pow_atTop_of_periodic_mul {g : ℕ → ℝ}
    (hg : ∀ ⦃x y : ℕ⦄, 1 ≤ x → x ≤ y → g x ≤ g y) {N : ℕ} (hN : 1 ≤ N) {d : ℕ}
    {c : ℝ} (hc : 0 < c) {D : ℝ}
    (hmult : ∀ q : ℕ, 1 ≤ q → g (q * N) = D * (c * (q * N : ℝ)) ^ d) :
    Tendsto (fun M : ℕ ↦ g M / (c * (M : ℝ)) ^ d) atTop (nhds D) := by
  have hN_div_zero : Tendsto (fun M : ℕ ↦ (N : ℝ) / (M : ℝ)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hmod_zero : Tendsto (fun M : ℕ ↦ ((M % N : ℕ) : ℝ) / (M : ℝ)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hN_div_zero
      (Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Eventually.of_forall fun M ↦ div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg M))
    exact_mod_cast (Nat.mod_lt M (by omega)).le
  have hlow_base : Tendsto (fun M : ℕ ↦ ((M / N * N : ℕ) : ℝ) / (M : ℝ)) atTop (nhds 1) := by
    have h1 : Tendsto (fun M : ℕ ↦ 1 - ((M % N : ℕ) : ℝ) / (M : ℝ)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hmod_zero
    rw [sub_zero] at h1
    refine h1.congr' (eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
    have hM0 : (M : ℝ) ≠ 0 := by positivity
    have hdiv_eq : ((M / N * N : ℕ) : ℝ) = (M : ℝ) - ((M % N : ℕ) : ℝ) := by
      have halg : M / N * N + M % N = M := by simpa [Nat.mul_comm] using Nat.div_add_mod M N
      have hcast : ((M / N * N : ℕ) : ℝ) + ((M % N : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast halg
      linarith
    dsimp only; rw [hdiv_eq, sub_div, div_self hM0]
  have hhigh_base :
      Tendsto (fun M : ℕ ↦ (((M / N + 1) * N : ℕ) : ℝ) / (M : ℝ)) atTop (nhds 1) := by
    have hsum := hlow_base.add hN_div_zero
    rw [add_zero] at hsum
    refine hsum.congr' (Eventually.of_forall fun M ↦ ?_)
    dsimp only; rw [add_mul, one_mul, Nat.cast_add, add_div]
  have hcont : Continuous fun u : ℝ ↦ D * u ^ d := by fun_prop
  have hlow_lim :
      Tendsto (fun M : ℕ ↦ D * (((M / N * N : ℕ) : ℝ) / (M : ℝ)) ^ d) atTop (nhds D) := by
    simpa [Function.comp_def] using (hcont.tendsto 1).comp hlow_base
  have hhigh_lim :
      Tendsto (fun M : ℕ ↦ D * ((((M / N + 1) * N : ℕ) : ℝ) / (M : ℝ)) ^ d) atTop (nhds D) := by
    simpa [Function.comp_def] using (hcont.tendsto 1).comp hhigh_base
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim
    (eventually_atTop.mpr ⟨N, fun M hMN ↦ ?_⟩) (eventually_atTop.mpr ⟨N, fun M hMN ↦ ?_⟩)
  · have hq : 1 ≤ M / N := Nat.div_pos hMN hN
    have hM1 : 1 ≤ M := hN.trans hMN
    have hMpos : 0 < c * (M : ℝ) := mul_pos hc (by positivity)
    have hle := div_le_div_of_nonneg_right
      (hg (le_mul_of_one_le_of_le hq hN) (Nat.div_mul_le_self M N)) (pow_pos hMpos d).le
    rw [hmult (M / N) hq] at hle
    refine le_trans ?_ hle
    rw [mul_div_assoc, ← div_pow, ← Nat.cast_mul, mul_div_mul_left _ _ hc.ne']
  · have hq1 : 1 ≤ M / N + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hM1 : 1 ≤ M := hN.trans hMN
    have hMle : M ≤ (M / N + 1) * N := by
      rw [Nat.add_one_mul]; exact (Nat.lt_div_mul_add (by omega : 0 < N)).le
    have hMpos : 0 < c * (M : ℝ) := mul_pos hc (by positivity)
    have hle := div_le_div_of_nonneg_right (hg hM1 hMle) (pow_pos hMpos d).le
    rw [hmult (M / N + 1) hq1] at hle
    refine hle.trans ?_
    rw [mul_div_assoc, ← div_pow, ← Nat.cast_mul, mul_div_mul_left _ _ hc.ne']

/-- Shifted periodic block-squeeze convergence: if `f : ℕ → ℝ` is monotone and satisfies
`f (b * N - 1) = D * (b * N)^d` for every `1 ≤ b` (with `1 ≤ N`), then
`f j / (j + 1)^d → D` as `j → ∞`. -/
theorem tendsto_div_add_one_pow_atTop_of_periodic_mul_sub_one {f : ℕ → ℝ} (hf : Monotone f)
    {N : ℕ} (hN : 1 ≤ N) {d : ℕ} {D : ℝ}
    (hmult : ∀ b : ℕ, 1 ≤ b → f (b * N - 1) = D * (b * N : ℝ) ^ d) :
    Tendsto (fun j : ℕ ↦ f j / ((j : ℝ) + 1) ^ d) atTop (nhds D) := by
  have hbase : Tendsto (fun M : ℕ ↦ f (M - 1) / (1 * (M : ℝ)) ^ d) atTop (nhds D) :=
    tendsto_div_mul_pow_atTop_of_periodic_mul
      (fun _ _ _ hxy ↦ hf (Nat.sub_le_sub_right hxy 1)) hN zero_lt_one
      (fun b hb ↦ by simpa [one_mul] using hmult b hb)
  simpa [one_mul, Nat.add_sub_cancel] using (tendsto_add_atTop_iff_nat 1).mpr hbase

end PeriodicBlockSqueeze

section UnitIntervalInfiniteProd

variable {ι : Type*}

private lemma prod_anti_of_unit_interval {f : ι → ℝ} (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1)
    {s₁ s₂ : Finset ι} (hsub : s₁ ⊆ s₂) :
    ∏ i ∈ s₂, f i ≤ ∏ i ∈ s₁, f i := by
  classical
  rw [← Finset.union_sdiff_of_subset hsub, Finset.prod_union Finset.disjoint_sdiff]
  have hrest : ∏ i ∈ s₂ \ s₁, f i ≤ 1 := Finset.prod_le_one₀ (fun i _ ↦ h0 i) (fun i _ ↦ h1 i)
  simpa using mul_le_mul_of_nonneg_left hrest (Finset.prod_nonneg fun i _ ↦ h0 i)

/-- Any `[0, 1]`-valued family `f : ι → ℝ` has unconditional infinite product equal to the infimum
`⨅ s : Finset ι, ∏ i ∈ s, f i` of its finite partial products. -/
theorem hasProd_ciInf_of_unit_interval {f : ι → ℝ} (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) :
    HasProd f (⨅ s : Finset ι, ∏ i ∈ s, f i) :=
  tendsto_atTop_ciInf (fun _ _ hsub ↦ prod_anti_of_unit_interval h0 h1 hsub)
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ Finset.prod_nonneg fun i _ ↦ h0 i⟩

/-- Any `[0, 1]`-valued family `f : ι → ℝ` is unconditionally multipliable. -/
theorem multipliable_of_unit_interval {f : ι → ℝ} (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) :
    Multipliable f :=
  ⟨_, hasProd_ciInf_of_unit_interval h0 h1⟩

/-- For any `[0, 1]`-valued family `f : ι → ℝ`, the infinite product `∏' i, f i` equals the infimum
of all finite partial products. -/
theorem tprod_eq_ciInf_of_unit_interval {f : ι → ℝ} (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) :
    (∏' i, f i) = ⨅ s : Finset ι, ∏ i ∈ s, f i :=
  (hasProd_ciInf_of_unit_interval h0 h1).tprod_eq

/-- The infinite product of a `[0, 1]`-valued family `f : ι → ℝ` is nonnegative. -/
theorem tprod_nonneg_of_unit_interval {f : ι → ℝ} (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) :
    0 ≤ ∏' i, f i := by
  rw [tprod_eq_ciInf_of_unit_interval h0 h1]
  exact Real.iInf_nonneg fun _ ↦ Finset.prod_nonneg fun i _ ↦ h0 i

/-- The infinite product of a `[0, 1]`-valued family `f : ι → ℝ` is bounded above by every finite
partial product `∏ i ∈ s, f i`. -/
theorem tprod_le_prod_of_unit_interval {f : ι → ℝ} (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1)
    (s : Finset ι) : (∏' i, f i) ≤ ∏ i ∈ s, f i := by
  rw [tprod_eq_ciInf_of_unit_interval h0 h1]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ Finset.prod_nonneg fun i _ ↦ h0 i⟩ s

/-- Along any monotone exhausting sequence `S : ℕ → Finset ι` of finite subsets
(`∀ i, ∃ t, i ∈ S t`), the partial products `∏ i ∈ S t, f i` of a `[0, 1]`-valued family converge
to `∏' i, f i`. -/
theorem tendsto_prod_atTop_tprod_of_exhaustion {f : ι → ℝ} (h0 : ∀ i, 0 ≤ f i)
    (h1 : ∀ i, f i ≤ 1) {S : ℕ → Finset ι} (hS_mono : Monotone S)
    (hS_exh : ∀ i : ι, ∃ t : ℕ, i ∈ S t) :
    Tendsto (fun t : ℕ ↦ ∏ i ∈ S t, f i) atTop (nhds (∏' i, f i)) := by
  have hS_top : Tendsto S atTop atTop := by
    rw [tendsto_atTop_atTop]; intro A; classical
    induction A using Finset.induction_on with
    | empty => exact ⟨0, fun _ _ ↦ Finset.empty_subset _⟩
    | insert a _ _ ih =>
      rcases ih with ⟨t₁, ht₁⟩; rcases hS_exh a with ⟨t₂, ht₂⟩
      exact ⟨max t₁ t₂, fun t ht ↦ Finset.insert_subset_iff.mpr
        ⟨hS_mono (le_of_max_le_right ht) ht₂, ht₁ t (le_of_max_le_left ht)⟩⟩
  exact (multipliable_of_unit_interval h0 h1).hasProd.comp hS_top

private lemma one_sub_sum_le_prod_of_unit_interval {f : ι → ℝ} (t : Finset ι)
    (h0 : ∀ i ∈ t, 0 ≤ f i) (h1 : ∀ i ∈ t, f i ≤ 1) :
    1 - ∑ i ∈ t, (1 - f i) ≤ ∏ i ∈ t, f i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs_ih : 1 - ∑ i ∈ s, (1 - f i) ≤ ∏ i ∈ s, f i :=
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    have hs_prod : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hs_sum : 0 ≤ ∑ i ∈ s, (1 - f i) :=
      Finset.sum_nonneg fun i hi ↦ sub_nonneg.mpr (h1 i (Finset.mem_insert_of_mem hi))
    by_cases hpos : 0 ≤ 1 - ∑ i ∈ s, (1 - f i)
    · have hmul := mul_le_mul_of_nonneg_left hs_ih ha0
      have hnonneg : 0 ≤ (1 - f a) * ∑ i ∈ s, (1 - f i) := mul_nonneg (sub_nonneg.mpr ha1) hs_sum
      linarith
    · linarith [mul_nonneg ha0 hs_prod]

/-- Weierstrass positivity criterion for `(0, 1]`-valued infinite products: if `0 < f i ≤ 1` for
all `i` and `∑' i, (1 - f i)` is summable, then `0 < ∏' i, f i`. -/
theorem tprod_pos_of_summable_one_sub {f : ι → ℝ} (hpos : ∀ i, 0 < f i) (h1 : ∀ i, f i ≤ 1)
    (hsum : Summable fun i : ι ↦ 1 - f i) :
    0 < ∏' i, f i := by
  classical
  have h0 : ∀ i, 0 ≤ f i := fun i ↦ (hpos i).le
  have hvan : {x : ℝ | |x| < (1 : ℝ) / 2} ∈ nhds (0 : ℝ) := by
    simpa [Metric.ball, Real.dist_eq] using
      (Metric.ball_mem_nhds (0 : ℝ) (by norm_num) : Metric.ball (0 : ℝ) (1 / 2) ∈ nhds (0 : ℝ))
  obtain ⟨F, hF⟩ := hsum.vanishing hvan
  have hc_pos : 0 < (∏ i ∈ F, f i) * (1 / 2) :=
    mul_pos (Finset.prod_pos fun i _ ↦ hpos i) (by norm_num)
  rw [tprod_eq_ciInf_of_unit_interval h0 h1]
  refine hc_pos.trans_le (le_ciInf fun s ↦ ?_)
  have hdisj : Disjoint (s \ F) F := Finset.sdiff_disjoint
  have htail : ∑ i ∈ s \ F, (1 - f i) ≤ 1 / 2 := (le_abs_self _).trans (hF (s \ F) hdisj).le
  have hweier : 1 / 2 ≤ ∏ i ∈ s \ F, f i := by
    linarith [one_sub_sum_le_prod_of_unit_interval (s \ F) (fun i _ ↦ h0 i) (fun i _ ↦ h1 i)]
  have hsub : s ⊆ F ∪ (s \ F) := fun i hi ↦ by by_cases hiF : i ∈ F <;> simp [hi, hiF]
  calc
    (∏ i ∈ F, f i) * (1 / 2)
        ≤ (∏ i ∈ F, f i) * ∏ i ∈ s \ F, f i :=
          mul_le_mul_of_nonneg_left hweier (Finset.prod_nonneg fun i _ ↦ h0 i)
    _ = ∏ i ∈ F ∪ (s \ F), f i := (Finset.prod_union hdisj.symm).symm
    _ ≤ ∏ i ∈ s, f i := prod_anti_of_unit_interval h0 h1 hsub

end UnitIntervalInfiniteProd

end Papers.arxiv_2106_14061

end
