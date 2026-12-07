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
public import Papers.arxiv_2106_14061.NumberFieldBox

public import Mathlib.Data.Nat.Prime.Nth

import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.IdealZetaSum

/-!
# Box Densities, Lemma 2.4, Theorem 1.5, Corollary 2.5, and Section 2 Errata Witnesses

This module formalizes the asymptotic box density theorems and Section 2 errata witnesses of
Brian D. Sittinger and Vickie V. Chen, *The Density of Tuples Restricted by Relatively `r`-Prime
Conditions* (`arXiv:2106.14061v2`):

1. **Box densities**: `upperBoxDensity`, `lowerBoxDensity`, and `HasBoxDensity`, together with
   `[0, 1]` bounds, monotonicity, and equivalence with `Filter.Tendsto`.
2. **Lemma 2.4**: `tendsto_relRPrimeOverSet_div_card_tupleBox` and
   `hasBoxDensity_relRPrimeOverSet`, establishing the density of `E_S`.
3. **Theorem 1.5**: `hasBoxDensity_relRPrimeSet`, `tendsto_relRPrimeSet_div_card_tupleBox`, and
   `forall_basis_hasBoxDensity_relRPrimeSet`, covering both `2 ≤ r * j` (via ideal-in-box lattice
   bounds and prime-tail summability) and `r = 1 ∧ j = 1` (via divergence of the prime-ideal
   zeta sum at `s = 1⁺`).
4. **Corollary 2.5**: `hasBoxDensity_jWiseRelativelyRPrime`, specializing Theorem 1.5 to the
   complete `j`-uniform hypergraph.
5. **Section 2 errata witnesses**: concrete counterexamples on `ZMod 2`, `ℚ`, and
   `CyclotomicField 20 ℚ` separating the paper's intermediate displays from the true counts and
   inclusions.

## Main declarations

- `Papers.arxiv_2106_14061.upperBoxDensity`, `Papers.arxiv_2106_14061.lowerBoxDensity`,
  `Papers.arxiv_2106_14061.HasBoxDensity`, `Papers.arxiv_2106_14061.hasBoxDensity_iff_tendsto`
- `Papers.arxiv_2106_14061.firstPrimes`
- `Papers.arxiv_2106_14061.tendsto_relRPrimeOverSet_div_card_tupleBox`,
  `Papers.arxiv_2106_14061.hasBoxDensity_relRPrimeOverSet`
- `Papers.arxiv_2106_14061.hasBoxDensity_relRPrimeSet`,
  `Papers.arxiv_2106_14061.tendsto_relRPrimeSet_div_card_tupleBox`,
  `Papers.arxiv_2106_14061.forall_basis_hasBoxDensity_relRPrimeSet`,
  `Papers.arxiv_2106_14061.tprod_localEulerFactor_nf_pos_iff`,
  `Papers.arxiv_2106_14061.cyclotomic20_hasBoxDensity_complete_witness`
- `Papers.arxiv_2106_14061.hasBoxDensity_jWiseRelativelyRPrime`
- `Papers.arxiv_2106_14061.exists_zeroIndepTupleSet_zmod2_erratum_witness`,
  `Papers.arxiv_2106_14061.exists_relRPrimeOverSet_sdiff_erratum_witness_rat`,
  `Papers.arxiv_2106_14061.cyclotomic20_primesOverNat_five_erratum_witness`

## Source correspondence

- `main.tex` (`arXiv:2106.14061v2`), Sections 1–2:
  - Box density definition (`main.tex` lines 113–117): `upperBoxDensity`, `lowerBoxDensity`,
    `HasBoxDensity`.
  - Lemma 2.4 (`main.tex` lines 191–223): `tendsto_relRPrimeOverSet_div_card_tupleBox`.
  - Theorem 1.5 (`main.tex` lines 87–92, 229–284): `hasBoxDensity_relRPrimeSet`.
  - Corollary 2.5 (`main.tex` lines 290–297): `hasBoxDensity_jWiseRelativelyRPrime`.

## Formalization Notes

- `exists_zeroIndepTupleSet_zmod2_erratum_witness` exhibits the extra `|Q|^k` factor in the
  paper's `|A_k|` formula (`main.tex` line 171) on `ZMod 2`.
- `exists_relRPrimeOverSet_sdiff_erratum_witness_rat` exhibits the false inclusion
  `E_t \ E ⊆ ⋃ (𝔭^r)^m` (`main.tex` line 257) on `ℚ` at `z = (3, 3, 1)`.
- `cyclotomic20_primesOverNat_five_erratum_witness` exhibits `p^{rm(n - D_p)}` inside the inner
  product (`main.tex` line 141) on `CyclotomicField 20 ℚ` at `p = 5` (`e = 4, f = 1, g = 2`).
-/

public section

namespace Papers.arxiv_2106_14061

open Finset Filter NumberField IsDedekindDomain
open scoped NumberField Topology

/-! ### Upper and lower box densities -/

section BoxDensity

variable (K : Type*) [Field K]

/-- Upper box density `̅D_{\mathcal{B}}(T)` of `T ⊆ (V → 𝓞 K)` with respect to an integral
basis `B`. -/
noncomputable def upperBoxDensity {ι : Type*} [Fintype ι] (B : Module.Basis ι ℤ (𝓞 K))
    {V : Type*} [Fintype V] (T : Set (V → 𝓞 K)) : ℝ :=
  limsup (fun M : ℕ ↦ ((T ∩ ↑(tupleBox B V M)).ncard : ℝ) / ((tupleBox B V M).card : ℝ)) atTop

/-- Definitional unfolding of `upperBoxDensity`. -/
lemma upperBoxDensity_def {ι : Type*} [Fintype ι] (B : Module.Basis ι ℤ (𝓞 K))
    {V : Type*} [Fintype V] (T : Set (V → 𝓞 K)) :
    upperBoxDensity K B T =
      limsup (fun M : ℕ ↦ ((T ∩ ↑(tupleBox B V M)).ncard : ℝ) / ((tupleBox B V M).card : ℝ))
        atTop := by rfl

/-- Lower box density `̲D_{\mathcal{B}}(T)` of `T ⊆ (V → 𝓞 K)` with respect to an integral
basis `B`. -/
noncomputable def lowerBoxDensity {ι : Type*} [Fintype ι] (B : Module.Basis ι ℤ (𝓞 K))
    {V : Type*} [Fintype V] (T : Set (V → 𝓞 K)) : ℝ :=
  liminf (fun M : ℕ ↦ ((T ∩ ↑(tupleBox B V M)).ncard : ℝ) / ((tupleBox B V M).card : ℝ)) atTop

/-- Definitional unfolding of `lowerBoxDensity`. -/
lemma lowerBoxDensity_def {ι : Type*} [Fintype ι] (B : Module.Basis ι ℤ (𝓞 K))
    {V : Type*} [Fintype V] (T : Set (V → 𝓞 K)) :
    lowerBoxDensity K B T =
      liminf (fun M : ℕ ↦ ((T ∩ ↑(tupleBox B V M)).ncard : ℝ) / ((tupleBox B V M).card : ℝ))
        atTop := by rfl

/-- `T ⊆ (V → 𝓞 K)` has `B`-box density `d` when its upper and lower `B`-box densities both
equal `d`. -/
def HasBoxDensity {ι : Type*} [Fintype ι] (B : Module.Basis ι ℤ (𝓞 K))
    {V : Type*} [Fintype V] (T : Set (V → 𝓞 K)) (d : ℝ) : Prop :=
  upperBoxDensity K B T = d ∧ lowerBoxDensity K B T = d

/-- Definitional unfolding of `HasBoxDensity`. -/
lemma hasBoxDensity_def {ι : Type*} [Fintype ι] (B : Module.Basis ι ℤ (𝓞 K))
    {V : Type*} [Fintype V] (T : Set (V → 𝓞 K)) (d : ℝ) :
    HasBoxDensity K B T d = (upperBoxDensity K B T = d ∧ lowerBoxDensity K B T = d) := by rfl

/-- Equivalence characterization of `HasBoxDensity`. -/
@[simp, grind =]
lemma hasBoxDensity_iff {ι : Type*} [Fintype ι] (B : Module.Basis ι ℤ (𝓞 K))
    {V : Type*} [Fintype V] (T : Set (V → 𝓞 K)) (d : ℝ) :
    HasBoxDensity K B T d ↔ upperBoxDensity K B T = d ∧ lowerBoxDensity K B T = d := by rfl

private lemma ratio_nonneg {ι : Type*} [Fintype ι] (B : Module.Basis ι ℤ (𝓞 K))
    {V : Type*} [Fintype V] (T : Set (V → 𝓞 K)) (M : ℕ) :
    0 ≤ ((T ∩ ↑(tupleBox B V M)).ncard : ℝ) / ((tupleBox B V M).card : ℝ) := by positivity

private lemma isBoundedUnder_ge_ratio {ι : Type*} [Fintype ι] (B : Module.Basis ι ℤ (𝓞 K))
    {V : Type*} [Fintype V] (T : Set (V → 𝓞 K)) :
    atTop.IsBoundedUnder (· ≥ ·)
      (fun M : ℕ ↦ ((T ∩ ↑(tupleBox B V M)).ncard : ℝ) / ((tupleBox B V M).card : ℝ)) :=
  ⟨0, eventually_atTop.mpr ⟨0, fun M _ ↦ (ratio_nonneg K B T M).ge⟩⟩

variable [NumberField K]

private lemma ratio_le_one {ι : Type*} [Fintype ι] (B : Module.Basis ι ℤ (𝓞 K))
    {V : Type*} [Fintype V] (T : Set (V → 𝓞 K)) {M : ℕ} (hM : 1 ≤ M) :
    ((T ∩ ↑(tupleBox B V M)).ncard : ℝ) / ((tupleBox B V M).card : ℝ) ≤ 1 := by
  have hpos : (0 : ℝ) < ((tupleBox B V M).card : ℝ) := by
    exact_mod_cast card_tupleBox_pos B V hM
  rw [div_le_one hpos]
  exact_mod_cast ((Set.ncard_le_ncard Set.inter_subset_right
    (Finset.finite_toSet _)).trans (Set.ncard_coe_finset _).le)

private lemma isBoundedUnder_le_ratio {ι : Type*} [Fintype ι] (B : Module.Basis ι ℤ (𝓞 K))
    {V : Type*} [Fintype V] (T : Set (V → 𝓞 K)) :
    atTop.IsBoundedUnder (· ≤ ·)
      (fun M : ℕ ↦ ((T ∩ ↑(tupleBox B V M)).ncard : ℝ) / ((tupleBox B V M).card : ℝ)) :=
  ⟨1, eventually_atTop.mpr ⟨1, fun _ hM ↦ ratio_le_one K B T hM⟩⟩

/-- `HasBoxDensity K B T d` holds if and only if the box ratios converge to `d` as `M → ∞`. -/
theorem hasBoxDensity_iff_tendsto {ι : Type*} [Fintype ι] (B : Module.Basis ι ℤ (𝓞 K))
    {V : Type*} [Fintype V] (T : Set (V → 𝓞 K)) (d : ℝ) :
    HasBoxDensity K B T d ↔
      Tendsto (fun M : ℕ ↦ ((T ∩ ↑(tupleBox B V M)).ncard : ℝ) / ((tupleBox B V M).card : ℝ))
        atTop (𝓝 d) := by
  refine ⟨fun ⟨hsup, hinf⟩ ↦ ?_, fun h ↦ ⟨h.limsup_eq, h.liminf_eq⟩⟩
  exact tendsto_of_le_liminf_of_limsup_le hinf.ge hsup.le (isBoundedUnder_le_ratio K B T)
    (isBoundedUnder_ge_ratio K B T)

/-- Lower box density never exceeds upper box density. -/
theorem lowerBoxDensity_le_upperBoxDensity {ι : Type*} [Fintype ι] (B : Module.Basis ι ℤ (𝓞 K))
    {V : Type*} [Fintype V] (T : Set (V → 𝓞 K)) :
    lowerBoxDensity K B T ≤ upperBoxDensity K B T :=
  liminf_le_limsup (isBoundedUnder_le_ratio K B T) (isBoundedUnder_ge_ratio K B T)

/-- Lower box density is nonnegative. -/
theorem lowerBoxDensity_nonneg {ι : Type*} [Fintype ι] (B : Module.Basis ι ℤ (𝓞 K))
    {V : Type*} [Fintype V] (T : Set (V → 𝓞 K)) :
    0 ≤ lowerBoxDensity K B T :=
  le_liminf_of_le ((isBoundedUnder_le_ratio K B T).isCoboundedUnder_ge)
    (Eventually.of_forall fun M : ℕ ↦ ratio_nonneg K B T M)

/-- Upper box density is monotone with respect to set inclusion. -/
theorem upperBoxDensity_mono {ι : Type*} [Fintype ι] (B : Module.Basis ι ℤ (𝓞 K))
    {V : Type*} [Fintype V] {T₁ T₂ : Set (V → 𝓞 K)} (h : T₁ ⊆ T₂) :
    upperBoxDensity K B T₁ ≤ upperBoxDensity K B T₂ := by
  refine limsup_le_limsup (Eventually.of_forall fun M : ℕ ↦ ?_)
    ((isBoundedUnder_ge_ratio K B T₁).isCoboundedUnder_le) (isBoundedUnder_le_ratio K B T₂)
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Set.ncard_le_ncard (Set.inter_subset_inter_left _ h)
      ((Finset.finite_toSet _).subset Set.inter_subset_right))) (Nat.cast_nonneg _)

end BoxDensity

/-! ### Prime exhaustion and Lemma 2.4 -/

section PrimeExhaustionAndLemma24

/-- The finite set of the first `t` rational primes `p₁ < ... < pₜ`. -/
noncomputable def firstPrimes (t : ℕ) : Finset ℕ := (Finset.range t).image (Nat.nth Nat.Prime)

/-- Definitional unfolding of `firstPrimes`. -/
lemma firstPrimes_def (t : ℕ) : firstPrimes t = (Finset.range t).image (Nat.nth Nat.Prime) := by
  rfl

/-- Every element of `firstPrimes t` is prime. -/
theorem firstPrimes_prime {t p : ℕ} (hp : p ∈ firstPrimes t) : p.Prime := by
  rw [firstPrimes_def, Finset.mem_image] at hp
  rcases hp with ⟨k, -, rfl⟩
  exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

/-- `firstPrimes` is monotone in `t`. -/
theorem firstPrimes_mono : Monotone firstPrimes := fun _ _ h ↦
  Finset.image_subset_image (Finset.range_mono h)

private lemma exists_prime_mem_primesOverNat (K : Type*) [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    ∃ p : ℕ, p.Prime ∧ 𝔭 ∈ NumberField.primesOverNat K p := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot 𝔭.ne_bot
  have hbot : 𝔭.asIdeal.under ℤ ≠ ⊥ :=
    Ideal.under_ne_bot_of_algebraic_mem ha0 ha (Algebra.IsIntegral.isIntegral a).isAlgebraic
  obtain ⟨z, hz⟩ := IsPrincipalIdealRing.principal (𝔭.asIdeal.under ℤ)
  change 𝔭.asIdeal.under ℤ = Ideal.span ({z} : Set ℤ) at hz
  have hz_ne : z ≠ 0 := fun h0 ↦ hbot (by rw [hz, h0, Ideal.span_singleton_zero])
  have hzp : Prime z := (Ideal.span_singleton_prime hz_ne).mp (hz ▸ 𝔭.isPrime.comap _)
  refine ⟨z.natAbs, Int.prime_iff_natAbs_prime.mp hzp,
    NumberField.mem_primesOverNat_iff.mpr ⟨?_⟩⟩
  change Ideal.span ({(z.natAbs : ℤ)} : Set ℤ) = 𝔭.asIdeal.under ℤ
  rw [hz, Ideal.span_singleton_eq_span_singleton]
  exact (Int.associated_natAbs z).symm

private lemma exists_mem_primesAboveFinset_firstPrimes (K : Type*) [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    ∃ t : ℕ, 𝔭 ∈ primesAboveFinset K (firstPrimes t) := by
  obtain ⟨p, hp, h𝔭p⟩ := exists_prime_mem_primesOverNat K 𝔭
  refine ⟨Nat.count Nat.Prime p + 1, mem_primesAboveFinset_iff.mpr ⟨p, ?_, h𝔭p⟩⟩
  rw [firstPrimes_def, Finset.mem_image]
  exact ⟨Nat.count Nat.Prime p, Finset.mem_range.mpr (Nat.lt_succ_self _), Nat.nth_count hp⟩

variable (K : Type*) [Field K] [NumberField K]

/-- For any finite set `S : Finset ℕ` of rational primes, integral basis `B`, and uniform
hypergraph `H`, the `B`-box density ratio of `relRPrimeOverSet K H r S` converges to the finite
product of local Euler factors over height-one primes above `S`. -/
theorem tendsto_relRPrimeOverSet_div_card_tupleBox {ι : Type*} [Fintype ι]
    (B : Module.Basis ι ℤ (𝓞 K)) {j : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph j V) (r : ℕ) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Tendsto
      (fun M : ℕ ↦ ((relRPrimeOverSet K H r S ∩ ↑(tupleBox B V M)).ncard : ℝ) /
        ((tupleBox B V M).card : ℝ))
      atTop
      (nhds (∏ 𝔭 ∈ primesAboveFinset K S,
        UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)))) := by
  let g : ℕ → ℝ := fun M ↦ ((relRPrimeOverSet K H r S ∩ ↑(tupleBox B V M)).ncard : ℝ)
  have hg_mono : ∀ ⦃x y : ℕ⦄, 1 ≤ x → x ≤ y → g x ≤ g y := fun x y _ hxy ↦
    Nat.cast_le.mpr (Set.ncard_le_ncard
      (Set.inter_subset_inter_right _ (Finset.coe_subset.mpr (tupleBox_mono B V hxy)))
      ((Finset.finite_toSet _).subset Set.inter_subset_right))
  have hmult : ∀ q : ℕ, 1 ≤ q →
      g (q * prodPrimePow S r) =
        (∏ 𝔭 ∈ primesAboveFinset K S,
          UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ))) *
          (2 * (q * prodPrimePow S r : ℝ)) ^ (Fintype.card V * Module.finrank ℚ K) := by
    intro q hq
    have hdiv := ncard_relRPrimeOverSet_inter_tupleBox_mul_prodPrimePow_div K B H r hS hq
    have hcard : ((tupleBox B V (q * prodPrimePow S r)).card : ℝ) =
        (2 * (q * prodPrimePow S r : ℝ)) ^ (Fintype.card V * Module.finrank ℚ K) := by
      rw [card_tupleBox]; push_cast; rfl
    have hpos : (0 : ℝ) < (2 * (q * prodPrimePow S r : ℝ)) ^
        (Fintype.card V * Module.finrank ℚ K) := by
      have hN : 1 ≤ prodPrimePow S r := prodPrimePow_pos hS r
      positivity
    rw [hcard] at hdiv; dsimp only [g]; rw [← hdiv, div_mul_cancel₀ _ hpos.ne']
  have hlim := tendsto_div_mul_pow_atTop_of_periodic_mul hg_mono (prodPrimePow_pos hS r)
    (by norm_num : (0 : ℝ) < 2) hmult
  refine hlim.congr fun M ↦ ?_
  rw [card_tupleBox]; push_cast; rfl

/-- Every finite rational-prime restriction `relRPrimeOverSet K H r S` has `B`-box density equal
to `∏ 𝔭 ∈ primesAboveFinset K S, localEulerFactor H (1 / Ideal.absNorm (𝔭.asIdeal ^ r))`. -/
theorem hasBoxDensity_relRPrimeOverSet {ι : Type*} [Fintype ι] (B : Module.Basis ι ℤ (𝓞 K))
    {j : ℕ} {V : Type*} [Fintype V] (H : TauCeti.UniformHypergraph j V) (r : ℕ)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    HasBoxDensity K B (relRPrimeOverSet K H r S)
      (∏ 𝔭 ∈ primesAboveFinset K S,
        UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ))) :=
  (hasBoxDensity_iff_tendsto K B _ _).mpr
    (tendsto_relRPrimeOverSet_div_card_tupleBox K B H r hS)

end PrimeExhaustionAndLemma24

/-! ### Theorem 1.5 and Corollary 2.5 -/

section Theorem15AndCorollary25

variable (K : Type*) [Field K] [NumberField K]

private lemma localEulerFactor_absNorm_nonneg {j : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph j V) (r : ℕ) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    0 ≤ UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)) := by
  have hpos : 1 ≤ Ideal.absNorm (𝔭.asIdeal ^ r) := Nat.pos_iff_ne_zero.mpr
    (Ideal.absNorm_eq_zero_iff.not.mpr (pow_ne_zero r 𝔭.ne_bot))
  exact UniformHypergraph.localEulerFactor_nonneg H (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast hpos) (Nat.cast_nonneg _))

private lemma localEulerFactor_absNorm_le_one {j : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph j V) (r : ℕ) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)) ≤ 1 := by
  have hpos : 1 ≤ Ideal.absNorm (𝔭.asIdeal ^ r) := Nat.pos_iff_ne_zero.mpr
    (Ideal.absNorm_eq_zero_iff.not.mpr (pow_ne_zero r 𝔭.ne_bot))
  exact UniformHypergraph.localEulerFactor_le_one H (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast hpos) (Nat.cast_nonneg _))

private lemma tendsto_prod_firstPrimes_tprod {j : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph j V) (r : ℕ) :
    Tendsto
      (fun t : ℕ ↦ ∏ 𝔭 ∈ primesAboveFinset K (firstPrimes t),
        UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)))
      atTop
      (nhds (∏' 𝔭 : HeightOneSpectrum (𝓞 K),
        UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)))) :=
  tendsto_prod_atTop_tprod_of_exhaustion
    (localEulerFactor_absNorm_nonneg K H r) (localEulerFactor_absNorm_le_one K H r)
    (fun _ _ h ↦ primesAboveFinset_mono K (firstPrimes_mono h))
    (exists_mem_primesAboveFinset_firstPrimes K)

private lemma ncard_subset_biUnion_le {α β : Type*} {A : Set α} (s : Finset β) (f : β → Set α)
    (hsub : A ⊆ ⋃ b ∈ s, f b) (hfin : ∀ b ∈ s, (f b).Finite) :
    A.ncard ≤ ∑ b ∈ s, (f b).ncard := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.subset_empty_iff]
      at hsub
    simp [hsub]
  | @insert b s hb ih =>
    have hfb : (f b).Finite := hfin b (Finset.mem_insert_self b s)
    have hsplit : A ⊆ f b ∪ (A \ f b) := fun x hx ↦ by
      by_cases hxb : x ∈ f b <;> [exact Or.inl hxb; exact Or.inr ⟨hx, hxb⟩]
    have hrest : A \ f b ⊆ ⋃ b' ∈ s, f b' := fun x ⟨hxA, hxb⟩ ↦ by
      have hx := hsub hxA; rw [Set.mem_iUnion₂] at hx ⊢
      rcases hx with ⟨b', hb', hxb'⟩
      rcases Finset.mem_insert.mp hb' with rfl | hb's
      · exact absurd hxb' hxb
      · exact ⟨b', hb's, hxb'⟩
    have hfin_diff : (A \ f b).Finite :=
      ((Finset.finite_toSet s).biUnion fun b' hb' ↦
        hfin b' (Finset.mem_insert_of_mem hb')).subset hrest
    have ih' := ih hrest fun b' hb' ↦ hfin b' (Finset.mem_insert_of_mem hb')
    rw [Finset.sum_insert hb]
    exact (Set.ncard_le_ncard hsplit (hfb.union hfin_diff)).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih' _))

private lemma tendsto_sum_one_div_absNorm_atTop :
    Tendsto
      (fun t : ℕ ↦ ∑ 𝔭 ∈ primesAboveFinset K (firstPrimes t),
        (1 : ℝ) / (Ideal.absNorm 𝔭.asIdeal : ℝ))
      atTop atTop := by
  have hmono : Monotone fun t : ℕ ↦ ∑ 𝔭 ∈ primesAboveFinset K (firstPrimes t),
      (1 : ℝ) / (Ideal.absNorm 𝔭.asIdeal : ℝ) := fun t₁ t₂ ht ↦
    Finset.sum_le_sum_of_subset_of_nonneg (primesAboveFinset_mono K (firstPrimes_mono ht))
      fun _ _ _ ↦ by positivity
  rw [tendsto_atTop_atTop]
  intro A
  by_contra hnot
  push Not at hnot
  have hbound : ∀ t : ℕ,
      ∑ 𝔭 ∈ primesAboveFinset K (firstPrimes t), (1 : ℝ) / (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ A :=
    fun t ↦ by obtain ⟨t', ht', hlt⟩ := hnot t; exact (hmono ht').trans hlt.le
  have hfin_sum : ∀ F : Finset (HeightOneSpectrum (𝓞 K)),
      ∑ 𝔭 ∈ F, (1 : ℝ) / (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ A := by
    intro F
    have hcov : ∃ t : ℕ, F ⊆ primesAboveFinset K (firstPrimes t) := by
      classical
      induction F using Finset.induction_on with
      | empty => exact ⟨0, Finset.empty_subset _⟩
      | @insert 𝔭 F _ ih =>
        obtain ⟨t₁, ht₁⟩ := ih
        obtain ⟨t₂, ht₂⟩ := exists_mem_primesAboveFinset_firstPrimes K 𝔭
        exact ⟨max t₁ t₂, Finset.insert_subset_iff.mpr
          ⟨primesAboveFinset_mono K (firstPrimes_mono (le_max_right _ _)) ht₂,
            ht₁.trans (primesAboveFinset_mono K (firstPrimes_mono (le_max_left _ _)))⟩⟩
    obtain ⟨t, ht⟩ := hcov
    exact (Finset.sum_le_sum_of_subset_of_nonneg ht fun _ _ _ ↦ by positivity).trans (hbound t)
  have hzeta_le : ∀ s : ℝ, 1 < s →
      (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s ≤ A := by
    intro s hs
    rw [NumberField.Set.primeIdealZetaSum_univ]
    refine Real.tsum_le_of_sum_le (fun 𝔭 ↦ by positivity) fun F ↦ ?_
    refine (Finset.sum_le_sum fun 𝔭 _ ↦ ?_).trans (hfin_sum F)
    have hN1 : (1 : ℝ) ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ) := by
      exact_mod_cast Nat.pos_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr 𝔭.ne_bot)
    calc (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)
        ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = (1 : ℝ) / (Ideal.absNorm 𝔭.asIdeal : ℝ) := by rw [Real.rpow_neg_one, one_div]
  have hev :=
    (TauCeti.tendsto_primeIdealZetaSum_univ_atTop (K := K)).eventually (eventually_gt_atTop A)
  obtain ⟨s, hsA, hs1⟩ := (hev.and self_mem_nhdsWithin).exists
  exact absurd (hzeta_le s hs1) hsA.not_ge

private lemma hasBoxDensity_relRPrimeSet_one_one {ι : Type*} [Fintype ι]
    (B : Module.Basis ι ℤ (𝓞 K)) {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph 1 V) :
    HasBoxDensity K B (relRPrimeSet K H 1)
      (∏' 𝔭 : HeightOneSpectrum (𝓞 K),
        UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ 1) : ℝ))) := by
  let D := ∏' 𝔭 : HeightOneSpectrum (𝓞 K),
    UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ 1) : ℝ))
  by_cases hemp : H.edges = ∅
  · have hE_univ : relRPrimeSet K H 1 = Set.univ := by
      ext z; simp [hemp]
    have hfac1 : ∀ 𝔭 : HeightOneSpectrum (𝓞 K),
        UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ 1) : ℝ)) = 1 := by
      classical
      intro 𝔭
      rw [UniformHypergraph.localEulerFactor_eq_sum_bernoulliWeight,
        Finset.filter_true_of_mem, TauCeti.UniformHypergraph.sum_bernoulliWeight_eq_one]
      intro Q _; rw [H.isStrongIndep_iff]; simp [hemp]
    have hD1 : D = 1 := by
      change (∏' 𝔭 : HeightOneSpectrum (𝓞 K), _) = 1
      simp_rw [hfac1]
      rw [tprod_eq_ciInf_of_unit_interval (fun _ ↦ zero_le_one) (fun _ ↦ le_refl 1)]
      simp
    dsimp only [D] at hD1
    rw [hD1, hasBoxDensity_iff_tendsto]
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
    have hpos : (0 : ℝ) < ((tupleBox B V M).card : ℝ) := by
      exact_mod_cast card_tupleBox_pos B V hM
    dsimp only
    rw [hE_univ, Set.univ_inter, Set.ncard_coe_finset, div_self hpos.ne']
  · have hne : H.edges.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    have hcard_ne : H.edges.card ≠ 0 := Finset.card_ne_zero.mpr hne
    have hexp_le : ∀ t : ℕ,
        ∏ 𝔭 ∈ primesAboveFinset K (firstPrimes t),
          UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ 1) : ℝ)) ≤
        Real.exp (- ∑ 𝔭 ∈ primesAboveFinset K (firstPrimes t),
          (1 : ℝ) / (Ideal.absNorm 𝔭.asIdeal : ℝ)) := by
      intro t
      calc ∏ 𝔭 ∈ primesAboveFinset K (firstPrimes t),
            UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ 1) : ℝ))
          ≤ ∏ 𝔭 ∈ primesAboveFinset K (firstPrimes t),
              Real.exp (-((1 : ℝ) / (Ideal.absNorm 𝔭.asIdeal : ℝ))) := by
            refine Finset.prod_le_prod₀ (fun 𝔭 _ ↦ localEulerFactor_absNorm_nonneg K H 1 𝔭) ?_
            intro 𝔭 _
            rw [UniformHypergraph.localEulerFactor_one_uniform, pow_one]
            have hx0 : 0 ≤ (1 : ℝ) / (Ideal.absNorm 𝔭.asIdeal : ℝ) := by positivity
            have hx1 : (1 : ℝ) / (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 1 := by
              have hN : 1 ≤ Ideal.absNorm 𝔭.asIdeal :=
                Nat.pos_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr 𝔭.ne_bot)
              exact div_le_one_of_le₀ (by exact_mod_cast hN) (Nat.cast_nonneg _)
            have hpow : (1 - (1 : ℝ) / (Ideal.absNorm 𝔭.asIdeal : ℝ)) ^ H.edges.card ≤
                1 - (1 : ℝ) / (Ideal.absNorm 𝔭.asIdeal : ℝ) :=
              pow_le_of_le_one (sub_nonneg.mpr hx1) (sub_le_self 1 hx0) hcard_ne
            have hexp := Real.add_one_le_exp (-((1 : ℝ) / (Ideal.absNorm 𝔭.asIdeal : ℝ)))
            exact hpow.trans (by linarith)
        _ = Real.exp (- ∑ 𝔭 ∈ primesAboveFinset K (firstPrimes t),
              (1 : ℝ) / (Ideal.absNorm 𝔭.asIdeal : ℝ)) := by
            rw [← Real.exp_sum, Finset.sum_neg_distrib]
    have hexp_lim : Tendsto (fun t : ℕ ↦ Real.exp (- ∑ 𝔭 ∈ primesAboveFinset K (firstPrimes t),
        (1 : ℝ) / (Ideal.absNorm 𝔭.asIdeal : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_sum_one_div_absNorm_atTop K))
    have hupper_le : ∀ t : ℕ,
        upperBoxDensity K B (relRPrimeSet K H 1) ≤
          ∏ 𝔭 ∈ primesAboveFinset K (firstPrimes t),
            UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ 1) : ℝ)) := by
      intro t
      calc upperBoxDensity K B (relRPrimeSet K H 1)
          ≤ upperBoxDensity K B (relRPrimeOverSet K H 1 (firstPrimes t)) :=
            upperBoxDensity_mono K B (relRPrimeSet_subset_relRPrimeOverSet K H 1 (firstPrimes t))
        _ = _ := (hasBoxDensity_relRPrimeOverSet K B H 1 fun _ hp ↦ firstPrimes_prime hp).1
    have hupper_le_exp : ∀ t : ℕ, upperBoxDensity K B (relRPrimeSet K H 1) ≤
        Real.exp (- ∑ 𝔭 ∈ primesAboveFinset K (firstPrimes t),
          (1 : ℝ) / (Ideal.absNorm 𝔭.asIdeal : ℝ)) := fun t ↦ (hupper_le t).trans (hexp_le t)
    have hupper_le0 : upperBoxDensity K B (relRPrimeSet K H 1) ≤ 0 :=
      ge_of_tendsto hexp_lim (Eventually.of_forall hupper_le_exp)
    have hD_le0 : D ≤ 0 :=
      le_of_tendsto_of_tendsto (tendsto_prod_firstPrimes_tprod K H 1) hexp_lim
        (Eventually.of_forall hexp_le)
    have hD_nonneg : 0 ≤ D := tprod_nonneg_of_unit_interval
      (localEulerFactor_absNorm_nonneg K H 1) (localEulerFactor_absNorm_le_one K H 1)
    have hD0 : D = 0 := le_antisymm hD_le0 hD_nonneg
    dsimp only [D] at hD0
    have hlow0 : 0 ≤ lowerBoxDensity K B (relRPrimeSet K H 1) := lowerBoxDensity_nonneg K B _
    have hlu := lowerBoxDensity_le_upperBoxDensity K B (relRPrimeSet K H 1)
    exact ⟨by linarith, by linarith⟩

private lemma hasBoxDensity_relRPrimeSet_two_le {ι : Type*} [Fintype ι]
    (B : Module.Basis ι ℤ (𝓞 K)) {j : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph j V) {r : ℕ} (hr : 1 ≤ r) (hj : 1 ≤ j)
    (hjm : j ≤ Fintype.card V) (hrm : 2 ≤ r * j) :
    HasBoxDensity K B (relRPrimeSet K H r)
      (∏' 𝔭 : HeightOneSpectrum (𝓞 K),
        UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ))) := by
  classical
  obtain ⟨C₁, C₂, hC₁, hC₂, hnorm_le, hideal_le⟩ := exists_ideal_inter_integralBox_card_le K B
  let n := Module.finrank ℚ K
  let m := Fintype.card V
  have hn_pos : 1 ≤ n := Module.finrank_pos (R := ℚ) (M := K)
  let C₀ : ℝ := (H.edges.card : ℝ) * C₂ ^ j * (n : ℝ)
  have hC₀ : 0 ≤ C₀ := by positivity
  have hsum : Summable fun k : ℕ ↦ C₀ / (k : ℝ) ^ (r * j) := by
    simpa [div_eq_mul_inv] using (Real.summable_one_div_nat_pow.mpr hrm).mul_left C₀
  let tail : ℕ → ℝ := fun t ↦ (∑' k : ℕ, C₀ / (k : ℝ) ^ (r * j)) -
    ∑ k ∈ Finset.range t, C₀ / (k : ℝ) ^ (r * j)
  have htail_lim : Tendsto tail atTop (𝓝 0) := by
    have h : Tendsto (fun t ↦ (∑' k : ℕ, C₀ / (k : ℝ) ^ (r * j)) -
        ∑ k ∈ Finset.range t, C₀ / (k : ℝ) ^ (r * j)) atTop
        (𝓝 ((∑' k : ℕ, C₀ / (k : ℝ) ^ (r * j)) - ∑' k : ℕ, C₀ / (k : ℝ) ^ (r * j))) :=
      tendsto_const_nhds.sub hsum.hasSum.tendsto_sum_nat
    simpa [tail] using h
  have hdiff_bound : ∀ (t M : ℕ), 1 ≤ M →
      ((relRPrimeOverSet K H r (firstPrimes t) ∩ ↑(tupleBox B V M)).ncard : ℝ) /
        ((tupleBox B V M).card : ℝ) -
      ((relRPrimeSet K H r ∩ ↑(tupleBox B V M)).ncard : ℝ) / ((tupleBox B V M).card : ℝ) ≤
        (H.edges.card : ℝ) / (2 * (M : ℝ)) ^ (j * n) + tail t := by
    intro t M hM
    let N_M : ℕ := ⌊C₁ * (M : ℝ) ^ n⌋₊ + 1
    let P_bad : Finset ℕ := ((Finset.range N_M).filter Nat.Prime) \ firstPrimes t
    let Q_bad : Finset (HeightOneSpectrum (𝓞 K)) := P_bad.biUnion fun p ↦
      (NumberField.primesOverNat K p).filter fun 𝔭 ↦
        (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ) ≤ C₁ * (M : ℝ) ^ n
    let Z_zero : Finset V → Set (V → 𝓞 K) := fun e ↦
      {z ∈ (tupleBox B V M : Set (V → 𝓞 K)) | ∀ v ∈ e, z v = 0}
    let Z_ideal : HeightOneSpectrum (𝓞 K) → Finset V → Set (V → 𝓞 K) := fun 𝔭 e ↦
      {z ∈ (tupleBox B V M : Set (V → 𝓞 K)) | ∀ v ∈ e, z v ∈ 𝔭.asIdeal ^ r}
    have hcover : (relRPrimeOverSet K H r (firstPrimes t) \ relRPrimeSet K H r) ∩
        ↑(tupleBox B V M) ⊆
        (⋃ e ∈ H.edges, Z_zero e) ∪ ⋃ 𝔭 ∈ Q_bad, ⋃ e ∈ H.edges, Z_ideal 𝔭 e := by
      intro z hz
      rcases hz with ⟨⟨hz_Et, hz_notE⟩, hz_box⟩
      rw [mem_relRPrimeSet_iff, UniformHypergraph.isRelativelyRPrime_iff_heightOneSpectrum
        (NumberField.RingOfIntegers.not_isField K)] at hz_notE
      push Not at hz_notE
      obtain ⟨𝔭, e, he, hze⟩ := hz_notE
      by_cases hall0 : ∀ v ∈ e, z v = 0
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨e, he, hz_box, hall0⟩)
      · push Not at hall0
        obtain ⟨v₀, hv₀, hzv₀⟩ := hall0
        have hz_box_v₀ : z v₀ ∈ integralBox B M :=
          mem_tupleBox_iff.mp (Finset.mem_coe.mp hz_box) v₀
        have hzv₀_mem : z v₀ ∈ 𝔭.asIdeal ^ r := hze v₀ hv₀
        have hnorm_ne : Algebra.norm ℤ (z v₀) ≠ 0 := fun h0 ↦ hzv₀ <|
          RingOfIntegers.coe_injective (Algebra.norm_eq_zero_iff.mp (by
            rw [← Algebra.coe_norm_int (z v₀), h0, Int.cast_zero]))
        have hdvd : Ideal.absNorm (𝔭.asIdeal ^ r) ≤ (Algebra.norm ℤ (z v₀)).natAbs :=
          Nat.le_of_dvd (Int.natAbs_pos.mpr hnorm_ne)
            (Int.natCast_dvd.mp (Ideal.absNorm_dvd_norm_of_mem hzv₀_mem))
        have hN_le : (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ) ≤ C₁ * (M : ℝ) ^ n :=
          ((Nat.cast_le (α := ℝ)).mpr hdvd).trans (hnorm_le M (z v₀) hz_box_v₀)
        obtain ⟨p, hp, h𝔭p⟩ := exists_prime_mem_primesOverNat K 𝔭
        have hp_not : p ∉ firstPrimes t := fun hpt ↦
          (mem_relRPrimeOverSet_iff.mp hz_Et) 𝔭 (mem_primesAboveFinset_iff.mpr ⟨p, hpt, h𝔭p⟩)
            e he hze
        have hpow_le : p ≤ Ideal.absNorm (𝔭.asIdeal ^ r) := by
          rw [map_pow, NumberField.absNorm_eq_pow_inertiaDegNat h𝔭p, ← pow_mul]
          exact Nat.le_self_pow (Nat.mul_pos (NumberField.inertiaDegNat_pos h𝔭p) hr).ne' p
        have hp_lt : p < N_M := Nat.lt_succ_of_le
          (hpow_le.trans (Nat.le_floor hN_le))
        have h𝔭Q : 𝔭 ∈ Q_bad := Finset.mem_biUnion.mpr ⟨p,
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt, hp⟩, hp_not⟩,
          Finset.mem_filter.mpr ⟨h𝔭p, hN_le⟩⟩
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨𝔭, h𝔭Q, Set.mem_iUnion₂.mpr ⟨e, he, hz_box, hze⟩⟩)
    have hdiff_eq : (relRPrimeOverSet K H r (firstPrimes t) ∩ ↑(tupleBox B V M)).ncard -
        (relRPrimeSet K H r ∩ ↑(tupleBox B V M)).ncard =
        ((relRPrimeOverSet K H r (firstPrimes t) \ relRPrimeSet K H r) ∩
          ↑(tupleBox B V M)).ncard := by
      have hsub : relRPrimeSet K H r ∩ ↑(tupleBox B V M) ⊆
          relRPrimeOverSet K H r (firstPrimes t) ∩ ↑(tupleBox B V M) :=
        Set.inter_subset_inter_left _ (relRPrimeSet_subset_relRPrimeOverSet K H r (firstPrimes t))
      have heq : (relRPrimeOverSet K H r (firstPrimes t) ∩ ↑(tupleBox B V M)) \
          (relRPrimeSet K H r ∩ ↑(tupleBox B V M)) =
          (relRPrimeOverSet K H r (firstPrimes t) \ relRPrimeSet K H r) ∩ ↑(tupleBox B V M) := by
        ext z; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
      rw [← heq, Set.ncard_sdiff hsub ((Finset.finite_toSet _).subset Set.inter_subset_right)]
    have hfin_zero : ∀ e ∈ H.edges, (Z_zero e).Finite := fun _ _ ↦
      (Finset.finite_toSet _).subset fun _ hz ↦ hz.1
    have hfin_ideal : ∀ 𝔭 ∈ Q_bad, ∀ e ∈ H.edges, (Z_ideal 𝔭 e).Finite := fun _ _ _ _ ↦
      (Finset.finite_toSet _).subset fun _ hz ↦ hz.1
    have hncard_cov : ((relRPrimeOverSet K H r (firstPrimes t) \ relRPrimeSet K H r) ∩
        ↑(tupleBox B V M)).ncard ≤
        (∑ e ∈ H.edges, (Z_zero e).ncard) +
          ∑ 𝔭 ∈ Q_bad, ∑ e ∈ H.edges, (Z_ideal 𝔭 e).ncard := by
      have hfin1 : (⋃ e ∈ H.edges, Z_zero e).Finite :=
        (Finset.finite_toSet H.edges).biUnion hfin_zero
      have hfin2 : (⋃ 𝔭 ∈ Q_bad, ⋃ e ∈ H.edges, Z_ideal 𝔭 e).Finite :=
        (Finset.finite_toSet Q_bad).biUnion fun 𝔭 h𝔭 ↦
          (Finset.finite_toSet H.edges).biUnion (hfin_ideal 𝔭 h𝔭)
      refine (Set.ncard_le_ncard hcover (hfin1.union hfin2)).trans
        ((Set.ncard_union_le _ _).trans (Nat.add_le_add ?_ ?_))
      · exact ncard_subset_biUnion_le H.edges Z_zero Set.Subset.rfl hfin_zero
      · exact (ncard_subset_biUnion_le Q_bad _ Set.Subset.rfl fun 𝔭 h𝔭 ↦
          (Finset.finite_toSet H.edges).biUnion (hfin_ideal 𝔭 h𝔭)).trans
          (Finset.sum_le_sum fun 𝔭 h𝔭 ↦
            ncard_subset_biUnion_le H.edges (Z_ideal 𝔭) Set.Subset.rfl (hfin_ideal 𝔭 h𝔭))
    have hcard_posM : (0 : ℝ) < ((tupleBox B V M).card : ℝ) := by
      exact_mod_cast card_tupleBox_pos B V hM
    have hbox_card : ((tupleBox B V M).card : ℝ) = (2 * (M : ℝ)) ^ (m * n) := by
      rw [card_tupleBox]; push_cast; rfl
    have hzero_term : ∀ e ∈ H.edges,
        ((Z_zero e).ncard : ℝ) / ((tupleBox B V M).card : ℝ) =
          1 / (2 * (M : ℝ)) ^ (j * n) := fun e he ↦ by
      rw [show (Z_zero e).ncard = (integralBox B M).card ^ (m - j) from by
          simpa only [H.edge_card e he] using ncard_tupleBox_edge_eq_zero_le K B e hM,
        card_tupleBox, card_integralBox]
      push_cast
      have h2M : (0 : ℝ) < 2 * (M : ℝ) := by positivity
      have hsplit : m * n = j * n + (m - j) * n := by
        rw [← add_mul, Nat.add_sub_of_le hjm]
      change ((2 * (M : ℝ)) ^ n) ^ (m - j) / (2 * (M : ℝ)) ^ (m * n) = _
      rw [← pow_mul, mul_comm n (m - j), hsplit, pow_add]
      field_simp
    have hideal_term : ∀ 𝔭 ∈ Q_bad, ∀ e ∈ H.edges,
        ((Z_ideal 𝔭 e).ncard : ℝ) / ((tupleBox B V M).card : ℝ) ≤
          C₂ ^ j / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ) ^ j := fun 𝔭 h𝔭 e he ↦ by
      have h𝔭_le : (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ) ≤ C₁ * (M : ℝ) ^ n :=
        (Finset.mem_filter.mp (Finset.mem_biUnion.mp h𝔭).choose_spec.2).2
      have hI_ne : 𝔭.asIdeal ^ r ≠ ⊥ := pow_ne_zero r 𝔭.ne_bot
      have hI_bound := hideal_le M (𝔭.asIdeal ^ r) hM hI_ne h𝔭_le
      have hZ := ncard_tupleBox_edge_mem_ideal K B e (𝔭.asIdeal ^ r) M
      rw [H.edge_card e he] at hZ
      have hbox_pos : (0 : ℝ) < ((tupleBox B V M).card : ℝ) := hcard_posM
      rw [div_le_iff₀ hbox_pos]
      have h1 : ((Z_ideal 𝔭 e).ncard : ℝ) ≤
          (C₂ * (M : ℝ) ^ n / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)) ^ j *
            ((2 * (M : ℝ)) ^ n) ^ (m - j) := by
        rw [hZ]; push_cast
        refine mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hI_bound j) ?_
          (by positivity) (by positivity)
        rw [card_integralBox]; push_cast; rfl
      refine h1.trans ?_
      have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (j * n) := one_le_pow₀ (by norm_num)
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      calc (C₂ * (M : ℝ) ^ n / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)) ^ j *
              ((2 * (M : ℝ)) ^ n) ^ (m - j)
          = (C₂ ^ j / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ) ^ j) *
              ((M : ℝ) ^ (j * n) * (2 * (M : ℝ)) ^ ((m - j) * n)) := by
            rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
        _ ≤ (C₂ ^ j / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ) ^ j) *
              ((2 * (M : ℝ)) ^ (j * n) * (2 * (M : ℝ)) ^ ((m - j) * n)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity))
              (by positivity)
            rw [mul_pow]
            exact le_mul_of_one_le_left (by positivity) h2pow
        _ = (C₂ ^ j / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ) ^ j) * ((tupleBox B V M).card : ℝ) := by
            rw [← pow_add, ← add_mul, Nat.add_sub_of_le hjm, ← hbox_card]
    have hQ_sum : (∑ 𝔭 ∈ Q_bad, ∑ _e ∈ H.edges,
        C₂ ^ j / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ) ^ j) ≤ tail t := by
      have hQ_sub : Q_bad ⊆ P_bad.biUnion (NumberField.primesOverNat K) := fun 𝔭 h𝔭 ↦ by
        rcases Finset.mem_biUnion.mp h𝔭 with ⟨p, hp, h𝔭p⟩
        exact Finset.mem_biUnion.mpr ⟨p, hp, (Finset.mem_filter.mp h𝔭p).1⟩
      have hdisj : (P_bad : Set ℕ).PairwiseDisjoint (NumberField.primesOverNat K) :=
        fun p _ q _ hpq ↦ disjoint_primesOverNat K hpq
      have hterm_le : ∀ p ∈ P_bad, ∀ 𝔭 ∈ NumberField.primesOverNat K p,
          (H.edges.card : ℝ) * (C₂ ^ j / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ) ^ j) ≤
            (H.edges.card : ℝ) * (C₂ ^ j / (p : ℝ) ^ (r * j)) := by
        intro p hp 𝔭 h𝔭p
        have hp_prime : p.Prime := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
        have hp1 : 1 ≤ p := hp_prime.one_lt.le
        have hf1 : 1 ≤ NumberField.inertiaDegNat K p 𝔭 := NumberField.inertiaDegNat_pos h𝔭p
        have hpow_le : p ^ (r * j) ≤ (Ideal.absNorm (𝔭.asIdeal ^ r)) ^ j := by
          rw [map_pow, NumberField.absNorm_eq_pow_inertiaDegNat h𝔭p, ← pow_mul, ← pow_mul]
          exact Nat.pow_le_pow_right hp1 (by nlinarith)
        have hp_pos : (0 : ℝ) < (p : ℝ) ^ (r * j) := by
          exact_mod_cast pow_pos hp_prime.pos (r * j)
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hp_pos ?_)
          (Nat.cast_nonneg _)
        exact_mod_cast hpow_le
      have hp_card_le : ∀ p ∈ P_bad, (NumberField.primesOverNat K p).card ≤ n := fun p hp ↦ by
        have _ : Fact p.Prime := ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2⟩
        calc (NumberField.primesOverNat K p).card
            = ∑ _𝔭 ∈ NumberField.primesOverNat K p, 1 := by simp
          _ ≤ ∑ 𝔭 ∈ NumberField.primesOverNat K p,
                NumberField.ramificationIdxNat K p 𝔭 * NumberField.inertiaDegNat K p 𝔭 :=
              Finset.sum_le_sum fun 𝔭 h𝔭p ↦
                Nat.mul_pos (NumberField.ramificationIdxNat_pos h𝔭p)
                  (NumberField.inertiaDegNat_pos h𝔭p)
          _ = n := NumberField.sum_ramificationIdxNat_mul_inertiaDegNat K p
      have hP_sub : P_bad ⊆ Finset.Ico t (max N_M t) := fun p hp ↦ by
        rcases Finset.mem_sdiff.mp hp with ⟨hp_rng, hp_not⟩
        rcases Finset.mem_filter.mp hp_rng with ⟨hpN, hp_prime⟩
        rw [Finset.mem_Ico]
        refine ⟨?_, (Finset.mem_range.mp hpN).trans_le (le_max_left _ _)⟩
        by_contra hlt
        have hcnt : Nat.count Nat.Prime p < t := by
          have hle : Nat.count Nat.Prime p ≤ p := by
            have h1 := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le
              (Nat.count Nat.Prime p)
            rwa [Nat.nth_count hp_prime] at h1
          exact hle.trans_lt (not_le.mp hlt)
        exact hp_not (by
          rw [firstPrimes_def, Finset.mem_image]
          exact ⟨Nat.count Nat.Prime p, Finset.mem_range.mpr hcnt, Nat.nth_count hp_prime⟩)
      calc (∑ 𝔭 ∈ Q_bad, ∑ _e ∈ H.edges, C₂ ^ j / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ) ^ j)
          = ∑ 𝔭 ∈ Q_bad, (H.edges.card : ℝ) *
              (C₂ ^ j / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ) ^ j) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ 𝔭 ∈ P_bad.biUnion (NumberField.primesOverNat K), (H.edges.card : ℝ) *
              (C₂ ^ j / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ) ^ j) :=
            Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun _ _ _ ↦ by positivity
        _ = ∑ p ∈ P_bad, ∑ 𝔭 ∈ NumberField.primesOverNat K p, (H.edges.card : ℝ) *
              (C₂ ^ j / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ) ^ j) :=
            Finset.sum_biUnion hdisj
        _ ≤ ∑ p ∈ P_bad, ∑ _𝔭 ∈ NumberField.primesOverNat K p,
              (H.edges.card : ℝ) * (C₂ ^ j / (p : ℝ) ^ (r * j)) :=
            Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun 𝔭 h𝔭 ↦ hterm_le p hp 𝔭 h𝔭
        _ ≤ ∑ p ∈ P_bad, C₀ / (p : ℝ) ^ (r * j) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            have hle : ((NumberField.primesOverNat K p).card : ℝ) ≤ (n : ℝ) :=
              Nat.cast_le.mpr (hp_card_le p hp)
            calc ((NumberField.primesOverNat K p).card : ℝ) *
                  ((H.edges.card : ℝ) * (C₂ ^ j / (p : ℝ) ^ (r * j)))
                ≤ (n : ℝ) * ((H.edges.card : ℝ) * (C₂ ^ j / (p : ℝ) ^ (r * j))) :=
                  mul_le_mul_of_nonneg_right hle (by positivity)
              _ = C₀ / (p : ℝ) ^ (r * j) := by dsimp only [C₀]; ring
        _ ≤ ∑ p ∈ Finset.Ico t (max N_M t), C₀ / (p : ℝ) ^ (r * j) :=
            Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ ↦ by positivity
        _ = (∑ k ∈ Finset.range (max N_M t), C₀ / (k : ℝ) ^ (r * j)) -
              ∑ k ∈ Finset.range t, C₀ / (k : ℝ) ^ (r * j) := by
            rw [Finset.sum_Ico_eq_sub _ (le_max_right N_M t)]
        _ ≤ tail t := by
            refine sub_le_sub_right (hsum.sum_le_tsum (Finset.range (max N_M t))
              fun k _ ↦ by positivity) _
    have hsub_le : (relRPrimeSet K H r ∩ ↑(tupleBox B V M)).ncard ≤
        (relRPrimeOverSet K H r (firstPrimes t) ∩ ↑(tupleBox B V M)).ncard :=
      Set.ncard_le_ncard (Set.inter_subset_inter_left _
        (relRPrimeSet_subset_relRPrimeOverSet K H r (firstPrimes t)))
        ((Finset.finite_toSet _).subset Set.inter_subset_right)
    calc ((relRPrimeOverSet K H r (firstPrimes t) ∩ ↑(tupleBox B V M)).ncard : ℝ) /
            ((tupleBox B V M).card : ℝ) -
          ((relRPrimeSet K H r ∩ ↑(tupleBox B V M)).ncard : ℝ) /
            ((tupleBox B V M).card : ℝ)
        = (((relRPrimeOverSet K H r (firstPrimes t) ∩ ↑(tupleBox B V M)).ncard -
            (relRPrimeSet K H r ∩ ↑(tupleBox B V M)).ncard : ℕ) : ℝ) /
            ((tupleBox B V M).card : ℝ) := by rw [← sub_div, Nat.cast_sub hsub_le]
      _ ≤ ((∑ e ∈ H.edges, (Z_zero e).ncard) +
            ∑ 𝔭 ∈ Q_bad, ∑ e ∈ H.edges, (Z_ideal 𝔭 e).ncard : ℝ) /
            ((tupleBox B V M).card : ℝ) := by
          rw [hdiff_eq]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hncard_cov) hcard_posM.le
      _ = (∑ e ∈ H.edges, ((Z_zero e).ncard : ℝ) / ((tupleBox B V M).card : ℝ)) +
            ∑ 𝔭 ∈ Q_bad, ∑ e ∈ H.edges,
              ((Z_ideal 𝔭 e).ncard : ℝ) / ((tupleBox B V M).card : ℝ) := by
          simp only [add_div, Nat.cast_sum, Finset.sum_div]
      _ ≤ (∑ _e ∈ H.edges, (1 : ℝ) / (2 * (M : ℝ)) ^ (j * n)) +
            ∑ 𝔭 ∈ Q_bad, ∑ _e ∈ H.edges,
              C₂ ^ j / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ) ^ j := by
          refine add_le_add (Finset.sum_le_sum fun e he ↦ (hzero_term e he).le)
            (Finset.sum_le_sum fun 𝔭 h𝔭 ↦ Finset.sum_le_sum fun e he ↦
              hideal_term 𝔭 h𝔭 e he)
      _ ≤ (H.edges.card : ℝ) / (2 * (M : ℝ)) ^ (j * n) + tail t := by
          refine add_le_add ?_ hQ_sum
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hupper_le : upperBoxDensity K B (relRPrimeSet K H r) ≤
      ∏' 𝔭 : HeightOneSpectrum (𝓞 K),
        UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)) := by
    have ht : ∀ t : ℕ, upperBoxDensity K B (relRPrimeSet K H r) ≤
        ∏ 𝔭 ∈ primesAboveFinset K (firstPrimes t),
          UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)) :=
      fun t ↦ (upperBoxDensity_mono K B
        (relRPrimeSet_subset_relRPrimeOverSet K H r (firstPrimes t))).trans
        (hasBoxDensity_relRPrimeOverSet K B H r fun _ hp ↦ firstPrimes_prime hp).1.le
    exact ge_of_tendsto (tendsto_prod_firstPrimes_tprod K H r) (Eventually.of_forall ht)
  have hlower_ge_t : ∀ t : ℕ,
      (∏ 𝔭 ∈ primesAboveFinset K (firstPrimes t),
          UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ))) -
        tail t ≤ lowerBoxDensity K B (relRPrimeSet K H r) := by
    intro t
    let u : ℕ → ℝ := fun M ↦
      ((relRPrimeOverSet K H r (firstPrimes t) ∩ ↑(tupleBox B V M)).ncard : ℝ) /
        ((tupleBox B V M).card : ℝ) -
      (H.edges.card : ℝ) / (2 * (M : ℝ)) ^ (j * n) - tail t
    have hzero_lim : Tendsto (fun M : ℕ ↦ (H.edges.card : ℝ) / (2 * (M : ℝ)) ^ (j * n))
        atTop (𝓝 0) := by
      have hpow : Tendsto (fun M : ℕ ↦ (2 * (M : ℝ)) ^ (j * n)) atTop atTop :=
        (tendsto_pow_atTop (Nat.mul_pos hj hn_pos).ne').comp
          (tendsto_const_nhds.pos_mul_atTop (by norm_num) (tendsto_natCast_atTop_atTop))
      simpa [div_eq_mul_inv] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hpow)
    have hu_lim : Tendsto u atTop
        (𝓝 ((∏ 𝔭 ∈ primesAboveFinset K (firstPrimes t),
          UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ))) -
          0 - tail t)) :=
      ((tendsto_relRPrimeOverSet_div_card_tupleBox K B H r
        fun _ hp ↦ firstPrimes_prime hp).sub hzero_lim).sub tendsto_const_nhds
    rw [sub_zero] at hu_lim
    have hu_le : ∀ᶠ M in atTop, u M ≤
        ((relRPrimeSet K H r ∩ ↑(tupleBox B V M)).ncard : ℝ) / ((tupleBox B V M).card : ℝ) :=
      eventually_atTop.mpr ⟨1, fun M hM ↦ by linarith [hdiff_bound t M hM]⟩
    rw [← hu_lim.liminf_eq]
    exact liminf_le_liminf hu_le (hu_lim.isBoundedUnder_ge)
      (isBoundedUnder_le_ratio K B (relRPrimeSet K H r)).isCoboundedUnder_ge
  have hlower_ge :
      ∏' 𝔭 : HeightOneSpectrum (𝓞 K),
        UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)) ≤
      lowerBoxDensity K B (relRPrimeSet K H r) := by
    have hlim_sub : Tendsto (fun t : ℕ ↦
        (∏ 𝔭 ∈ primesAboveFinset K (firstPrimes t),
          UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ))) -
        tail t) atTop
        (𝓝 ((∏' 𝔭 : HeightOneSpectrum (𝓞 K),
          UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ))) - 0)) :=
      (tendsto_prod_firstPrimes_tprod K H r).sub htail_lim
    rw [sub_zero] at hlim_sub
    exact le_of_tendsto hlim_sub (Eventually.of_forall hlower_ge_t)
  have hlu := lowerBoxDensity_le_upperBoxDensity K B (relRPrimeSet K H r)
  exact ⟨by linarith, by linarith⟩

/-- For any number field `K`, integral basis `B`, `j`-uniform hypergraph `H` on a finite vertex
type `V`, and parameters `1 ≤ r`, `1 ≤ j ≤ |V|` with `2 ≤ r * |V|`, the global `H`-wise relatively
`r`-prime set `relRPrimeSet K H r` has `B`-box density equal to the Euler product of
`localEulerFactor H (1 / Ideal.absNorm (𝔭.asIdeal ^ r))` over all height-one prime ideals `𝔭` of
`𝓞 K`. -/
theorem hasBoxDensity_relRPrimeSet {ι : Type*} [Fintype ι] (B : Module.Basis ι ℤ (𝓞 K))
    {j : ℕ} {V : Type*} [Fintype V] (H : TauCeti.UniformHypergraph j V) {r : ℕ}
    (hr : 1 ≤ r) (hj : 1 ≤ j) (hjm : j ≤ Fintype.card V) (hrm : 2 ≤ r * Fintype.card V) :
    HasBoxDensity K B (relRPrimeSet K H r)
      (∏' 𝔭 : HeightOneSpectrum (𝓞 K),
        UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ))) := by
  by_cases hrj : 2 ≤ r * j
  · exact hasBoxDensity_relRPrimeSet_two_le K B H hr hj hjm hrj
  · have hr1 : r = 1 := by nlinarith
    have hj1 : j = 1 := by nlinarith
    subst hr1; subst hj1
    exact hasBoxDensity_relRPrimeSet_one_one K B H

/-- Convergence of the `B`-box ratios of `relRPrimeSet K H r` to the Euler product over height-one
prime ideals of `𝓞 K` for all `1 ≤ r`, `1 ≤ j ≤ |V|`, and `2 ≤ r * |V|`. -/
theorem tendsto_relRPrimeSet_div_card_tupleBox {ι : Type*} [Fintype ι]
    (B : Module.Basis ι ℤ (𝓞 K)) {j : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph j V) {r : ℕ} (hr : 1 ≤ r) (hj : 1 ≤ j)
    (hjm : j ≤ Fintype.card V) (hrm : 2 ≤ r * Fintype.card V) :
    Tendsto
      (fun M : ℕ ↦ ((relRPrimeSet K H r ∩ ↑(tupleBox B V M)).ncard : ℝ) /
        ((tupleBox B V M).card : ℝ))
      atTop
      (nhds (∏' 𝔭 : HeightOneSpectrum (𝓞 K),
        UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)))) :=
  (hasBoxDensity_iff_tendsto K B _ _).mp
    (hasBoxDensity_relRPrimeSet K B H hr hj hjm hrm)

/-- Basis-independence of the box density of `relRPrimeSet K H r`: for every integral basis `B`
of `𝓞 K`, the `B`-box density exists and equals the same Euler product. -/
theorem forall_basis_hasBoxDensity_relRPrimeSet {j : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph j V) {r : ℕ} (hr : 1 ≤ r) (hj : 1 ≤ j)
    (hjm : j ≤ Fintype.card V) (hrm : 2 ≤ r * Fintype.card V) :
    ∀ {ι : Type*} [Fintype ι] (B : Module.Basis ι ℤ (𝓞 K)),
      HasBoxDensity K B (relRPrimeSet K H r)
        (∏' 𝔭 : HeightOneSpectrum (𝓞 K),
          UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ))) :=
  fun B ↦ hasBoxDensity_relRPrimeSet K B H hr hj hjm hrm

/-- For `1 ≤ r`, `1 ≤ j ≤ |V|` with `2 ≤ r * |V|`, the `B`-box density of `j`-wise relatively
`r`-prime tuples in `V → 𝓞 K` equals the Euler product of truncated binomial sums
`∑_{k < j} (|V|.choose k) (1 - N(𝔭^r)⁻¹)^{|V| - k} N(𝔭^r)⁻ᵏ`. -/
theorem hasBoxDensity_jWiseRelativelyRPrime {ι : Type*} [Fintype ι] (B : Module.Basis ι ℤ (𝓞 K))
    {j : ℕ} {V : Type*} [Fintype V] {r : ℕ} (hr : 1 ≤ r) (hj : 1 ≤ j)
    (hjm : j ≤ Fintype.card V) (hrm : 2 ≤ r * Fintype.card V) :
    HasBoxDensity K B {z : V → 𝓞 K | Ideal.IsJWiseRelativelyRPrime j r z}
      (∏' 𝔭 : HeightOneSpectrum (𝓞 K),
        ∑ k ∈ Finset.range j,
          ((Fintype.card V).choose k : ℝ) *
            (1 - 1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)) ^ (Fintype.card V - k) *
            (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)) ^ k) := by
  have hset : {z : V → 𝓞 K | Ideal.IsJWiseRelativelyRPrime j r z} =
      relRPrimeSet K (TauCeti.UniformHypergraph.complete j V) r := by
    ext z
    exact (mem_relRPrimeSet_iff.trans UniformHypergraph.isRelativelyRPrime_complete_iff).symm
  have hfac : ∀ 𝔭 : HeightOneSpectrum (𝓞 K),
      UniformHypergraph.localEulerFactor (TauCeti.UniformHypergraph.complete j V)
          (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)) =
        ∑ k ∈ Finset.range j,
          ((Fintype.card V).choose k : ℝ) *
            (1 - 1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)) ^ (Fintype.card V - k) *
            (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)) ^ k :=
    fun 𝔭 ↦ UniformHypergraph.localEulerFactor_complete hjm _
  rw [hset]
  simpa only [hfac] using
    hasBoxDensity_relRPrimeSet K B (TauCeti.UniformHypergraph.complete j V) hr hj hjm hrm

private lemma summable_div_absNorm_sq {C : ℝ} (hC : 0 ≤ C) :
    Summable fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦ C / (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ 2 := by
  classical
  let n := Module.finrank ℚ K
  have hsum_nat : Summable fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2 := by
    simp
  refine summable_of_sum_le (c := C * (n : ℝ) * ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 2)
    (fun _ ↦ by positivity) fun F ↦ ?_
  have hcov : ∃ t : ℕ, F ⊆ primesAboveFinset K (firstPrimes t) := by
    induction F using Finset.induction_on with
    | empty => exact ⟨0, Finset.empty_subset _⟩
    | @insert 𝔭 F _ ih =>
      obtain ⟨t₁, ht₁⟩ := ih
      obtain ⟨t₂, ht₂⟩ := exists_mem_primesAboveFinset_firstPrimes K 𝔭
      exact ⟨max t₁ t₂, Finset.insert_subset_iff.mpr
        ⟨primesAboveFinset_mono K (firstPrimes_mono (le_max_right _ _)) ht₂,
          ht₁.trans (primesAboveFinset_mono K (firstPrimes_mono (le_max_left _ _)))⟩⟩
  obtain ⟨t, ht⟩ := hcov
  have hdisj : (firstPrimes t : Set ℕ).PairwiseDisjoint (NumberField.primesOverNat K) :=
    fun p _ q _ hpq ↦ disjoint_primesOverNat K hpq
  have hbi : primesAboveFinset K (firstPrimes t) =
      (firstPrimes t).biUnion (NumberField.primesOverNat K) := by
    ext 𝔭; simp [mem_primesAboveFinset_iff]
  calc ∑ 𝔭 ∈ F, C / (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ 2
    _ ≤ ∑ 𝔭 ∈ (firstPrimes t).biUnion (NumberField.primesOverNat K),
          C / (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (ht.trans_eq hbi) fun _ _ _ ↦ by positivity
    _ = ∑ p ∈ firstPrimes t, ∑ 𝔭 ∈ NumberField.primesOverNat K p,
          C / (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ 2 := Finset.sum_biUnion hdisj
    _ ≤ ∑ p ∈ firstPrimes t, C * (n : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp_prime : p.Prime := firstPrimes_prime hp
        have hterm : ∀ 𝔭 ∈ NumberField.primesOverNat K p,
            C / (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ 2 ≤ C / (p : ℝ) ^ 2 := fun 𝔭 h𝔭 ↦ by
          have hp_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by exact_mod_cast pow_pos hp_prime.pos 2
          refine div_le_div_of_nonneg_left hC hp_pos ?_
          rw [NumberField.absNorm_eq_pow_inertiaDegNat h𝔭]
          exact_mod_cast Nat.pow_le_pow_left
            (Nat.le_self_pow (NumberField.inertiaDegNat_pos h𝔭).ne' p) 2
        have hcard_le : ((NumberField.primesOverNat K p).card : ℝ) ≤ (n : ℝ) := by
          have _ : Fact p.Prime := ⟨hp_prime⟩
          exact_mod_cast (by
            calc (NumberField.primesOverNat K p).card
                = ∑ _𝔭 ∈ NumberField.primesOverNat K p, 1 := by simp
              _ ≤ ∑ 𝔭 ∈ NumberField.primesOverNat K p,
                    NumberField.ramificationIdxNat K p 𝔭 *
                      NumberField.inertiaDegNat K p 𝔭 :=
                  Finset.sum_le_sum fun 𝔭 h𝔭 ↦
                    Nat.mul_pos (NumberField.ramificationIdxNat_pos h𝔭)
                      (NumberField.inertiaDegNat_pos h𝔭)
              _ = n := NumberField.sum_ramificationIdxNat_mul_inertiaDegNat K p)
        calc ∑ 𝔭 ∈ NumberField.primesOverNat K p, C / (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ 2
          _ ≤ ∑ _𝔭 ∈ NumberField.primesOverNat K p, C / (p : ℝ) ^ 2 :=
              Finset.sum_le_sum hterm
          _ = ((NumberField.primesOverNat K p).card : ℝ) * (C / (p : ℝ) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) * (C / (p : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = C * (n : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) := by ring
    _ = C * (n : ℝ) * ∑ p ∈ firstPrimes t, (1 : ℝ) / (p : ℝ) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ C * (n : ℝ) * ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (hsum_nat.sum_le_tsum (firstPrimes t) fun _ _ ↦ by positivity) (by positivity)

/-- Positivity/vanishing dichotomy for the Euler product of local hypergraph factors over `𝓞 K`:
the infinite product over height-one prime ideals of `𝓞 K` is strictly positive if and only if
`2 ≤ j ∨ 2 ≤ r ∨ H.edges = ∅` (and equals `0` precisely when `j = 1 ∧ r = 1 ∧ H.edges.Nonempty`).
-/
theorem tprod_localEulerFactor_nf_pos_iff {j : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph j V) {r : ℕ} (hr : 1 ≤ r) (hj : 1 ≤ j) :
    0 < ∏' 𝔭 : HeightOneSpectrum (𝓞 K),
        UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)) ↔
      (2 ≤ j ∨ 2 ≤ r ∨ H.edges = ∅) := by
  classical
  have hfac_pos : ∀ 𝔭 : HeightOneSpectrum (𝓞 K),
      0 < UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)) := by
    intro 𝔭
    obtain ⟨p, hp, h𝔭p⟩ := exists_prime_mem_primesOverNat K 𝔭
    have hpow2 : (2 : ℝ) ≤ (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ) := by
      have hge : 2 ≤ p ^ (NumberField.inertiaDegNat K p 𝔭 * r) :=
        hp.two_le.trans (Nat.le_self_pow
          (Nat.mul_pos (NumberField.inertiaDegNat_pos h𝔭p) hr).ne' p)
      rw [map_pow, NumberField.absNorm_eq_pow_inertiaDegNat h𝔭p, ← pow_mul]
      exact_mod_cast hge
    let x := 1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)
    have hx_lt1 : x < 1 := by
      have hx_half : x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpow2
      linarith
    have hterm0 : 0 < (UniformHypergraph.indepSetCount H 0 : ℝ) *
        (1 - x) ^ (Fintype.card V - 0) * x ^ 0 := by
      rw [UniformHypergraph.indepSetCount_zero H hj]
      have hx0 : 0 ≤ x := by positivity
      have h1x : 0 < 1 - x := sub_pos.mpr hx_lt1
      positivity
    have hnonneg : ∀ k ∈ Finset.Iic (Fintype.card V),
        0 ≤ (UniformHypergraph.indepSetCount H k : ℝ) *
          (1 - x) ^ (Fintype.card V - k) * x ^ k := fun k _ ↦ by
      have hx0 : 0 ≤ x := by positivity
      have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx_lt1.le
      positivity
    rw [UniformHypergraph.localEulerFactor_def]
    exact hterm0.trans_le
      (Finset.single_le_sum hnonneg (Finset.mem_Iic.mpr (Nat.zero_le _)))
  have hfac_le1 : ∀ 𝔭 : HeightOneSpectrum (𝓞 K),
      UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)) ≤ 1 :=
    localEulerFactor_absNorm_le_one K H r
  constructor
  · intro hpos
    by_contra hnot
    push Not at hnot
    have hjr : j = 1 ∧ r = 1 := by omega
    rcases hjr with ⟨rfl, rfl⟩
    have hD0 : (∏' 𝔭 : HeightOneSpectrum (𝓞 K),
        UniformHypergraph.localEulerFactor H
          (1 / (Ideal.absNorm (𝔭.asIdeal ^ 1) : ℝ))) = 0 := by
      have hexp : ∀ t : ℕ, ∏' 𝔭 : HeightOneSpectrum (𝓞 K),
          UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ 1) : ℝ)) ≤
          Real.exp (- ∑ 𝔭 ∈ primesAboveFinset K (firstPrimes t),
            (1 : ℝ) / (Ideal.absNorm 𝔭.asIdeal : ℝ)) := fun t ↦ by
        have hle_prod := tprod_le_prod_of_unit_interval
          (localEulerFactor_absNorm_nonneg K H 1) hfac_le1 (primesAboveFinset K (firstPrimes t))
        refine hle_prod.trans ?_
        calc ∏ 𝔭 ∈ primesAboveFinset K (firstPrimes t),
              UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ 1) : ℝ))
            ≤ ∏ 𝔭 ∈ primesAboveFinset K (firstPrimes t),
                Real.exp (-((1 : ℝ) / (Ideal.absNorm 𝔭.asIdeal : ℝ))) := by
              refine Finset.prod_le_prod₀
                (fun 𝔭 _ ↦ localEulerFactor_absNorm_nonneg K H 1 𝔭) fun 𝔭 _ ↦ ?_
              rw [UniformHypergraph.localEulerFactor_one_uniform, pow_one]
              have hx0 : 0 ≤ (1 : ℝ) / (Ideal.absNorm 𝔭.asIdeal : ℝ) := by positivity
              have hx1 : (1 : ℝ) / (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 1 := by
                have hN : 1 ≤ Ideal.absNorm 𝔭.asIdeal :=
                  Nat.pos_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr 𝔭.ne_bot)
                exact div_le_one_of_le₀ (by exact_mod_cast hN) (Nat.cast_nonneg _)
              have hpow : (1 - (1 : ℝ) / (Ideal.absNorm 𝔭.asIdeal : ℝ)) ^ H.edges.card ≤
                  1 - (1 : ℝ) / (Ideal.absNorm 𝔭.asIdeal : ℝ) :=
                pow_le_of_le_one (sub_nonneg.mpr hx1) (sub_le_self 1 hx0)
                  (Finset.card_ne_zero.mpr hnot.2.2)
              have hexp1 := Real.add_one_le_exp (-((1 : ℝ) / (Ideal.absNorm 𝔭.asIdeal : ℝ)))
              exact hpow.trans (by linarith)
          _ = Real.exp (- ∑ 𝔭 ∈ primesAboveFinset K (firstPrimes t),
                (1 : ℝ) / (Ideal.absNorm 𝔭.asIdeal : ℝ)) := by
              rw [← Real.exp_sum, Finset.sum_neg_distrib]
      have hexp_lim : Tendsto (fun t : ℕ ↦ Real.exp (- ∑ 𝔭 ∈ primesAboveFinset K (firstPrimes t),
          (1 : ℝ) / (Ideal.absNorm 𝔭.asIdeal : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (tendsto_sum_one_div_absNorm_atTop K))
      have hle0 : (∏' 𝔭 : HeightOneSpectrum (𝓞 K),
          UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ 1) : ℝ))) ≤ 0 :=
        ge_of_tendsto hexp_lim (Eventually.of_forall hexp)
      exact le_antisymm hle0 (tprod_nonneg_of_unit_interval
        (localEulerFactor_absNorm_nonneg K H 1) hfac_le1)
    linarith
  · intro hcond
    rcases hcond with hj2 | hr2 | hempty
    · refine tprod_pos_of_summable_one_sub hfac_pos hfac_le1 ?_
      refine (summable_div_absNorm_sq K (by positivity :
          0 ≤ ((Fintype.card V - 1 : ℕ) : ℝ) ^ 2)).of_nonneg_of_le
        (fun 𝔭 ↦ sub_nonneg.mpr (hfac_le1 𝔭)) fun 𝔭 ↦ ?_
      have hx0 : 0 ≤ 1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ) := by positivity
      have hx1 : 1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ) ≤ 1 := by
        have hN : 1 ≤ Ideal.absNorm (𝔭.asIdeal ^ r) :=
          Nat.pos_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (pow_ne_zero r 𝔭.ne_bot))
        exact div_le_one_of_le₀ (by exact_mod_cast hN) (Nat.cast_nonneg _)
      have hbern := UniformHypergraph.bernoulli_le_localEulerFactor H hj2 hx0 hx1
      have hN1 : (1 : ℝ) ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ) := by
        exact_mod_cast Nat.pos_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr 𝔭.ne_bot)
      have hpow_le :
          (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ 2 ≤ (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ) ^ 2 := by
        rw [map_pow]; push_cast
        exact pow_le_pow_left₀ (by positivity) (le_self_pow₀ hN1 (by omega : r ≠ 0)) 2
      have hdiv_le : ((Fintype.card V - 1 : ℕ) : ℝ) ^ 2 *
            (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)) ^ 2 ≤
          ((Fintype.card V - 1 : ℕ) : ℝ) ^ 2 / (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ 2 := by
        rw [one_div_pow, mul_one_div]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
      linarith
    · refine tprod_pos_of_summable_one_sub hfac_pos hfac_le1 ?_
      refine (summable_div_absNorm_sq K (by positivity :
          0 ≤ (#H.edges : ℝ))).of_nonneg_of_le
        (fun 𝔭 ↦ sub_nonneg.mpr (hfac_le1 𝔭)) fun 𝔭 ↦ ?_
      have hx0 : 0 ≤ 1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ) := by positivity
      have hx1 : 1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ) ≤ 1 := by
        have hN : 1 ≤ Ideal.absNorm (𝔭.asIdeal ^ r) :=
          Nat.pos_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (pow_ne_zero r 𝔭.ne_bot))
        exact div_le_one_of_le₀ (by exact_mod_cast hN) (Nat.cast_nonneg _)
      have h1 := UniformHypergraph.one_sub_localEulerFactor_le H hx0 hx1
      have hN1 : (1 : ℝ) ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ) := by
        exact_mod_cast Nat.pos_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr 𝔭.ne_bot)
      have hpow_le :
          (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ 2 ≤ (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ) ^ j := by
        rw [map_pow]; push_cast
        have hpr :
            (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ 2 ≤ ((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ r) ^ 1 := by
          rw [pow_one]; exact pow_le_pow_right₀ hN1 hr2
        exact hpr.trans (pow_le_pow_right₀ (one_le_pow₀ hN1) hj)
      have hdiv_le : (#H.edges : ℝ) * (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)) ^ j ≤
          (#H.edges : ℝ) / (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ 2 := by
        rw [one_div_pow, mul_one_div]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
      exact h1.trans hdiv_le
    · have hfac : ∀ 𝔭 : HeightOneSpectrum (𝓞 K),
          UniformHypergraph.localEulerFactor H
            (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)) = 1 := by
        intro 𝔭
        rw [UniformHypergraph.localEulerFactor_eq_sum_bernoulliWeight,
          Finset.filter_true_of_mem, TauCeti.UniformHypergraph.sum_bernoulliWeight_eq_one]
        intro Q _; rw [H.isStrongIndep_iff]; simp [hempty]
      simp_rw [hfac, tprod_one]
      norm_num

/-- Joint non-vacuity witness on `K = CyclotomicField 20 ℚ` with its canonical integral basis,
`V = Fin 3`, `H = complete 2 (Fin 3)`, and `r = 1`: `relRPrimeSet K H 1` has strictly positive
`B`-box density equal to the Euler product over height-one prime ideals of `𝓞 K`. -/
theorem cyclotomic20_hasBoxDensity_complete_witness :
    let K := CyclotomicField 20 ℚ
    let B := NumberField.RingOfIntegers.basis K
    let H := TauCeti.UniformHypergraph.complete 2 (Fin 3)
    let D := ∏' 𝔭 : HeightOneSpectrum (𝓞 K),
      UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ 1) : ℝ))
    HasBoxDensity K B (relRPrimeSet K H 1) D ∧ 0 < D := by
  dsimp only
  exact ⟨hasBoxDensity_relRPrimeSet _ _ _ le_rfl (by decide) (by decide) (by decide),
    (tprod_localEulerFactor_nf_pos_iff _ _ le_rfl (by decide)).mpr (Or.inl le_rfl)⟩

end Theorem15AndCorollary25

/-! ### Section 2 Errata Witnesses -/

section Section2Errata

/-- Witness on `Q = ZMod 2`, `m = 2`, `k = 1`, and the empty `1`-uniform hypergraph:
`Nat.card ↥(zeroIndepTupleSet H (ZMod 2) 1) = 2`, which differs from
`indepSetCount H 1 * Nat.card (ZMod 2) ^ 1 * (Nat.card (ZMod 2) - 1) ^ (2 - 1) = 4`. -/
theorem exists_zeroIndepTupleSet_zmod2_erratum_witness :
    let H := TauCeti.UniformHypergraph.empty 1 (Fin 2)
    Nat.card ↥(UniformHypergraph.zeroIndepTupleSet H (ZMod 2) 1) = 2 ∧
      Nat.card ↥(UniformHypergraph.zeroIndepTupleSet H (ZMod 2) 1) ≠
        UniformHypergraph.indepSetCount H 1 * Nat.card (ZMod 2) ^ 1 *
          (Nat.card (ZMod 2) - 1) ^ (2 - 1) := by
  dsimp only
  rw [UniformHypergraph.natCard_zeroIndepTupleSet, UniformHypergraph.indepSetCount_empty,
    Nat.card_zmod]
  decide

/-- Witness over `ℚ` with `V = Fin 3`, `H = complete 2 (Fin 3)`, `r = 1`, and `S₁ = {2}`:
the tuple `(3, 3, 1)` belongs to `relRPrimeOverSet ℚ H 1 (firstPrimes 1)` and lies outside
`relRPrimeSet ℚ H 1`, yet no height-one prime `𝔭` contains all three coordinates since `1 ∉ 𝔭`. -/
theorem exists_relRPrimeOverSet_sdiff_erratum_witness_rat :
    ∃ z : Fin 3 → 𝓞 ℚ,
      z ∈ relRPrimeOverSet ℚ (TauCeti.UniformHypergraph.complete 2 (Fin 3)) 1 (firstPrimes 1) ∧
      z ∉ relRPrimeSet ℚ (TauCeti.UniformHypergraph.complete 2 (Fin 3)) 1 ∧
      ¬ ∃ 𝔭 : HeightOneSpectrum (𝓞 ℚ),
        𝔭 ∉ primesAboveFinset ℚ (firstPrimes 1) ∧ ∀ v : Fin 3, z v ∈ 𝔭.asIdeal ^ 1 := by
  let z : Fin 3 → 𝓞 ℚ := fun i ↦ if i = 2 then 1 else 3
  refine ⟨z, ?_, ?_, ?_⟩
  · rw [mem_relRPrimeOverSet_iff]; intro 𝔭 h𝔭 e he hall
    rw [mem_primesAboveFinset_iff] at h𝔭
    rcases h𝔭 with ⟨p, hp, h𝔭p⟩
    have hp2 : p = 2 := by
      have h1 : firstPrimes 1 = {2} := by
        rw [firstPrimes_def, Finset.range_one, Finset.image_singleton, Nat.nth_prime_zero_eq_two]
      exact Finset.mem_singleton.mp (h1 ▸ hp)
    subst hp2
    have htwo : (2 : 𝓞 ℚ) ∈ 𝔭.asIdeal := by
      have hmemZ : ((2 : ℕ) : ℤ) ∈ 𝔭.asIdeal.under ℤ := by
        rw [← (NumberField.mem_primesOverNat_iff.mp h𝔭p).over]
        exact Ideal.subset_span (Set.mem_singleton _)
      simpa [Ideal.under_def, Ideal.mem_comap] using hmemZ
    obtain ⟨v, hv⟩ := Finset.card_pos.mp
      (show 0 < e.card by rw [TauCeti.UniformHypergraph.mem_edges_complete.mp he]; omega)
    have hzv : z v ∈ 𝔭.asIdeal := by simpa [pow_one] using hall v hv
    rcases show z v = 1 ∨ z v = 3 by dsimp only [z]; split_ifs <;> simp with h1 | h3
    · exact 𝔭.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (h1 ▸ hzv) isUnit_one)
    · have h1mem : (1 : 𝓞 ℚ) ∈ 𝔭.asIdeal := by
        have hsub : (3 : 𝓞 ℚ) - (2 : 𝓞 ℚ) = 1 := by norm_num
        exact hsub ▸ 𝔭.asIdeal.sub_mem (h3 ▸ hzv) htwo
      exact 𝔭.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)
  · intro hzE
    rw [mem_relRPrimeSet_iff, UniformHypergraph.isRelativelyRPrime_iff_heightOneSpectrum
      (NumberField.RingOfIntegers.not_isField ℚ)] at hzE
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨𝔭, h𝔭p, -, -, -, _, _⟩ := NumberField.exists_primesOverNat_rat_witness 3
    have h3mem : (3 : 𝓞 ℚ) ∈ 𝔭.asIdeal := by
      have hmemZ : ((3 : ℕ) : ℤ) ∈ 𝔭.asIdeal.under ℤ := by
        rw [← (NumberField.mem_primesOverNat_iff.mp h𝔭p).over]
        exact Ideal.subset_span (Set.mem_singleton _)
      simpa [Ideal.under_def, Ideal.mem_comap] using hmemZ
    have he : ({0, 1} : Finset (Fin 3)) ∈
        (TauCeti.UniformHypergraph.complete 2 (Fin 3)).edges :=
      TauCeti.UniformHypergraph.mem_edges_complete.mpr (by decide)
    refine hzE 𝔭 {0, 1} he fun v hv ↦ ?_
    rw [pow_one]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [z, h3mem]
  · rintro ⟨𝔭, -, h𝔭⟩
    have h1 : (1 : 𝓞 ℚ) ∈ 𝔭.asIdeal := by simpa [z, pow_one] using h𝔭 2
    exact 𝔭.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

/-- Witness in `K = CyclotomicField 20 ℚ` at `p = 5`: `[K : ℚ] = 8`, `g = 2`, and `D₅ = 2 < 8`,
so `(relRPrimeOverSet K H 1 {5} ∩ tupleBox B (Fin 1) 5).ncard` (`= 2^8 · 5^8`) strictly differs
from the expression placing `5 ^ (8 - 2)` inside the inner product over `𝔭 ∣ (5)` (`= 2^8 · 5^14`).
-/
theorem cyclotomic20_primesOverNat_five_erratum_witness :
    let K := CyclotomicField 20 ℚ
    Module.finrank ℚ K = 8 ∧
      (NumberField.primesOverNat K 5).card = 2 ∧
      (∑ 𝔭 ∈ NumberField.primesOverNat K 5, NumberField.inertiaDegNat K 5 𝔭) = 2 ∧
      let H := TauCeti.UniformHypergraph.empty 1 (Fin 1)
      let B := NumberField.RingOfIntegers.basis K
      (relRPrimeOverSet K H 1 {5} ∩ ↑(tupleBox B (Fin 1) (1 * prodPrimePow {5} 1))).ncard ≠
        (2 * 1) ^ (1 * Module.finrank ℚ K) *
          ∏ 𝔭 ∈ NumberField.primesOverNat K 5,
            5 ^ (1 * 1 * (Module.finrank ℚ K -
              ∑ 𝔭' ∈ NumberField.primesOverNat K 5, NumberField.inertiaDegNat K 5 𝔭')) *
            ∑ k ∈ Finset.Iic 1, UniformHypergraph.indepSetCount H k *
              (Ideal.absNorm (𝔭.asIdeal ^ 1) - 1) ^ (1 - k) := by
  classical
  let K := CyclotomicField 20 ℚ
  have _ : IsCyclotomicExtension {20} ℚ K := CyclotomicField.isCyclotomicExtension 20 ℚ
  have hfin : Module.finrank ℚ K = 8 := by
    rw [IsCyclotomicExtension.finrank K
      (Polynomial.cyclotomic.irreducible_rat (n := 20) (by decide))]
    decide
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h_ef : ∀ 𝔭 ∈ NumberField.primesOverNat K 5,
      NumberField.inertiaDegNat K 5 𝔭 = 1 ∧
        NumberField.ramificationIdxNat K 5 𝔭 = 4 := by
    intro 𝔭 h𝔭
    have _ : 𝔭.asIdeal.IsPrime := 𝔭.isPrime
    have _ : 𝔭.asIdeal.LiesOver (Ideal.span ({(5 : ℤ)} : Set ℤ)) :=
      NumberField.mem_primesOverNat_iff.mp h𝔭
    have hf : Ideal.inertiaDeg 𝔭.asIdeal ℤ = 1 := by
      rw [IsCyclotomicExtension.Rat.inertiaDeg_eq (n := 20) (m := 4) (p := 5) (k := 0) K
        𝔭.asIdeal rfl (by decide)]
      rw [show ((5 : ℕ) : ZMod 4) = 1 by decide, orderOf_one]
    have he : Ideal.ramificationIdx 𝔭.asIdeal ℤ = 4 := by
      rw [IsCyclotomicExtension.Rat.ramificationIdx_eq (n := 20) (m := 4) (p := 5) (k := 0) K
        𝔭.asIdeal rfl (by decide)]
      norm_num
    exact ⟨(NumberField.inertiaDegNat_of_mem h𝔭).trans hf,
      (NumberField.ramificationIdxNat_of_mem h𝔭).trans he⟩
  have hcard : (NumberField.primesOverNat K 5).card = 2 := by
    have hsum := NumberField.sum_ramificationIdxNat_mul_inertiaDegNat K 5
    rw [hfin] at hsum
    have h4 : ∑ 𝔭 ∈ NumberField.primesOverNat K 5,
        NumberField.ramificationIdxNat K 5 𝔭 * NumberField.inertiaDegNat K 5 𝔭 =
        (NumberField.primesOverNat K 5).card * 4 := by
      rw [Finset.sum_congr rfl fun 𝔭 h𝔭 ↦ by rw [(h_ef 𝔭 h𝔭).1, (h_ef 𝔭 h𝔭).2],
        Finset.sum_const, smul_eq_mul]
    rw [h4] at hsum; omega
  have hD5 : ∑ 𝔭 ∈ NumberField.primesOverNat K 5, NumberField.inertiaDegNat K 5 𝔭 = 2 := by
    rw [Finset.sum_congr rfl fun 𝔭 h𝔭 ↦ (h_ef 𝔭 h𝔭).1, Finset.sum_const, smul_eq_mul, hcard]
  refine ⟨hfin, hcard, hD5, ?_⟩
  dsimp only
  have hS5 : ∀ p ∈ ({5} : Finset ℕ), p.Prime := fun p hp ↦ by
    simp only [Finset.mem_singleton] at hp; subst hp; decide
  have htrue := ncard_relRPrimeOverSet_inter_tupleBox_mul_prodPrimePow K
    (NumberField.RingOfIntegers.basis K) (TauCeti.UniformHypergraph.empty 1 (Fin 1)) 1 hS5 1
  have hIic1 : Finset.Iic 1 = {0, 1} := by decide
  have hinner : ∀ 𝔭 ∈ NumberField.primesOverNat K 5,
      (∑ k ∈ Finset.Iic 1,
        UniformHypergraph.indepSetCount (TauCeti.UniformHypergraph.empty 1 (Fin 1)) k *
          (Ideal.absNorm (𝔭.asIdeal ^ 1) - 1) ^ (1 - k)) = 5 := fun 𝔭 h𝔭 ↦ by
    have hN : Ideal.absNorm (𝔭.asIdeal ^ 1) = 5 := by
      rw [pow_one, NumberField.absNorm_eq_pow_inertiaDegNat h𝔭, (h_ef 𝔭 h𝔭).1, pow_one]
    rw [hIic1, Finset.sum_pair (by decide), hN]
    simp
  rw [htrue, Fintype.card_fin, hfin, hD5]
  have hLHS :
      (2 * 1) ^ (1 * 8) *
          (∏ p ∈ ({5} : Finset ℕ), (p ^ (1 * (8 - ∑ 𝔭 ∈ NumberField.primesOverNat K p,
            NumberField.inertiaDegNat K p 𝔭))) ^ 1) *
          (∏ p ∈ ({5} : Finset ℕ), ∏ 𝔭 ∈ NumberField.primesOverNat K p,
            ∑ k ∈ Finset.Iic 1,
              UniformHypergraph.indepSetCount (TauCeti.UniformHypergraph.empty 1 (Fin 1)) k *
                (Ideal.absNorm (𝔭.asIdeal ^ 1) - 1) ^ (1 - k)) = 2 ^ 8 * 5 ^ 8 := by
    rw [Finset.prod_singleton, Finset.prod_singleton, hD5,
      Finset.prod_congr rfl hinner, Finset.prod_const, hcard]
    norm_num
  have hRHS :
      (2 * 1) ^ (1 * 8) *
          ∏ 𝔭 ∈ NumberField.primesOverNat K 5,
            5 ^ (1 * 1 * (8 - 2)) *
              ∑ k ∈ Finset.Iic 1,
                UniformHypergraph.indepSetCount (TauCeti.UniformHypergraph.empty 1 (Fin 1)) k *
                  (Ideal.absNorm (𝔭.asIdeal ^ 1) - 1) ^ (1 - k) = 2 ^ 8 * 5 ^ 14 := by
    rw [Finset.prod_congr rfl fun 𝔭 h𝔭 ↦ by rw [hinner 𝔭 h𝔭], Finset.prod_const, hcard]
    norm_num
  rw [hLHS, hRHS]
  decide

end Section2Errata

end Papers.arxiv_2106_14061

end
