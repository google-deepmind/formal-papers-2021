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

public import Mathlib.NumberTheory.PrimeCounting
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.PrimesCongruent

/-!
# Primes in Arithmetic Progressions for Lower Bounds on $B_k[g]$ Sets

This module formalizes the prime-counting density argument at the end of Section 3 of
Johnston, Tait, and Timmons (`arXiv:2105.03706v2`, lines 455--486). We define the natural-number
counting function $\pi(x; c, m)$ (`Papers.arxiv_2105_03706.primesCongruentCount`), identify
its real cast with the Dedekind-domain prime-counting function `TauCeti.primeCount ℚ` on
height-one primes of `𝓞 ℚ`, deduce the prime number theorem in arithmetic progressions in
asymptotic ratio form, prove strict monotonicity of $x \mapsto x / \log x$ on $(e, \infty)$,
and establish eventual existence of a prime $q \equiv 1 \pmod{g}$ in the progression window
$[\lfloor (1 - \varepsilon)^{1/k}(gn)^{1/k}\rfloor, \lfloor (gn)^{1/k}\rfloor]$ satisfying
$(q^k - 1) / g \le n$.

## Main declarations

* `Papers.arxiv_2105_03706.primesCongruentCount`: number of primes $p \le x$ satisfying
  $p \equiv c \pmod{m}$.
* `Papers.arxiv_2105_03706.primesCongruentCount_def`: unfolding identity for
  `Papers.arxiv_2105_03706.primesCongruentCount`.
* `Papers.arxiv_2105_03706.primesCongruentCount_mono`: monotonicity of
  `Papers.arxiv_2105_03706.primesCongruentCount` in the cutoff.
* `Papers.arxiv_2105_03706.primesCongruentCount_mod_one`: modulus-`1` specialization
  `π(x; c, 1) = π(x)`.
* `Papers.arxiv_2105_03706.cast_primesCongruentCount_eq_primeCount` and
  `Papers.arxiv_2105_03706.cast_primesCongruentCount_natFloor_eq_primeCount`: identification of
  `Papers.arxiv_2105_03706.primesCongruentCount` with `TauCeti.primeCount ℚ` via absolute norms
  of primes of `𝓞 ℚ`.
* `Papers.arxiv_2105_03706.tendsto_primesCongruentCount_div_div_log` and
  `Papers.arxiv_2105_03706.tendsto_primesCongruentCount_nat_div_div_log`: prime number theorem in
  arithmetic progressions, $\pi(x; c, m) / (x / \log x) \to 1 / \varphi(m)$ for $\gcd(c, m) = 1$.
* `Papers.arxiv_2105_03706.strictMonoOn_div_log`: strict monotonicity of $x \mapsto x / \log x$
  on $(e, \infty)$.
* `Papers.arxiv_2105_03706.eventually_exists_prime_in_progression_window`: eventual positivity
  of $\pi(\beta; 1, g) - \pi(\alpha; 1, g)$ and existence of a prime $q \equiv 1 \pmod{g}$ in
  $[\alpha, \beta]$ with $(q^k - 1) / g \le n$.

## Source correspondence

* Section 3, definition of $\pi(x; c, m)$ (`main.tex`, lines 456--458) ↔
  `Papers.arxiv_2105_03706.primesCongruentCount`.
* Section 3, prime number theorem in arithmetic progressions (`main.tex`,
  lines 458--462) ↔ `Papers.arxiv_2105_03706.tendsto_primesCongruentCount_div_div_log`,
  `Papers.arxiv_2105_03706.tendsto_primesCongruentCount_nat_div_div_log`.
* Section 3, strict growth of $x / \log x$ for $x > e$ (`main.tex`,
  lines 472--473) ↔ `Papers.arxiv_2105_03706.strictMonoOn_div_log`.
* Section 3, equation (3.3) and prime selection (`main.tex`,
  lines 463--479) ↔ `Papers.arxiv_2105_03706.eventually_exists_prime_in_progression_window`.

## Formalization notes

* In the progression window $\alpha = \lfloor (1 - \varepsilon)^{1/k} (gn)^{1/k} \rfloor$, the
  parameter $\varepsilon > 0$ is restricted to $\varepsilon < 1$ so that the real base
  $1 - \varepsilon$ is strictly positive (which is without loss of generality as
  $\varepsilon \to 0^+$). The prime number theorem in arithmetic progressions is formalized in its
  asymptotic ratio form $\pi(x; c, m) / (x / \log x) \to 1 / \varphi(m)$ from `TauCeti`, which
  directly yields $\pi(\beta; 1, g) > \pi(\alpha; 1, g)$ for all sufficiently large $n$.
-/

public section

namespace Papers.arxiv_2105_03706

open Filter
open scoped Topology NumberField

private lemma hasDerivAt_div_log {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun u : ℝ ↦ u / Real.log u) ((Real.log x)⁻¹ - (Real.log x ^ 2)⁻¹) x := by
  simpa only [pow_one, Nat.cast_one, one_mul] using
    TauCeti.Real.hasDerivAt_div_log_pow 1 (Real.log_pos hx).ne'

/-- The function `x ↦ x / log x` is strictly increasing on `(exp 1, ∞)`. -/
theorem strictMonoOn_div_log :
    StrictMonoOn (fun x : ℝ ↦ x / Real.log x) (Set.Ioi (Real.exp 1)) := by
  have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hone_lt_exp : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  refine strictMonoOn_of_deriv_pos (convex_Ioi (Real.exp 1)) ?_ ?_
  · intro x hx
    exact (hasDerivAt_div_log (hone_lt_exp.trans hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [isOpen_Ioi.interior_eq] at hx
    have hx1 : (1 : ℝ) < x := hone_lt_exp.trans hx
    have hlog_gt_one : 1 < Real.log x := by
      simpa only [Real.log_exp] using Real.log_lt_log hexp_pos hx
    have hlog_pos : 0 < Real.log x := zero_lt_one.trans hlog_gt_one
    rw [(hasDerivAt_div_log hx1).deriv]
    have hsub : (Real.log x)⁻¹ - (Real.log x ^ 2)⁻¹ = (Real.log x - 1) / Real.log x ^ 2 := by
      field_simp [hlog_pos.ne']
    rw [hsub]
    exact div_pos (sub_pos.mpr hlog_gt_one) (sq_pos_of_pos hlog_pos)

/-- The prime-counting function in an arithmetic progression, counting primes `p ≤ x` satisfying
`p ≡ c [MOD m]`. -/
def primesCongruentCount (x c m : ℕ) : ℕ :=
  ((Nat.primesLE x).filter fun p ↦ p % m = c % m).card

/-- Unfolding identity for `Papers.arxiv_2105_03706.primesCongruentCount`. -/
theorem primesCongruentCount_def (x c m : ℕ) :
    primesCongruentCount x c m = ((Nat.primesLE x).filter fun p ↦ p % m = c % m).card := by
  rw [primesCongruentCount]

@[simp]
theorem primesCongruentCount_zero (c m : ℕ) : primesCongruentCount 0 c m = 0 := by
  simp [primesCongruentCount]

@[simp]
theorem primesCongruentCount_one (c m : ℕ) : primesCongruentCount 1 c m = 0 := by
  simp [primesCongruentCount]

/-- `Papers.arxiv_2105_03706.primesCongruentCount` is monotone in the cutoff `x`. -/
theorem primesCongruentCount_mono {x₁ x₂ : ℕ} (hx : x₁ ≤ x₂) (c m : ℕ) :
    primesCongruentCount x₁ c m ≤ primesCongruentCount x₂ c m :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Nat.primesLE_mono hx))

/-- Modulo `1`, every prime belongs to the progression, recovering `Nat.primeCounting`. -/
@[simp]
theorem primesCongruentCount_mod_one (x c : ℕ) :
    primesCongruentCount x c 1 = Nat.primeCounting x := by
  simp [primesCongruentCount, Nat.mod_one]

/-- At an integer cutoff `n`, `Papers.arxiv_2105_03706.primesCongruentCount n c m` agrees with
`TauCeti.primeCount ℚ` on the set of height-one primes of `𝓞 ℚ` whose absolute norm is
congruent to `c` modulo `m`. -/
theorem cast_primesCongruentCount_eq_primeCount (n c m : ℕ) :
    (primesCongruentCount n c m : ℝ) =
      TauCeti.primeCount ℚ
        {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal % m = c % m}
        (n : ℝ) := by
  classical
  let S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :=
    {𝔭 | Ideal.absNorm 𝔭.asIdeal % m = c % m}
  rw [TauCeti.primeCount_eq_card S (n : ℝ), primesCongruentCount_def]
  congr 1
  symm
  refine Finset.card_bij (fun 𝔭 _ ↦ Ideal.absNorm 𝔭.asIdeal) ?_ ?_ ?_
  · intro 𝔭 h𝔭
    rw [Finset.mem_filter, TauCeti.mem_normLE_natCast] at h𝔭
    rw [Finset.mem_filter, Nat.mem_primesLE]
    have hprime : (Ideal.absNorm 𝔭.asIdeal).Prime := by
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
      exact Rat.HeightOneSpectrum.prime_natGenerator 𝔭
    exact ⟨⟨h𝔭.1, hprime⟩, h𝔭.2⟩
  · intro 𝔭₁ _ 𝔭₂ _ hnorm
    apply IsDedekindDomain.HeightOneSpectrum.ext
    rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self 𝔭₁.asIdeal,
      ← Rat.RingOfIntegers.ideal_span_absNorm_eq_self 𝔭₂.asIdeal, hnorm]
  · intro p hp
    rw [Finset.mem_filter, Nat.mem_primesLE] at hp
    obtain ⟨⟨hle, hprime⟩, hmod⟩ := hp
    obtain ⟨𝔭, h𝔭⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hprime
    refine ⟨𝔭, ?_, h𝔭⟩
    rw [Finset.mem_filter, TauCeti.mem_normLE_natCast]
    exact ⟨h𝔭.le.trans hle, by simpa only [S, Set.mem_ofPred_eq, h𝔭] using hmod⟩

/-- At any real cutoff `x`, `Papers.arxiv_2105_03706.primesCongruentCount ⌊x⌋₊ c m` agrees with
`TauCeti.primeCount ℚ` on the set of height-one primes of `𝓞 ℚ` whose absolute norm is
congruent to `c` modulo `m`. -/
theorem cast_primesCongruentCount_natFloor_eq_primeCount (x : ℝ) (c m : ℕ) :
    (primesCongruentCount ⌊x⌋₊ c m : ℝ) =
      TauCeti.primeCount ℚ
        {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal % m = c % m}
        x := by
  rw [TauCeti.primeCount_eq_primeCount_natFloor, cast_primesCongruentCount_eq_primeCount]

/-- **Prime number theorem in arithmetic progressions** along real cutoffs: for `1 ≤ m` and
`Nat.Coprime c m`, the ratio `π(⌊x⌋₊; c, m) / (x / log x)` tends to `1 / φ(m)` as `x → ∞`. -/
theorem tendsto_primesCongruentCount_div_div_log {c m : ℕ} (hm : 1 ≤ m) (hcop : Nat.Coprime c m) :
    Filter.Tendsto
      (fun x : ℝ ↦ (primesCongruentCount ⌊x⌋₊ c m : ℝ) / (x / Real.log x))
      Filter.atTop (nhds (1 / (Nat.totient m : ℝ))) := by
  have : NeZero m := ⟨by omega⟩
  have ha : IsUnit (c : ZMod m) := (ZMod.isUnit_iff_coprime c m).mpr hcop
  simpa only [← cast_primesCongruentCount_natFloor_eq_primeCount] using
    NumberField.Chebotarev.tendsto_primeCount_primesCongruent m c ha

/-- **Prime number theorem in arithmetic progressions** along natural-number cutoffs: for `1 ≤ m`
and `Nat.Coprime c m`, the ratio `π(n; c, m) / (n / log n)` tends to `1 / φ(m)` as `n → ∞`. -/
theorem tendsto_primesCongruentCount_nat_div_div_log {c m : ℕ} (hm : 1 ≤ m)
    (hcop : Nat.Coprime c m) :
    Filter.Tendsto
      (fun n : ℕ ↦ (primesCongruentCount n c m : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      Filter.atTop (nhds (1 / (Nat.totient m : ℝ))) := by
  have h := (tendsto_primesCongruentCount_div_div_log hm hcop).comp tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, Nat.floor_natCast] using h

/-- If a real sequence `u` tends to `+∞`, then `⌊u n⌋₊ / u n` tends to `1`. -/
private lemma tendsto_natFloor_div_self {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) :
    Tendsto (fun n ↦ (⌊u n⌋₊ : ℝ) / u n) atTop (nhds 1) := by
  have hlow : Tendsto (fun n ↦ 1 - (u n)⁻¹) atTop (nhds 1) := by
    simpa only [sub_zero, Function.comp_def] using
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hu)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hu.eventually_ge_atTop 1] with n hn
    have hu_pos : 0 < u n := zero_lt_one.trans_le hn
    have hlt : u n - 1 ≤ (⌊u n⌋₊ : ℝ) := (Nat.sub_one_lt_floor (u n)).le
    rw [le_div_iff₀ hu_pos]
    calc
      (1 - (u n)⁻¹) * u n = u n - 1 := by field_simp [hu_pos.ne']
      _ ≤ (⌊u n⌋₊ : ℝ) := hlt
  · filter_upwards [hu.eventually_ge_atTop 1] with n hn
    have hu_pos : 0 < u n := zero_lt_one.trans_le hn
    exact (div_le_one hu_pos).mpr (Nat.floor_le hu_pos.le)

/-- If `α n → ∞` and `(α n : ℝ) / (β n : ℝ) → r` with `0 < r`, then
`log (β n) / log (α n) → 1`. -/
private lemma tendsto_log_div_log_of_tendsto_ratio {α β : ℕ → ℕ} {r : ℝ} (hr : 0 < r)
    (hα : Tendsto α atTop atTop)
    (hratio : Tendsto (fun n ↦ (α n : ℝ) / (β n : ℝ)) atTop (nhds r)) :
    Tendsto (fun n ↦ Real.log (β n : ℝ) / Real.log (α n : ℝ)) atTop (nhds 1) := by
  have hinv : Tendsto (fun n ↦ (β n : ℝ) / (α n : ℝ)) atTop (nhds r⁻¹) := by
    simpa only [inv_div] using hratio.inv₀ hr.ne'
  have hlog_inv : Tendsto (fun n ↦ Real.log ((β n : ℝ) / (α n : ℝ))) atTop (nhds (Real.log r⁻¹)) :=
    (Real.continuousAt_log (inv_ne_zero hr.ne')).tendsto.comp hinv
  have hlog_α : Tendsto (fun n ↦ Real.log (α n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hα)
  have hquot :
      Tendsto (fun n ↦ 1 + Real.log ((β n : ℝ) / (α n : ℝ)) / Real.log (α n : ℝ))
        atTop (nhds 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add (hlog_inv.div_atTop hlog_α)
  refine hquot.congr' ?_
  filter_upwards [hα.eventually_ge_atTop 2,
    (tendsto_order.mp hinv).1 0 (inv_pos.mpr hr)] with n hα2 hpos
  have hα_pos : (0 : ℝ) < (α n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_ne : Real.log (α n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < α n by omega))).ne'
  have hβ_eq : (β n : ℝ) = (α n : ℝ) * ((β n : ℝ) / (α n : ℝ)) := by
    field_simp [hα_pos.ne']
  calc
    1 + Real.log ((β n : ℝ) / (α n : ℝ)) / Real.log (α n : ℝ)
      = (Real.log (α n : ℝ) + Real.log ((β n : ℝ) / (α n : ℝ))) / Real.log (α n : ℝ) := by
          rw [add_div, div_self hlog_ne]
    _ = Real.log ((α n : ℝ) * ((β n : ℝ) / (α n : ℝ))) / Real.log (α n : ℝ) := by
          rw [← Real.log_mul hα_pos.ne' hpos.ne']
    _ = Real.log (β n : ℝ) / Real.log (α n : ℝ) := by rw [← hβ_eq]

/-- Extraction of a prime `q ≡ 1 [MOD g]` in `[α, β]` with `(q ^ k - 1) / g ≤ n` from a strict
increase `π(α; 1, g) < π(β; 1, g)` at `β = ⌊(g * n) ^ (1 / k)⌋₊`. -/
private lemma exists_prime_of_primesCongruentCount_lt {k g n α : ℕ} (hk : 2 ≤ k)
    (hcount :
      primesCongruentCount α 1 g <
        primesCongruentCount ⌊((g * n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ 1 g) :
    ∃ q : ℕ,
      q.Prime ∧
        g ∣ q - 1 ∧
          α ≤ q ∧
            q ≤ ⌊((g * n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ ∧
              (q ^ k - 1) / g ≤ n := by
  let b : ℝ := ((g * n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ))
  let β : ℕ := ⌊b⌋₊
  have hsdiff :
      (((Nat.primesLE β).filter fun q ↦ q % g = 1 % g) \
        ((Nat.primesLE α).filter fun q ↦ q % g = 1 % g)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub := Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact (not_le_of_gt hcount) (Finset.card_le_card hsub)
  obtain ⟨q, hq⟩ := hsdiff
  rw [Finset.mem_sdiff, Finset.mem_filter, Nat.mem_primesLE, Finset.mem_filter,
    Nat.mem_primesLE] at hq
  obtain ⟨⟨⟨hqβ, hqprime⟩, hqmod⟩, hnotα⟩ := hq
  have hαq : α ≤ q := by
    by_contra! hlt
    exact hnotα ⟨⟨hlt.le, hqprime⟩, hqmod⟩
  have hdvd : g ∣ q - 1 := (Nat.modEq_iff_dvd' hqprime.one_le).mp hqmod.symm
  have hpow_le : (q ^ k - 1) / g ≤ n := by
    have hb_nonneg : 0 ≤ b := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hq_le_b : (q : ℝ) ≤ b :=
      (Nat.cast_le.mpr hqβ).trans (Nat.floor_le hb_nonneg)
    have hk_ne : (k : ℝ) ≠ 0 := by
      have : 0 < k := by omega
      exact_mod_cast this.ne'
    have hqk_real : ((q ^ k : ℕ) : ℝ) ≤ ((g * n : ℕ) : ℝ) := by
      calc
        ((q ^ k : ℕ) : ℝ) = (q : ℝ) ^ k := Nat.cast_pow q k
        _ ≤ b ^ k := pow_le_pow_left₀ (Nat.cast_nonneg q) hq_le_b k
        _ = (((g * n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ (k : ℝ) := by rw [Real.rpow_natCast]
        _ = ((g * n : ℕ) : ℝ) ^ (((1 : ℝ) / (k : ℝ)) * (k : ℝ)) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _)]
        _ = ((g * n : ℕ) : ℝ) := by rw [one_div_mul_cancel hk_ne, Real.rpow_one]
    have hqk_nat : q ^ k - 1 ≤ g * n :=
      (Nat.sub_le _ _).trans (Nat.cast_le.mp hqk_real)
    exact Nat.div_le_of_le_mul hqk_nat
  exact ⟨q, hqprime, hdvd, hαq, hqβ, hpow_le⟩

/-- For `2 ≤ k`, `1 ≤ g`, and `0 < ε < 1`, for all sufficiently large `n` there are strictly more
primes congruent to `1` modulo `g` at most `β = ⌊(gn)^(1/k)⌋₊` than at most
`α = ⌊(1 - ε)^(1/k) (gn)^(1/k)⌋₊`, yielding a prime `q ≡ 1 (mod g)` in `[α, β]` with
`(q ^ k - 1) / g ≤ n`. -/
theorem eventually_exists_prime_in_progression_window {k g : ℕ} (hk : 2 ≤ k) (hg : 1 ≤ g)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let α := ⌊(1 - ε) ^ ((1 : ℝ) / (k : ℝ)) * ((g * n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊
      let β := ⌊((g * n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊
      primesCongruentCount α 1 g < primesCongruentCount β 1 g ∧
        ∃ q : ℕ, q.Prime ∧ g ∣ q - 1 ∧ α ≤ q ∧ q ≤ β ∧ (q ^ k - 1) / g ≤ n := by
  let p : ℝ := (1 : ℝ) / (k : ℝ)
  have hp_pos : 0 < p := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : 0 < k := by omega
      exact_mod_cast this
    exact one_div_pos.mpr hk_pos
  let r : ℝ := (1 - ε) ^ p
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (sub_pos.mpr hε1) p
  have hr_lt_one : r < 1 := Real.rpow_lt_one (sub_nonneg.mpr hε1.le) (sub_lt_self 1 hε0) hp_pos
  let b : ℕ → ℝ := fun n ↦ ((g * n : ℕ) : ℝ) ^ p
  let a : ℕ → ℝ := fun n ↦ r * b n
  let β : ℕ → ℕ := fun n ↦ ⌊b n⌋₊
  let α : ℕ → ℕ := fun n ↦ ⌊a n⌋₊
  have hgn_atTop : Tendsto (fun n : ℕ ↦ ((g * n : ℕ) : ℝ)) atTop atTop := by
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
    simpa only [Nat.cast_mul] using tendsto_natCast_atTop_atTop.const_mul_atTop hg_pos
  have hb_atTop : Tendsto b atTop atTop := (_root_.tendsto_rpow_atTop hp_pos).comp hgn_atTop
  have ha_atTop : Tendsto a atTop atTop := hb_atTop.const_mul_atTop hr_pos
  have hfloor_atTop : Tendsto (Nat.floor : ℝ → ℕ) atTop atTop :=
    Nat.floor_mono.tendsto_atTop_atTop fun m ↦ ⟨(m : ℝ), by rw [Nat.floor_natCast]⟩
  have hβ_atTop : Tendsto β atTop atTop := hfloor_atTop.comp hb_atTop
  have hα_atTop : Tendsto α atTop atTop := hfloor_atTop.comp ha_atTop
  have hratio : Tendsto (fun n ↦ (α n : ℝ) / (β n : ℝ)) atTop (nhds r) := by
    have h1 := tendsto_natFloor_div_self ha_atTop
    have h2 := (tendsto_natFloor_div_self hb_atTop).inv₀ one_ne_zero
    have hmul :
        Tendsto (fun n ↦ ((α n : ℝ) / a n) * r * ((β n : ℝ) / b n)⁻¹) atTop (nhds r) := by
      simpa only [one_mul, inv_one, mul_one] using (h1.mul_const r).mul h2
    refine hmul.congr' ?_
    filter_upwards [hb_atTop.eventually_ge_atTop 1] with n hbn
    have hb_pos : 0 < b n := zero_lt_one.trans_le hbn
    have hβ_pos : (0 : ℝ) < (β n : ℝ) := by
      have h1β : 1 ≤ β n := Nat.le_floor (by simpa only [Nat.cast_one] using hbn)
      exact Nat.cast_pos.mpr (by omega)
    dsimp only [α, β, a]
    field_simp [hr_pos.ne', hb_pos.ne', hβ_pos.ne']
  have hlog_ratio : Tendsto (fun n ↦ Real.log (β n : ℝ) / Real.log (α n : ℝ)) atTop (nhds 1) :=
    tendsto_log_div_log_of_tendsto_ratio hr_pos hα_atTop hratio
  have hpnt_β :=
    (tendsto_primesCongruentCount_nat_div_div_log hg (Nat.coprime_one_left g)).comp hβ_atTop
  have hpnt_α :=
    (tendsto_primesCongruentCount_nat_div_div_log hg (Nat.coprime_one_left g)).comp hα_atTop
  have hterm_α :
      Tendsto (fun n ↦ (primesCongruentCount (α n) 1 g : ℝ) / ((β n : ℝ) / Real.log (β n : ℝ)))
        atTop (nhds (r / (Nat.totient g : ℝ))) := by
    have hprod :
        Tendsto
          (fun n ↦
            ((primesCongruentCount (α n) 1 g : ℝ) / ((α n : ℝ) / Real.log (α n : ℝ))) *
              ((α n : ℝ) / (β n : ℝ)) *
              (Real.log (β n : ℝ) / Real.log (α n : ℝ)))
          atTop (nhds (r / (Nat.totient g : ℝ))) := by
      have h := (hpnt_α.mul hratio).mul hlog_ratio
      have hlim_eq : 1 / (Nat.totient g : ℝ) * r * 1 = r / (Nat.totient g : ℝ) := by ring
      rw [hlim_eq] at h
      simpa only [Function.comp_def] using h
    refine hprod.congr' ?_
    filter_upwards [hα_atTop.eventually_ge_atTop 2, hβ_atTop.eventually_ge_atTop 2] with n hα2 hβ2
    have hα_ne : (α n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hβ_ne : (β n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlogα_ne : Real.log (α n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < α n by omega))).ne'
    have hlogβ_ne : Real.log (β n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < β n by omega))).ne'
    field_simp [hα_ne, hβ_ne, hlogα_ne, hlogβ_ne]
  have hdiff :
      Tendsto
        (fun n ↦
          ((primesCongruentCount (β n) 1 g : ℝ) -
              (primesCongruentCount (α n) 1 g : ℝ)) /
            ((β n : ℝ) / Real.log (β n : ℝ)))
        atTop (nhds ((1 - r) / (Nat.totient g : ℝ))) := by
    have h := hpnt_β.sub hterm_α
    have hlim_eq :
        1 / (Nat.totient g : ℝ) - r / (Nat.totient g : ℝ) = (1 - r) / (Nat.totient g : ℝ) := by
      ring
    rw [hlim_eq] at h
    simpa only [Function.comp_def, sub_div] using h
  have hlim_pos : 0 < (1 - r) / (Nat.totient g : ℝ) := by
    have htot_pos : (0 : ℝ) < (Nat.totient g : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hg
    exact _root_.div_pos (sub_pos.mpr hr_lt_one) htot_pos
  filter_upwards [(tendsto_order.mp hdiff).1 0 hlim_pos,
    hβ_atTop.eventually_ge_atTop 2] with n hpos hβ2
  have hscale_pos : 0 < (β n : ℝ) / Real.log (β n : ℝ) := by
    have hβ_pos : (0 : ℝ) < (β n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogβ_pos : 0 < Real.log (β n : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < β n by omega))
    exact _root_.div_pos hβ_pos hlogβ_pos
  have hsub_pos :
      0 < (primesCongruentCount (β n) 1 g : ℝ) - (primesCongruentCount (α n) 1 g : ℝ) :=
    (div_pos_iff_of_pos_right hscale_pos).mp hpos
  have hcount : primesCongruentCount (α n) 1 g < primesCongruentCount (β n) 1 g := by
    exact_mod_cast sub_pos.mp hsub_pos
  exact ⟨hcount, exists_prime_of_primesCongruentCount_lt hk hcount⟩

end Papers.arxiv_2105_03706
