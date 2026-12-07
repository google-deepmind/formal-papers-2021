module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph W. Iverson, Emily J. King, Dustin G.
   Mixon, "A note on tight projective 2-designs", arXiv:2101.11756 (v2),
   https://arxiv.org/abs/2101.11756. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_11756.FiniteFieldDesigns
public import PaperLib.Combinatorics.DifferenceSet.Singer
public import PaperLib.NumberTheory.Prime.Mersenne.Wagstaff
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Tactic

/-!
# Singer Gabor Equiangular Tight Frames and Gerzon Equality over Finite Fields

Formalization of Section 3.2 (*A construction for Gerzon equality*) of Iverson–King–Mixon,
*A note on tight projective $2$-designs* (`arXiv:2101.11756v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2101_11756.tight_design_of_ternary_zero_etf`:
  every $(0, 1, 0)$-equiangular tight frame of $d^2$ vectors in $\mathbb{F}_{q^2}^d$ over a finite
  field of characteristic $3$ with $d = 2^{2\ell + 1}$ forms a $(0, 0, 1)$-projective $2$-design.
- `Papers.arxiv_2101_11756.ffTranslate`, `Papers.arxiv_2101_11756.ffModulate`,
  `Papers.arxiv_2101_11756.singerIndicator`, `Papers.arxiv_2101_11756.singerGaborZMod`,
  `Papers.arxiv_2101_11756.ffZModPairEquiv`, `Papers.arxiv_2101_11756.singerGaborSystem`:
  cyclic translation $(Tf)(x) = f(x - 1)$, modulation $(Mf)(x) = \omega^x f(x)$, the Singer
  difference-set indicator $\mathbf{1}_D$, and the Gabor family
  $\{M^s T^t \mathbf{1}_D\}_{s, t \in \mathbb{Z}/d\mathbb{Z}}$ canonically indexed on
  `Fin (d ^ 2) → Fin d → E` for $d = r^2 + r + 1$.
- `Papers.arxiv_2101_11756.singerGaborSystem_isFFNTF`,
  `Papers.arxiv_2101_11756.singerGaborZMod_equiangular_same_translate`,
  `Papers.arxiv_2101_11756.singerGaborZMod_equiangular_ne_translate`:
  $(2, 2d)$-equal-norm tight frame property (valid in all characteristics, including $p = 2$) and
  the two equiangularity cases ($t = v$ and $t \neq v$) with angle parameter $b = 1$.
- `Papers.arxiv_2101_11756.thm_gerzon_eq_finite_field`,
  `Papers.arxiv_2101_11756.thm_gerzon_eq_galoisField`:
  the Singer Gabor construction yields a $(2, 1, 2d)$-equiangular tight frame of $d^2$ vectors in
  $\mathbb{F}_{q^2}^d$ whenever $p$ is prime, $k > 0$, $r$ is a prime power, $p \mid r - 1$, and
  $r^2 + r + 1 \mid p^k + 1$.
- `Papers.arxiv_2101_11756.cor_singer_gabor_projective_two_design_of_three_lt`,
  `Papers.arxiv_2101_11756.cor_singer_gabor_projective_two_design_galoisField`:
  when $p > 3$, the Singer Gabor $(2, 1, 2d)$-ETF forms a $(2, 2d, 6)$-projective $2$-design.
- `Papers.arxiv_2101_11756.gerzon_eq_triple_of_mersennePrimeExponent`,
  `Papers.arxiv_2101_11756.infinite_gerzon_eq_triples_of_lenstraPomeranceWagstaff`:
  Mersenne prime construction $(p, k, r) = (2, 3m, 2^m - 1)$ and conditional infinitude of
  admissible dimensions $d = r^2 + r + 1$ under `Nat.LenstraPomeranceWagstaffConjecture`.
- `Papers.arxiv_2101_11756.gerzon_eq_witness_d13`,
  `Papers.arxiv_2101_11756.gerzon_eq_witness_d57`,
  `Papers.arxiv_2101_11756.gerzon_eq_design_witness_d73`:
  concrete table witnesses for $(d, p, k, r) = (13, 2, 6, 3)$, $(57, 2, 9, 7)$, and the tight
  projective $2$-design $(73, 7, 12, 8)$.

## Source correspondence

- `main.tex` (`arXiv:2101.11756v2`, Section 3.2 `L897-L988`):
  - `L899-L901` (ternary $(0, 1, 0)$-ETF consequence of Theorem 18):
    `tight_design_of_ternary_zero_etf`.
  - `L908-L916` (translation, modulation, and Gabor family): `ffTranslate`, `ffModulate`,
    `singerIndicator`, `singerGaborZMod`, `ffZModPairEquiv`, `singerGaborSystem`.
  - Theorem 20 (`L904-L917`, proof `L938-L987`):
    `singerGaborSystem_isFFNTF`, `singerGaborZMod_equiangular_same_translate`,
    `singerGaborZMod_equiangular_ne_translate`, `thm_gerzon_eq_finite_field`,
    `isQuadraticInvolution_galoisField_frobenius`, `thm_gerzon_eq_galoisField`.
  - `L921-L922` (Mersenne prime family and Lenstra–Pomerance–Wagstaff infinitude):
    `gerzon_eq_triple_of_mersennePrimeExponent`,
    `infinite_gerzon_eq_triples_of_lenstraPomeranceWagstaff`.
  - `L923-L925` ($p > 3$ tight projective $2$-design corollary via Theorem 18):
    `cor_singer_gabor_projective_two_design_of_three_lt`,
    `cor_singer_gabor_projective_two_design_galoisField`.
  - `L928-L936` (table of smallest admissible dimensions): `gerzon_eq_witness_d13`,
    `gerzon_eq_witness_d57`, `gerzon_eq_design_witness_d73`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_11756

open scoped BigOperators

/-! ### 1. Ternary `(0, 1, 0)`-ETFs as Tight Projective `2`-Designs -/

section TernaryZeroETF

private lemma three_dvd_two_pow_odd_add_one (ℓ : ℕ) : 3 ∣ 2 ^ (2 * ℓ + 1) + 1 := by
  induction ℓ with
  | zero => decide
  | succ ℓ ih =>
    have hstep : 2 ^ (2 * (ℓ + 1) + 1) + 1 = (2 ^ (2 * ℓ + 1) + 1) + 3 * 2 ^ (2 * ℓ + 1) := by
      ring
    rw [hstep]
    exact dvd_add ih (dvd_mul_right 3 _)

/-- Over a finite field $E$ of characteristic $3$ equipped with a quadratic involution $\sigma$,
every $(0, 1, 0)$-equiangular tight frame of $d^2$ vectors in $E^d$ with $d = 2^{2\ell + 1}$ forms
a $(0, 0, 1)$-projective $2$-design. -/
theorem tight_design_of_ternary_zero_etf {E : Type*} [Field E] [Finite E] [CharP E 3]
    (σ : E →+* E) [FiniteField.IsQuadraticInvolution σ] (ℓ : ℕ) {d : ℕ}
    (hd : d = 2 ^ (2 * ℓ + 1)) {x : Fin (d ^ 2) → Fin d → E}
    (hx : IsFFETF σ (⊤ : Submodule E (Fin d → E)) 0 1 0 x) :
    IsFFProjectiveTwoDesign σ 0 0 1 x := by
  have hchar : ringChar E ≠ 2 := by rw [ringChar.eq E 3]; decide
  have hd_pos : 0 < d := by rw [hd]; positivity
  have hd_mod : (d : ZMod (ringChar E)) = -1 := by
    rw [zmod_ringChar_eq_neg_one_iff]
    have hcast : ((d + 1 : ℕ) : E) = 0 :=
      (CharP.cast_eq_zero_iff E 3 (d + 1)).mpr (hd ▸ three_dvd_two_pow_odd_add_one ℓ)
    simpa [Nat.cast_add, Nat.cast_one] using hcast
  have hc : IsFFTightDesignETF σ d 0 1 0 x := by
    rw [isFFTightDesignETF_iff]
    exact ⟨Subfield.zero_mem _, Subfield.one_mem _, Subfield.zero_mem _, by norm_num,
      fun h ↦ (h rfl).elim, fun _ ↦ hd_mod, hx⟩
  have hdes := (thm_characterization_of_tight_designs σ hchar hd_pos x).2.2.2 0 1 0 rfl hc
  have h3_zero : (3 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 3
  have hc₂ : (2 * ((0 : E) ^ 2 - 1) : E) = 1 := by linear_combination -h3_zero
  rwa [hc₂] at hdes

end TernaryZeroETF

/-! ### 2. Cyclic Translation, Modulation, and the Singer Gabor System -/

section GaborOperators

/-- Cyclic translation operator $(T f)(x) = f(x - 1)$ on functions $\mathbb{Z}/d\mathbb{Z} \to E$.
-/
def ffTranslate {E : Type*} {d : ℕ} (f : ZMod d → E) : ZMod d → E :=
  fun x ↦ f (x - 1)

theorem ffTranslate_def {E : Type*} {d : ℕ} (f : ZMod d → E) :
    ffTranslate f = fun x ↦ f (x - 1) := by rfl

@[simp, grind =]
theorem ffTranslate_apply {E : Type*} {d : ℕ} (f : ZMod d → E) (x : ZMod d) :
    ffTranslate f x = f (x - 1) := by rfl

/-- Iterating `ffTranslate` $n$ times shifts the argument by $-(n \bmod d)$. -/
@[simp, grind =]
theorem iterate_ffTranslate_apply {E : Type*} {d : ℕ} (n : ℕ) (f : ZMod d → E) (x : ZMod d) :
    (ffTranslate)^[n] f x = f (x - (n : ZMod d)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ffTranslate_apply, ih]
    congr 1; push_cast; ring

/-- For $t \in \mathbb{Z}/d\mathbb{Z}$ ($d \neq 0$), $(T^{t.\mathrm{val}} f)(x) = f(x - t)$. -/
theorem iterate_val_ffTranslate_apply {E : Type*} {d : ℕ} [NeZero d] (t : ZMod d)
    (f : ZMod d → E) (x : ZMod d) :
    (ffTranslate)^[t.val] f x = f (x - t) := by
  rw [iterate_ffTranslate_apply, ZMod.natCast_zmod_val]

/-- Modulation operator $(M_\omega f)(x) = \omega^x \cdot f(x)$ on functions
$\mathbb{Z}/d\mathbb{Z} \to E$, evaluated via the canonical representative
`x.val ∈ {0, …, d - 1}`. -/
def ffModulate {E : Type*} [Monoid E] {d : ℕ} (ω : E) (f : ZMod d → E) : ZMod d → E :=
  fun x ↦ ω ^ x.val * f x

theorem ffModulate_def {E : Type*} [Monoid E] {d : ℕ} (ω : E) (f : ZMod d → E) :
    ffModulate ω f = fun x ↦ ω ^ x.val * f x := by rfl

@[simp, grind =]
theorem ffModulate_apply {E : Type*} [Monoid E] {d : ℕ} (ω : E) (f : ZMod d → E) (x : ZMod d) :
    ffModulate ω f x = ω ^ x.val * f x := by rfl

/-- Iterating `ffModulate ω` $n$ times multiplies $f(x)$ by $\omega^{n \cdot x.\mathrm{val}}$. -/
@[simp, grind =]
theorem iterate_ffModulate_apply {E : Type*} [Monoid E] {d : ℕ} (ω : E) (n : ℕ)
    (f : ZMod d → E) (x : ZMod d) :
    (ffModulate ω)^[n] f x = ω ^ (n * x.val) * f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ffModulate_apply, ih, ← mul_assoc, ← pow_add,
      add_comm x.val (n * x.val), ← Nat.succ_mul]

/-- The $\{0, 1\}$-indicator function $\mathbf{1}_D \colon \mathbb{Z}/d\mathbb{Z} \to E$ of the
Singer difference set $D = \mathrm{singerDifferenceSet}(r) \subseteq \mathbb{Z}/d\mathbb{Z}$ for
$d = r^2 + r + 1$. -/
def singerIndicator (r : ℕ) (E : Type*) [Zero E] [One E] : ZMod (r ^ 2 + r + 1) → E :=
  fun x ↦ if x ∈ Finset.singerDifferenceSet r then 1 else 0

theorem singerIndicator_def (r : ℕ) (E : Type*) [Zero E] [One E] :
    singerIndicator r E =
      fun x ↦ if x ∈ Finset.singerDifferenceSet r then 1 else 0 := by rfl

@[simp, grind =]
theorem singerIndicator_apply (r : ℕ) (E : Type*) [Zero E] [One E]
    (x : ZMod (r ^ 2 + r + 1)) :
    singerIndicator r E x = if x ∈ Finset.singerDifferenceSet r then 1 else 0 := by rfl

/-- The $(s, t)$-th Singer Gabor vector $M_\omega^s T^t \mathbf{1}_D$ on
$\mathbb{Z}/d\mathbb{Z}$ for $d = r^2 + r + 1$ and $s, t \in \mathbb{Z}/d\mathbb{Z}$. -/
def singerGaborZMod {E : Type*} [Semiring E] (r : ℕ) (ω : E)
    (s t : ZMod (r ^ 2 + r + 1)) : ZMod (r ^ 2 + r + 1) → E :=
  (ffModulate ω)^[s.val] ((ffTranslate)^[t.val] (singerIndicator r E))

theorem singerGaborZMod_def {E : Type*} [Semiring E] (r : ℕ) (ω : E)
    (s t : ZMod (r ^ 2 + r + 1)) :
    singerGaborZMod r ω s t =
      (ffModulate ω)^[s.val] ((ffTranslate)^[t.val] (singerIndicator r E)) := by rfl

@[simp, grind =]
theorem singerGaborZMod_apply {E : Type*} [Semiring E] (r : ℕ) (ω : E)
    (s t x : ZMod (r ^ 2 + r + 1)) :
    singerGaborZMod r ω s t x =
      if x - t ∈ Finset.singerDifferenceSet r then ω ^ (s.val * x.val) else 0 := by
  rw [singerGaborZMod_def, iterate_ffModulate_apply, iterate_val_ffTranslate_apply,
    singerIndicator_apply]
  split_ifs <;> simp

/-- Canonical bijection $(\mathbb{Z}/d\mathbb{Z}) \times (\mathbb{Z}/d\mathbb{Z}) \simeq
\mathrm{Fin}(d^2)$ obtained from `ZMod.finEquiv` and `finProdFinEquiv`. -/
def ffZModPairEquiv (d : ℕ) [NeZero d] : ZMod d × ZMod d ≃ Fin (d ^ 2) :=
  ((ZMod.finEquiv d).symm.toEquiv.prodCongr (ZMod.finEquiv d).symm.toEquiv).trans
    (finProdFinEquiv.trans (finCongr (sq d).symm))

theorem ffZModPairEquiv_def (d : ℕ) [NeZero d] :
    ffZModPairEquiv d =
      ((ZMod.finEquiv d).symm.toEquiv.prodCongr (ZMod.finEquiv d).symm.toEquiv).trans
        (finProdFinEquiv.trans (finCongr (sq d).symm)) := by rfl

/-- The Singer Gabor system $\{M_\omega^s T^t \mathbf{1}_D\}_{s, t \in \mathbb{Z}/d\mathbb{Z}}$
canonically indexed as `Fin (d ^ 2) → Fin d → E` for $d = r^2 + r + 1$. -/
def singerGaborSystem {E : Type*} [Semiring E] (r : ℕ) (ω : E) :
    Fin ((r ^ 2 + r + 1) ^ 2) → Fin (r ^ 2 + r + 1) → E :=
  fun k i ↦
    let st := (ffZModPairEquiv (r ^ 2 + r + 1)).symm k
    singerGaborZMod r ω st.1 st.2 (ZMod.finEquiv (r ^ 2 + r + 1) i)

theorem singerGaborSystem_def {E : Type*} [Semiring E] (r : ℕ) (ω : E) :
    singerGaborSystem r ω =
      fun k i ↦
        let st := (ffZModPairEquiv (r ^ 2 + r + 1)).symm k
        singerGaborZMod r ω st.1 st.2 (ZMod.finEquiv (r ^ 2 + r + 1) i) := by rfl

@[simp, grind =]
theorem singerGaborSystem_apply_pair {E : Type*} [Semiring E] (r : ℕ) (ω : E)
    (s t : ZMod (r ^ 2 + r + 1)) (i : Fin (r ^ 2 + r + 1)) :
    singerGaborSystem r ω (ffZModPairEquiv (r ^ 2 + r + 1) (s, t)) i =
      singerGaborZMod r ω s t (ZMod.finEquiv (r ^ 2 + r + 1) i) := by
  simp [singerGaborSystem_def]

end GaborOperators

/-! ### 3. Singer Gabor `(2, 1, 2d)`-ETFs and Gerzon Equality -/

section SingerGaborETF

private lemma natCast_eq_one_of_dvd_sub_one {E : Type*} [Field E] {p r : ℕ} [CharP E p]
    (hr : 1 ≤ r) (hpr : p ∣ r - 1) : (r : E) = 1 := by
  have h0 : ((r - 1 : ℕ) : E) = 0 := (CharP.cast_eq_zero_iff E p (r - 1)).mpr hpr
  have hcast := congrArg (fun n : ℕ ↦ (n : E)) (Nat.sub_add_cancel hr)
  rw [Nat.cast_add, Nat.cast_one, h0, zero_add] at hcast
  exact hcast.symm

private lemma natCast_singerDim_eq_three {E : Type*} [Field E] {p r : ℕ} [CharP E p]
    (hr : 1 ≤ r) (hpr : p ∣ r - 1) : ((r ^ 2 + r + 1 : ℕ) : E) = 3 := by
  have hr1 : (r : E) = 1 := natCast_eq_one_of_dvd_sub_one hr hpr
  push_cast; rw [hr1]; norm_num

private lemma natCast_ne_zero_of_dvd_pow_add_one {E : Type*} [Field E] {p k d : ℕ}
    (hp : p.Prime) [CharP E p] (hk : 0 < k) (hdvd : d ∣ p ^ k + 1) : (d : E) ≠ 0 := by
  intro hd0
  have hp_succ : p ∣ p ^ k + 1 := dvd_trans ((CharP.cast_eq_zero_iff E p d).mp hd0) hdvd
  exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self p hk.ne')).mp hp_succ)

private lemma singer_omega_props {E : Type*} [Field E] [Finite E] {p k d : ℕ}
    (hp : p.Prime) (hk : 0 < k) (hdvd : d ∣ p ^ k + 1)
    (σ : E →+* E) [FiniteField.IsQuadraticInvolution σ]
    (hcard_base : Nat.card (FFBase σ) = p ^ k) {α : Eˣ}
    (hα : orderOf α = (p ^ k) ^ 2 - 1) :
    let ω : E := (α : E) ^ (((p ^ k) ^ 2 - 1) / d)
    ω ≠ 0 ∧ (∀ n : ℕ, ω ^ n = 1 ↔ d ∣ n) ∧ (∀ n : ℕ, σ (ω ^ n) = (ω ^ n)⁻¹) := by
  dsimp only
  have hq : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk.ne'
  let m : ℕ := ((p ^ k) ^ 2 - 1) / d
  have hfac : (p ^ k) ^ 2 - 1 = d * m := by
    have hq2 : (p ^ k) ^ 2 - 1 = (p ^ k + 1) * (p ^ k - 1) := by
      zify [hq.le, show 1 ≤ (p ^ k) ^ 2 by nlinarith]; ring
    exact (Nat.mul_div_cancel' (hq2 ▸ dvd_mul_of_dvd_left hdvd (p ^ k - 1))).symm
  have hm_ne : m ≠ 0 := by
    intro hm0; rw [hm0, mul_zero] at hfac
    have hgt : 1 < (p ^ k) ^ 2 := by nlinarith
    omega
  set ω : E := (α : E) ^ m
  have hω_ne : ω ≠ 0 := pow_ne_zero _ α.ne_zero
  have hω_ord : ∀ n : ℕ, ω ^ n = 1 ↔ d ∣ n := fun n ↦ by
    let u : Eˣ := α ^ m
    have hu_pow : ((u ^ n : Eˣ) : E) = ω ^ n := by
      simp only [u, ω, Units.val_pow_eq_pow_val]
    rw [← hu_pow, ← Units.val_one, ← Units.ext_iff]
    change (α ^ m) ^ n = 1 ↔ d ∣ n
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hα, hfac, mul_comm d m,
      Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hm_ne)]
  have hσ_inv : ∀ n : ℕ, σ (ω ^ n) = (ω ^ n)⁻¹ := fun n ↦ by
    have hσ_ω : σ ω * ω = 1 := by
      rw [FiniteField.IsQuadraticInvolution.apply_eq_pow_natCard_eqLocusField (σ := σ) ω,
        hcard_base, ← pow_succ]
      exact (hω_ord (p ^ k + 1)).mpr hdvd
    rw [map_pow, eq_inv_of_mul_eq_one_left hσ_ω, inv_pow]
  exact ⟨hω_ne, hω_ord, hσ_inv⟩

private lemma conj_omega_mul_pow {E : Type*} [Field E] (σ : E →+* E) {ω : E}
    (hσ_inv : ∀ n : ℕ, σ (ω ^ n) = (ω ^ n)⁻¹) (a b m : ℕ) :
    σ (ω ^ (a * m)) * ω ^ (b * m) = ((ω ^ a)⁻¹ * ω ^ b) ^ m := by
  rw [hσ_inv, pow_mul, pow_mul, ← inv_pow, ← mul_pow]

private lemma inv_omega_mul_pow_eq_one {E : Type*} [Field E] {d : ℕ} {ω : E}
    (hωd : ω ^ d = 1) (a b : ℕ) :
    ((ω ^ a)⁻¹ * ω ^ b) ^ d = 1 := by
  simp_rw [mul_pow, inv_pow, ← pow_mul, mul_comm _ d, pow_mul, hωd, one_pow, inv_one, mul_one]

private lemma sum_zmod_pow_eq_ite {E : Type*} [Field E] [DecidableEq E] {d : ℕ} [NeZero d]
    {ζ : E} (hζd : ζ ^ d = 1) :
    (∑ s : ZMod d, ζ ^ s.val) = if ζ = 1 then (d : E) else 0 := by
  have hbij : (∑ s : ZMod d, ζ ^ s.val) = ∑ j ∈ Finset.range d, ζ ^ j := by
    refine Finset.sum_bij (fun s _ ↦ s.val) ?_ ?_ ?_ ?_
    · intro s _; exact Finset.mem_range.mpr (ZMod.val_lt s)
    · intro s₁ _ s₂ _ h; exact ZMod.val_injective d h
    · intro j hj
      exact ⟨(j : ZMod d), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩
    · intro _ _; rfl
  rw [hbij]
  split_ifs with h1
  · subst h1; simp
  · have hmul := geom_sum_mul ζ d
    rw [hζd, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr h1)

private lemma omega_pow_val_eq_iff {E : Type*} [Field E] {d : ℕ} [NeZero d] {ω : E}
    (hω_ne : ω ≠ 0) (hω_ord : ∀ n : ℕ, ω ^ n = 1 ↔ d ∣ n) (a b : ZMod d) :
    ω ^ a.val = ω ^ b.val ↔ a = b := by
  constructor
  · intro heq
    have haux : ∀ {u v : ZMod d}, u.val ≤ v.val → ω ^ u.val = ω ^ v.val → u = v := by
      intro u v huv hp
      have hsplit : v.val = u.val + (v.val - u.val) := (Nat.add_sub_of_le huv).symm
      rw [hsplit, pow_add] at hp
      have h1 : ω ^ (v.val - u.val) = 1 :=
        mul_left_cancel₀ (pow_ne_zero u.val hω_ne) (hp.symm.trans (mul_one _).symm)
      have hdvd : d ∣ v.val - u.val := (hω_ord _).mp h1
      have hlt : v.val - u.val < d := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt v)
      by_cases hzero : v.val - u.val = 0
      · exact ZMod.val_injective d (le_antisymm huv (Nat.le_of_sub_eq_zero hzero))
      · exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hzero) hlt hdvd).elim
    rcases le_total a.val b.val with hab | hba
    · exact haux hab heq
    · exact (haux hba heq.symm).symm
  · rintro rfl; rfl

private lemma sum_zmod_conj_mul_pow_eq_ite {E : Type*} [Field E] {d : ℕ} [NeZero d]
    (σ : E →+* E) {ω : E} (hω_ne : ω ≠ 0) (hω_ord : ∀ n : ℕ, ω ^ n = 1 ↔ d ∣ n)
    (hσ_inv : ∀ n : ℕ, σ (ω ^ n) = (ω ^ n)⁻¹) (a b : ZMod d) :
    (∑ s : ZMod d, σ (ω ^ (s.val * a.val)) * ω ^ (s.val * b.val)) =
      if a = b then (d : E) else 0 := by
  classical
  have hterm : ∀ s : ZMod d, σ (ω ^ (s.val * a.val)) * ω ^ (s.val * b.val) =
      ((ω ^ a.val)⁻¹ * ω ^ b.val) ^ s.val := fun s ↦ by
    rw [mul_comm s.val a.val, mul_comm s.val b.val, conj_omega_mul_pow σ hσ_inv]
  have hζd : ((ω ^ a.val)⁻¹ * ω ^ b.val) ^ d = 1 :=
    inv_omega_mul_pow_eq_one ((hω_ord d).mpr (dvd_refl d)) a.val b.val
  have hζ1 : (ω ^ a.val)⁻¹ * ω ^ b.val = 1 ↔ a = b := by
    rw [inv_mul_eq_one₀ (pow_ne_zero a.val hω_ne)]
    exact omega_pow_val_eq_iff hω_ne hω_ord a b
  simp_rw [hterm, sum_zmod_pow_eq_ite hζd, hζ1]

private lemma card_filter_sub_mem {d : ℕ} [NeZero d] (D : Finset (ZMod d)) (t : ZMod d) :
    ((Finset.univ : Finset (ZMod d)).filter fun x ↦ x - t ∈ D).card = D.card := by
  refine Finset.card_bij (fun x _ ↦ x - t) ?_ ?_ ?_
  · intro x hx; exact (Finset.mem_filter.mp hx).2
  · intro x₁ _ x₂ _ h; exact sub_left_inj.mp h
  · intro a ha
    exact ⟨a + t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ha⟩,
      add_sub_cancel_right a t⟩

private lemma card_filter_sub_from_mem {d : ℕ} [NeZero d] (D : Finset (ZMod d)) (x₀ : ZMod d) :
    ((Finset.univ : Finset (ZMod d)).filter fun t ↦ x₀ - t ∈ D).card = D.card := by
  refine Finset.card_bij (fun t _ ↦ x₀ - t) ?_ ?_ ?_
  · intro t ht; exact (Finset.mem_filter.mp ht).2
  · intro t₁ _ t₂ _ h; linear_combination -h
  · intro a ha
    exact ⟨x₀ - a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ha⟩, by ring⟩

private lemma ffInner_singerGaborSystem_eq_zmod_sum {E : Type*} [Field E] (σ : E →+* E)
    (r : ℕ) (ω : E) (s t u v : ZMod (r ^ 2 + r + 1)) :
    ffInner σ (singerGaborSystem r ω (ffZModPairEquiv (r ^ 2 + r + 1) (s, t)))
      (singerGaborSystem r ω (ffZModPairEquiv (r ^ 2 + r + 1) (u, v))) =
    ∑ x : ZMod (r ^ 2 + r + 1), σ (singerGaborZMod r ω s t x) * singerGaborZMod r ω u v x := by
  rw [ffInner_def]
  simp only [singerGaborSystem_apply_pair]
  exact (ZMod.finEquiv (r ^ 2 + r + 1)).toEquiv.sum_comp
    (fun x ↦ σ (singerGaborZMod r ω s t x) * singerGaborZMod r ω u v x)

private lemma eval_zmod_inner_same_translate {E : Type*} [Field E] (σ : E →+* E) {r : ℕ}
    {ω : E} (hσ_inv : ∀ n : ℕ, σ (ω ^ n) = (ω ^ n)⁻¹) (a b t : ZMod (r ^ 2 + r + 1)) :
    (∑ x : ZMod (r ^ 2 + r + 1), σ (singerGaborZMod r ω a t x) * singerGaborZMod r ω b t x) =
      ∑ z ∈ Finset.singerDifferenceSet r, ((ω ^ a.val)⁻¹ * ω ^ b.val) ^ (z + t).val := by
  have h1 : (∑ x : ZMod (r ^ 2 + r + 1),
      σ (singerGaborZMod r ω a t x) * singerGaborZMod r ω b t x) =
      ∑ z : ZMod (r ^ 2 + r + 1),
        if z ∈ Finset.singerDifferenceSet r then ((ω ^ a.val)⁻¹ * ω ^ b.val) ^ (z + t).val
        else 0 := by
    refine Fintype.sum_equiv (Equiv.addRight (-t)) _ _ fun x ↦ ?_
    have hxt : Equiv.addRight (-t) x + t = x := by simp
    have hsub : x - t = Equiv.addRight (-t) x := sub_eq_add_neg x t
    rw [singerGaborZMod_apply, singerGaborZMod_apply, hsub, hxt]
    split_ifs
    · exact conj_omega_mul_pow σ hσ_inv a.val b.val x.val
    · simp
  rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma eval_zmod_inner_unique_inter {E : Type*} [Field E] (σ : E →+* E) {r : ℕ}
    {ω : E} (hσ_inv : ∀ n : ℕ, σ (ω ^ n) = (ω ^ n)⁻¹)
    (a b t₁ t₂ x₀ : ZMod (r ^ 2 + r + 1))
    (huniq : ∀ x : ZMod (r ^ 2 + r + 1),
      (x - t₁ ∈ Finset.singerDifferenceSet r ∧ x - t₂ ∈ Finset.singerDifferenceSet r) ↔ x = x₀) :
    (∑ x : ZMod (r ^ 2 + r + 1), σ (singerGaborZMod r ω a t₁ x) * singerGaborZMod r ω b t₂ x) =
      (ω ^ (a.val * x₀.val))⁻¹ * ω ^ (b.val * x₀.val) := by
  have hterm : ∀ x : ZMod (r ^ 2 + r + 1),
      σ (singerGaborZMod r ω a t₁ x) * singerGaborZMod r ω b t₂ x =
        if x = x₀ then (ω ^ (a.val * x.val))⁻¹ * ω ^ (b.val * x.val) else 0 := by
    intro x
    rw [singerGaborZMod_apply, singerGaborZMod_apply]
    by_cases hboth : x - t₁ ∈ Finset.singerDifferenceSet r ∧ x - t₂ ∈ Finset.singerDifferenceSet r
    · rw [ite_eq_left hboth.1, ite_eq_left hboth.2, ite_eq_left ((huniq x).mp hboth), hσ_inv]
    · rw [ite_eq_right (mt (huniq x).mpr hboth)]
      by_cases h1 : x - t₁ ∈ Finset.singerDifferenceSet r
      · have h2 : x - t₂ ∉ Finset.singerDifferenceSet r := fun h2 ↦ hboth ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
  simp_rw [hterm]
  simp

private lemma span_singerGaborSystem_eq_top {E : Type*} [Field E] (σ : E →+* E) {r : ℕ}
    (hr : IsPrimePow r) (hd_ne : ((r ^ 2 + r + 1 : ℕ) : E) ≠ 0) {ω : E} (hω_ne : ω ≠ 0)
    (hω_ord : ∀ n : ℕ, ω ^ n = 1 ↔ r ^ 2 + r + 1 ∣ n)
    (hσ_inv : ∀ n : ℕ, σ (ω ^ n) = (ω ^ n)⁻¹) :
    Submodule.span E (Set.range (singerGaborSystem r ω)) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy_sum : y = ∑ i₀ : Fin (r ^ 2 + r + 1), y i₀ • Pi.single i₀ (1 : E) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hy_sum]
  refine Submodule.sum_mem _ fun i₀ _ ↦ Submodule.smul_mem _ _ ?_
  have hD_pos : 0 < (Finset.singerDifferenceSet r).card := by
    rw [Finset.card_singerDifferenceSet hr]; positivity
  obtain ⟨d₀, hd₀⟩ := Finset.card_pos.mp hD_pos
  let x₀ : ZMod (r ^ 2 + r + 1) := ZMod.finEquiv (r ^ 2 + r + 1) i₀
  let t₀ : ZMod (r ^ 2 + r + 1) := x₀ - d₀
  let w : Fin (r ^ 2 + r + 1) → E :=
    ∑ s : ZMod (r ^ 2 + r + 1), σ (ω ^ (s.val * x₀.val)) •
      singerGaborSystem r ω (ffZModPairEquiv (r ^ 2 + r + 1) (s, t₀))
  have hw_mem : w ∈ Submodule.span E (Set.range (singerGaborSystem r ω)) :=
    Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hw_eq : w = ((r ^ 2 + r + 1 : ℕ) : E) • Pi.single i₀ (1 : E) := by
    ext i
    have h_lhs : w i = ∑ s : ZMod (r ^ 2 + r + 1), σ (ω ^ (s.val * x₀.val)) *
        singerGaborZMod r ω s t₀ (ZMod.finEquiv (r ^ 2 + r + 1) i) := by
      dsimp only [w]
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [Pi.smul_apply, smul_eq_mul, singerGaborSystem_apply_pair]
    rw [h_lhs]
    by_cases hi : i = i₀
    · subst hi
      have ht₀_mem : x₀ - t₀ ∈ Finset.singerDifferenceSet r := by
        have hsub : x₀ - t₀ = d₀ := by simp [t₀]
        rwa [hsub]
      have hcongr : (∑ s : ZMod (r ^ 2 + r + 1),
          σ (ω ^ (s.val * x₀.val)) * singerGaborZMod r ω s t₀ x₀) =
          ∑ s : ZMod (r ^ 2 + r + 1), σ (ω ^ (s.val * x₀.val)) * ω ^ (s.val * x₀.val) :=
        Finset.sum_congr rfl fun s _ ↦ by rw [singerGaborZMod_apply, ite_eq_left ht₀_mem]
      change (∑ s : ZMod (r ^ 2 + r + 1),
        σ (ω ^ (s.val * x₀.val)) * singerGaborZMod r ω s t₀ x₀) = _
      rw [hcongr, sum_zmod_conj_mul_pow_eq_ite σ hω_ne hω_ord hσ_inv x₀ x₀, ite_eq_left rfl]
      simp
    · have hzx : ZMod.finEquiv (r ^ 2 + r + 1) i ≠ x₀ :=
        fun h ↦ hi ((ZMod.finEquiv (r ^ 2 + r + 1)).injective h)
      by_cases hxt : ZMod.finEquiv (r ^ 2 + r + 1) i - t₀ ∈ Finset.singerDifferenceSet r
      · simp_rw [singerGaborZMod_apply, ite_eq_left hxt]
        rw [sum_zmod_conj_mul_pow_eq_ite σ hω_ne hω_ord hσ_inv x₀
          (ZMod.finEquiv (r ^ 2 + r + 1) i), ite_eq_right hzx.symm]
        simp [hi]
      · simp_rw [singerGaborZMod_apply, ite_eq_right hxt, mul_zero, Finset.sum_const_zero]
        simp [hi]
  rw [hw_eq] at hw_mem
  have hsingle : Pi.single i₀ (1 : E) =
      ((r ^ 2 + r + 1 : ℕ) : E)⁻¹ • (((r ^ 2 + r + 1 : ℕ) : E) • Pi.single i₀ (1 : E)) := by
    rw [smul_smul, inv_mul_cancel₀ hd_ne, one_smul]
  rw [hsingle]
  exact Submodule.smul_mem _ _ hw_mem

/-- Under the Singer Gabor parameter hypotheses, $\{M_\omega^s T^t \mathbf{1}_D\}$ is a
$(2, 2d)$-equal-norm tight frame for $\mathbb{F}_{q^2}^d$ (valid in every prime characteristic,
including $p = 2$ where $2d = 0$). -/
theorem singerGaborSystem_isFFNTF {E : Type*} [Field E] [Finite E] {p k r : ℕ}
    (hp : p.Prime) [CharP E p] (hk : 0 < k) (hr : IsPrimePow r) (hpr : p ∣ r - 1)
    (hdvd : r ^ 2 + r + 1 ∣ p ^ k + 1)
    (σ : E →+* E) [FiniteField.IsQuadraticInvolution σ]
    (hcard_base : Nat.card (FFBase σ) = p ^ k) {α : Eˣ}
    (hα : orderOf α = (p ^ k) ^ 2 - 1) :
    let d : ℕ := r ^ 2 + r + 1
    let ω : E := (α : E) ^ (((p ^ k) ^ 2 - 1) / d)
    IsFFNTF σ (⊤ : Submodule E (Fin d → E)) 2 (2 * (d : E)) (singerGaborSystem r ω) := by
  dsimp only
  set ω : E := (α : E) ^ (((p ^ k) ^ 2 - 1) / (r ^ 2 + r + 1))
  have hr1 : (r : E) = 1 := natCast_eq_one_of_dvd_sub_one hr.one_lt.le hpr
  have hd_ne : ((r ^ 2 + r + 1 : ℕ) : E) ≠ 0 := natCast_ne_zero_of_dvd_pow_add_one hp hk hdvd
  rcases singer_omega_props hp hk hdvd σ hcard_base hα with ⟨hω_ne, hω_ord, hσ_inv⟩
  have ha_base : (2 : E) ∈ FFBase σ := RingHom.mem_eqLocusField.mpr (by simp [map_ofNat])
  have hc_base : 2 * ((r ^ 2 + r + 1 : ℕ) : E) ∈ FFBase σ :=
    RingHom.mem_eqLocusField.mpr (by simp [map_ofNat])
  have hnorm : ∀ k_idx : Fin ((r ^ 2 + r + 1) ^ 2),
      ffInner σ (singerGaborSystem r ω k_idx) (singerGaborSystem r ω k_idx) = 2 := by
    intro k_idx
    rcases (ffZModPairEquiv (r ^ 2 + r + 1)).surjective k_idx with ⟨⟨s, t⟩, rfl⟩
    rw [ffInner_singerGaborSystem_eq_zmod_sum]
    have hterm : ∀ x : ZMod (r ^ 2 + r + 1),
        σ (singerGaborZMod r ω s t x) * singerGaborZMod r ω s t x =
          if x - t ∈ Finset.singerDifferenceSet r then 1 else 0 := by
      intro x
      rw [singerGaborZMod_apply]
      split_ifs
      · rw [hσ_inv, inv_mul_cancel₀ (pow_ne_zero _ hω_ne)]
      · simp
    simp_rw [hterm]
    rw [Finset.sum_boole, card_filter_sub_mem, Finset.card_singerDifferenceSet hr,
      Nat.cast_add, Nat.cast_one, hr1]
    norm_num
  have htight_sum : ∀ y ∈ (⊤ : Submodule E (Fin (r ^ 2 + r + 1) → E)),
      ∑ k_idx : Fin ((r ^ 2 + r + 1) ^ 2),
        ffInner σ (singerGaborSystem r ω k_idx) y • singerGaborSystem r ω k_idx =
        (2 * ((r ^ 2 + r + 1 : ℕ) : E)) • y := by
    intro y _
    ext i₀
    let x₀ : ZMod (r ^ 2 + r + 1) := ZMod.finEquiv (r ^ 2 + r + 1) i₀
    let yZ : ZMod (r ^ 2 + r + 1) → E := fun x ↦ y ((ZMod.finEquiv (r ^ 2 + r + 1)).symm x)
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ← (ffZModPairEquiv (r ^ 2 + r + 1)).sum_comp, Fintype.sum_prod_type]
    have dinner : ∀ s t : ZMod (r ^ 2 + r + 1),
        ffInner σ (singerGaborSystem r ω (ffZModPairEquiv (r ^ 2 + r + 1) (s, t))) y =
          ∑ x : ZMod (r ^ 2 + r + 1), σ (singerGaborZMod r ω s t x) * yZ x := by
      intro s t
      rw [ffInner_def]
      have hcongr : (∑ i : Fin (r ^ 2 + r + 1),
          σ (singerGaborSystem r ω (ffZModPairEquiv (r ^ 2 + r + 1) (s, t)) i) * y i) =
          ∑ i : Fin (r ^ 2 + r + 1),
            σ (singerGaborZMod r ω s t (ZMod.finEquiv (r ^ 2 + r + 1) i)) *
              yZ (ZMod.finEquiv (r ^ 2 + r + 1) i) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [singerGaborSystem_apply_pair]
          simp [yZ]
      rw [hcongr]
      exact (ZMod.finEquiv (r ^ 2 + r + 1)).toEquiv.sum_comp
        (fun x ↦ σ (singerGaborZMod r ω s t x) * yZ x)
    have hsum_st : (∑ s : ZMod (r ^ 2 + r + 1), ∑ t : ZMod (r ^ 2 + r + 1),
        (ffInner σ (singerGaborSystem r ω (ffZModPairEquiv (r ^ 2 + r + 1) (s, t))) y •
          singerGaborSystem r ω (ffZModPairEquiv (r ^ 2 + r + 1) (s, t))) i₀) =
        ∑ s : ZMod (r ^ 2 + r + 1), ∑ t : ZMod (r ^ 2 + r + 1),
          (∑ x : ZMod (r ^ 2 + r + 1), σ (singerGaborZMod r ω s t x) * yZ x) *
            singerGaborZMod r ω s t x₀ :=
      Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by
        rw [Pi.smul_apply, smul_eq_mul, dinner s t, singerGaborSystem_apply_pair]
    rw [hsum_st, Finset.sum_comm]
    have ht_eval : ∀ t : ZMod (r ^ 2 + r + 1),
        (∑ s : ZMod (r ^ 2 + r + 1),
          (∑ x : ZMod (r ^ 2 + r + 1), σ (singerGaborZMod r ω s t x) * yZ x) *
            singerGaborZMod r ω s t x₀) =
        if x₀ - t ∈ Finset.singerDifferenceSet r then ((r ^ 2 + r + 1 : ℕ) : E) * y i₀ else 0 := by
      intro t
      by_cases hx₀ : x₀ - t ∈ Finset.singerDifferenceSet r
      · simp_rw [singerGaborZMod_apply, ite_eq_left hx₀, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hx_eval : ∀ x : ZMod (r ^ 2 + r + 1),
            (∑ s : ZMod (r ^ 2 + r + 1),
              σ (if x - t ∈ Finset.singerDifferenceSet r then ω ^ (s.val * x.val) else 0) * yZ x *
                ω ^ (s.val * x₀.val)) =
            if x = x₀ then ((r ^ 2 + r + 1 : ℕ) : E) * yZ x₀ else 0 := by
          intro x
          by_cases hxt : x - t ∈ Finset.singerDifferenceSet r
          · simp_rw [ite_eq_left hxt]
            have hpull : (∑ s : ZMod (r ^ 2 + r + 1),
                σ (ω ^ (s.val * x.val)) * yZ x * ω ^ (s.val * x₀.val)) =
                yZ x * ∑ s : ZMod (r ^ 2 + r + 1),
                  σ (ω ^ (s.val * x.val)) * ω ^ (s.val * x₀.val) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun s _ ↦ by ring
            rw [hpull, sum_zmod_conj_mul_pow_eq_ite σ hω_ne hω_ord hσ_inv x x₀]
            split_ifs with hxx₀
            · subst hxx₀; exact mul_comm _ _
            · simp
          · simp_rw [ite_eq_right hxt, map_zero, zero_mul, Finset.sum_const_zero]
            have hne : x ≠ x₀ := fun heq ↦ hxt (heq ▸ hx₀)
            simp [hne]
        simp_rw [hx_eval]
        simp [yZ, x₀]
      · simp_rw [singerGaborZMod_apply, ite_eq_right hx₀, mul_zero, Finset.sum_const_zero]
    simp_rw [ht_eval, ← Finset.sum_filter, Finset.sum_const, card_filter_sub_from_mem,
      Finset.card_singerDifferenceSet hr, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, hr1]
    ring
  rw [isFFNTF_iff, isFFTightFrame_iff]
  exact ⟨ha_base, ⟨hc_base, fun _ ↦ trivial,
    span_singerGaborSystem_eq_top σ hr hd_ne hω_ne hω_ord hσ_inv, htight_sum⟩, hnorm⟩

/-- Equiangularity Case I ($t = v$, $s \neq u$): distinct modulations of a common translate of the
Singer indicator satisfy $\langle M_\omega^s T^t \mathbf{1}_D, M_\omega^u T^t \mathbf{1}_D \rangle
\langle M_\omega^u T^t \mathbf{1}_D, M_\omega^s T^t \mathbf{1}_D \rangle = 1$. -/
theorem singerGaborZMod_equiangular_same_translate {E : Type*} [Field E] [Finite E] {p k r : ℕ}
    (hp : p.Prime) [CharP E p] (hk : 0 < k) (hr : IsPrimePow r) (hpr : p ∣ r - 1)
    (hdvd : r ^ 2 + r + 1 ∣ p ^ k + 1)
    (σ : E →+* E) [FiniteField.IsQuadraticInvolution σ]
    (hcard_base : Nat.card (FFBase σ) = p ^ k) {α : Eˣ}
    (hα : orderOf α = (p ^ k) ^ 2 - 1)
    {s u : ZMod (r ^ 2 + r + 1)} (hsu : s ≠ u) (t : ZMod (r ^ 2 + r + 1)) :
    let d : ℕ := r ^ 2 + r + 1
    let ω : E := (α : E) ^ (((p ^ k) ^ 2 - 1) / d)
    (∑ x : ZMod d, σ (singerGaborZMod r ω s t x) * singerGaborZMod r ω u t x) *
      (∑ y : ZMod d, σ (singerGaborZMod r ω u t y) * singerGaborZMod r ω s t y) = 1 := by
  classical
  dsimp only
  set ω : E := (α : E) ^ (((p ^ k) ^ 2 - 1) / (r ^ 2 + r + 1))
  have hr1 : (r : E) = 1 := natCast_eq_one_of_dvd_sub_one hr.one_lt.le hpr
  rcases singer_omega_props hp hk hdvd σ hcard_base hα with ⟨hω_ne, hω_ord, hσ_inv⟩
  set ζ : E := (ω ^ s.val)⁻¹ * ω ^ u.val with hζ_def
  have hζ_ne0 : ζ ≠ 0 := mul_ne_zero (inv_ne_zero (pow_ne_zero _ hω_ne)) (pow_ne_zero _ hω_ne)
  have hζd : ζ ^ (r ^ 2 + r + 1) = 1 :=
    inv_omega_mul_pow_eq_one ((hω_ord _).mpr (dvd_refl _)) s.val u.val
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    rw [hζ_def, inv_mul_eq_one₀ (pow_ne_zero s.val hω_ne)] at h1
    exact hsu ((omega_pow_val_eq_iff hω_ne hω_ord s u).mp h1)
  have h_sub_pow : ∀ a b : ZMod (r ^ 2 + r + 1), ζ ^ a.val * (ζ⁻¹) ^ b.val = ζ ^ (a - b).val := by
    intro a b
    let δ : ZMod (r ^ 2 + r + 1) := a - b
    have hdiv : δ.val + b.val =
        (r ^ 2 + r + 1) * ((δ.val + b.val) / (r ^ 2 + r + 1)) + a.val := by
      have hab : δ + b = a := sub_add_cancel a b
      rw [← hab, ZMod.val_add]
      exact (Nat.div_add_mod (δ.val + b.val) (r ^ 2 + r + 1)).symm
    have hpow_add : ζ ^ (δ.val + b.val) = ζ ^ a.val := by
      rw [hdiv, pow_add, pow_mul, hζd, one_pow, one_mul]
    calc
      ζ ^ a.val * (ζ⁻¹) ^ b.val = (ζ ^ δ.val * ζ ^ b.val) * (ζ ^ b.val)⁻¹ := by
        rw [← pow_add, hpow_add, inv_pow]
      _ = ζ ^ δ.val := mul_inv_cancel_right₀ (pow_ne_zero _ hζ_ne0) _
  set D := Finset.singerDifferenceSet r
  have hζ_inv : (ω ^ u.val)⁻¹ * ω ^ s.val = ζ⁻¹ := by
    rw [hζ_def, mul_inv_rev, inv_inv, mul_comm]
  rw [eval_zmod_inner_same_translate σ hσ_inv s u t,
    eval_zmod_inner_same_translate σ hσ_inv u s t, ← hζ_def, hζ_inv,
    Finset.sum_mul_sum, ← Finset.sum_product']
  have hprod : (∑ p_ab ∈ D ×ˢ D, ζ ^ (p_ab.1 + t).val * (ζ⁻¹) ^ (p_ab.2 + t).val) =
      ∑ p_ab ∈ D ×ˢ D, ζ ^ (p_ab.1 - p_ab.2).val :=
    Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ by rw [h_sub_pow (a + t) (b + t), add_sub_add_right_eq_sub]
  rw [hprod]
  have hfib := (Finset.sum_fiberwise_of_maps_to (s := D ×ˢ D) (t := Finset.univ)
    (g := fun p_ab : ZMod (r ^ 2 + r + 1) × ZMod (r ^ 2 + r + 1) ↦ p_ab.1 - p_ab.2)
    (f := fun p_ab ↦ ζ ^ (p_ab.1 - p_ab.2).val) (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [hfib]
  have hD_ds := Finset.isDifferenceSet_singerDifferenceSet hr
  have hfib_eval : ∀ δ : ZMod (r ^ 2 + r + 1),
      (∑ p_ab ∈ (D ×ˢ D).filter (fun p_ab ↦ p_ab.1 - p_ab.2 = δ),
        ζ ^ (p_ab.1 - p_ab.2).val) =
      if δ = 0 then ((r + 1 : ℕ) : E) else ζ ^ δ.val := by
    intro δ
    have hconst : (∑ p_ab ∈ (D ×ˢ D).filter (fun p_ab ↦ p_ab.1 - p_ab.2 = δ),
        ζ ^ (p_ab.1 - p_ab.2).val) =
        (((D ×ˢ D).filter (fun p_ab ↦ p_ab.1 - p_ab.2 = δ)).card : E) * ζ ^ δ.val := by
      rw [Finset.sum_congr rfl fun p_ab hp_ab ↦ by rw [(Finset.mem_filter.mp hp_ab).2]]
      simp [nsmul_eq_mul]
    rw [hconst]
    by_cases hδ : δ = 0
    · subst hδ
      have hcard0 : ((D ×ˢ D).filter (fun p_ab ↦ p_ab.1 - p_ab.2 = 0)).card = D.card := by
        simpa [Finset.addDiffCount_def, sub_eq_add_neg] using Finset.addDiffCount_self_zero D
      rw [ite_eq_left rfl, hcard0, Finset.card_singerDifferenceSet hr, ZMod.val_zero, pow_zero,
        mul_one]
    · rw [ite_eq_right hδ, hD_ds.card_filter_sub_eq hδ, Nat.cast_one, one_mul]
  simp_rw [hfib_eval]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod (r ^ 2 + r + 1))), ite_eq_left rfl]
  have herase : (∑ δ ∈ (Finset.univ : Finset (ZMod (r ^ 2 + r + 1))).erase 0,
      if δ = 0 then ((r + 1 : ℕ) : E) else ζ ^ δ.val) = -1 := by
    have hcongr : (∑ δ ∈ (Finset.univ : Finset (ZMod (r ^ 2 + r + 1))).erase 0,
        if δ = 0 then ((r + 1 : ℕ) : E) else ζ ^ δ.val) =
        ∑ δ ∈ (Finset.univ : Finset (ZMod (r ^ 2 + r + 1))).erase 0, ζ ^ δ.val :=
      Finset.sum_congr rfl fun δ hδ ↦ ite_eq_right (Finset.ne_of_mem_erase hδ)
    rw [hcongr]
    have hfull := sum_zmod_pow_eq_ite hζd
    rw [ite_eq_right hζ_ne1,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod (r ^ 2 + r + 1))),
      ZMod.val_zero, pow_zero] at hfull
    exact eq_neg_of_add_eq_zero_right hfull
  rw [herase, Nat.cast_add, Nat.cast_one, hr1]
  ring

/-- Equiangularity Case II ($t \neq v$): distinct translates of the Singer difference set intersect
in a unique element of $\mathbb{Z}/d\mathbb{Z}$, yielding
$\langle M_\omega^s T^t \mathbf{1}_D, M_\omega^u T^v \mathbf{1}_D \rangle
\langle M_\omega^u T^v \mathbf{1}_D, M_\omega^s T^t \mathbf{1}_D \rangle = 1$. -/
theorem singerGaborZMod_equiangular_ne_translate {E : Type*} [Field E] [Finite E] {p k r : ℕ}
    (hp : p.Prime) (hk : 0 < k) (hr : IsPrimePow r)
    (hdvd : r ^ 2 + r + 1 ∣ p ^ k + 1)
    (σ : E →+* E) [FiniteField.IsQuadraticInvolution σ]
    (hcard_base : Nat.card (FFBase σ) = p ^ k) {α : Eˣ}
    (hα : orderOf α = (p ^ k) ^ 2 - 1)
    (s u : ZMod (r ^ 2 + r + 1)) {t v : ZMod (r ^ 2 + r + 1)} (htv : t ≠ v) :
    let d : ℕ := r ^ 2 + r + 1
    let ω : E := (α : E) ^ (((p ^ k) ^ 2 - 1) / d)
    (∑ x : ZMod d, σ (singerGaborZMod r ω s t x) * singerGaborZMod r ω u v x) *
      (∑ y : ZMod d, σ (singerGaborZMod r ω u v y) * singerGaborZMod r ω s t y) = 1 := by
  dsimp only
  set ω : E := (α : E) ^ (((p ^ k) ^ 2 - 1) / (r ^ 2 + r + 1))
  rcases singer_omega_props hp hk hdvd σ hcard_base hα with ⟨hω_ne, _, hσ_inv⟩
  set D := Finset.singerDifferenceSet r
  let S : Finset (ZMod (r ^ 2 + r + 1)) := Finset.univ.filter fun x ↦ x - t ∈ D ∧ x - v ∈ D
  have hS_card : S.card = 1 := by
    have hD_ds := Finset.isDifferenceSet_singerDifferenceSet hr
    have hvt_ne : v - t ≠ 0 := sub_ne_zero.mpr htv.symm
    have hbij : S.card = ((D ×ˢ D).filter fun p_ab ↦ p_ab.1 - p_ab.2 = v - t).card := by
      refine Finset.card_bij (fun x _ ↦ (x - t, x - v)) ?_ ?_ ?_
      · intro x hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨hxt, hxv⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxt, hxv⟩, by ring⟩
      · intro x₁ _ x₂ _ h
        exact sub_left_inj.mp (Prod.mk.inj h).1
      · rintro ⟨a, b⟩ hab
        rcases Finset.mem_filter.mp hab with ⟨habD, hsub⟩
        rcases Finset.mem_product.mp habD with ⟨ha, hb⟩
        dsimp only at hsub ha hb
        have hxv : (a + t) - v = b := by linear_combination hsub
        refine ⟨a + t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hxv ▸ hb⟩, ?_⟩
        · simpa using ha
        · exact Prod.ext (add_sub_cancel_right a t) hxv
    exact hbij.trans (hD_ds.card_filter_sub_eq hvt_ne)
  obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hS_card
  have hmem_tv : ∀ x : ZMod (r ^ 2 + r + 1), (x - t ∈ D ∧ x - v ∈ D) ↔ x = x₀ := fun x ↦ by
    have hS : x ∈ S ↔ x = x₀ := by rw [hx₀, Finset.mem_singleton]
    simpa [S] using hS
  have hmem_vt : ∀ y : ZMod (r ^ 2 + r + 1), (y - v ∈ D ∧ y - t ∈ D) ↔ y = x₀ := fun y ↦
    and_comm.trans (hmem_tv y)
  rw [eval_zmod_inner_unique_inter σ hσ_inv s u t v x₀ hmem_tv,
    eval_zmod_inner_unique_inter σ hσ_inv u s v t x₀ hmem_vt]
  have hs_ne : ω ^ (s.val * x₀.val) ≠ 0 := pow_ne_zero _ hω_ne
  have hu_ne : ω ^ (u.val * x₀.val) ≠ 0 := pow_ne_zero _ hω_ne
  field_simp [hs_ne, hu_ne]

/-- **Singer Gabor construction for Gerzon equality** (general finite-field form): if $p$ is prime,
$k > 0$, $r$ is a prime power, $p \mid r - 1$, and $d := r^2 + r + 1$ divides $q + 1$ where
$q := p^k$, then for any finite field $E$ of characteristic $p$ with quadratic involution $\sigma$
having fixed subfield of size $q$ and any primitive root $\alpha \in E^\times$ of order $q^2 - 1$,
setting $\omega := \alpha^{(q^2 - 1)/d}$ makes $\{M_\omega^s T^t \mathbf{1}_D\}$ a
$(2, 1, 2d)$-equiangular tight frame of $d^2$ vectors in $E^d$. -/
theorem thm_gerzon_eq_finite_field {E : Type*} [Field E] [Finite E] {p k r : ℕ}
    (hp : p.Prime) [CharP E p] (hk : 0 < k) (hr : IsPrimePow r) (hpr : p ∣ r - 1)
    (hdvd : r ^ 2 + r + 1 ∣ p ^ k + 1)
    (σ : E →+* E) [FiniteField.IsQuadraticInvolution σ]
    (hcard_base : Nat.card (FFBase σ) = p ^ k) {α : Eˣ}
    (hα : orderOf α = (p ^ k) ^ 2 - 1) :
    let d : ℕ := r ^ 2 + r + 1
    let ω : E := (α : E) ^ (((p ^ k) ^ 2 - 1) / d)
    IsFFETF σ (⊤ : Submodule E (Fin d → E)) 2 1 (2 * (d : E)) (singerGaborSystem r ω) := by
  dsimp only
  have hntf := singerGaborSystem_isFFNTF hp hk hr hpr hdvd σ hcard_base hα
  rw [isFFETF_iff]
  refine ⟨Subfield.one_mem _, hntf, fun k₁ k₂ hk₁₂ ↦ ?_⟩
  rcases (ffZModPairEquiv (r ^ 2 + r + 1)).surjective k₁ with ⟨⟨s, t⟩, rfl⟩
  rcases (ffZModPairEquiv (r ^ 2 + r + 1)).surjective k₂ with ⟨⟨u, v⟩, rfl⟩
  have hne : (s, t) ≠ (u, v) := fun heq ↦ hk₁₂ (congrArg (ffZModPairEquiv (r ^ 2 + r + 1)) heq)
  rw [ffInner_singerGaborSystem_eq_zmod_sum, ffInner_singerGaborSystem_eq_zmod_sum]
  by_cases htv : t = v
  · subst htv
    exact singerGaborZMod_equiangular_same_translate hp hk hr hpr hdvd σ hcard_base hα
      (fun hsu ↦ hne (Prod.ext hsu rfl)) t
  · exact singerGaborZMod_equiangular_ne_translate hp hk hr hdvd σ hcard_base hα s u htv

/-- On `GaloisField p (2 * k)` with $k > 0$, the $k$-th iterated Frobenius map $x \mapsto x^{p^k}$
is a quadratic involution whose fixed subfield has cardinality $p^k$. -/
theorem isQuadraticInvolution_galoisField_frobenius (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 0 < k) :
    FiniteField.IsQuadraticInvolution (iterateFrobenius (GaloisField p (2 * k)) p k) ∧
      Nat.card (FFBase (iterateFrobenius (GaloisField p (2 * k)) p k)) = p ^ k := by
  have hcard : Nat.card (GaloisField p (2 * k)) = p ^ (k * 2) := by
    rw [GaloisField.card p (2 * k) (by omega), mul_comm 2 k]
  have hσ : FiniteField.IsQuadraticInvolution (iterateFrobenius (GaloisField p (2 * k)) p k) :=
    FiniteField.isQuadraticInvolution_iterateFrobenius hcard
  refine ⟨hσ, ?_⟩
  have hsq : Nat.card (GaloisField p (2 * k)) =
      Nat.card (FFBase (iterateFrobenius (GaloisField p (2 * k)) p k)) ^ 2 :=
    @FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq
      (GaloisField p (2 * k)) _ _ _ hσ
  rw [hcard, pow_mul] at hsq
  exact (Nat.pow_left_injective (by decide : 2 ≠ 0)) hsq.symm

private lemma exists_primitive_unit_galoisField (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 0 < k) :
    ∃ α : (GaloisField p (2 * k))ˣ, orderOf α = (p ^ k) ^ 2 - 1 := by
  classical
  let F := GaloisField p (2 * k)
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := Fˣ)
  refine ⟨α, ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hα_gen, ← Fintype.card_eq_nat_card,
    Fintype.card_units, Fintype.card_eq_nat_card, GaloisField.card p (2 * k) (by omega),
    mul_comm 2 k, pow_mul]

/-- **Singer Gabor construction for Gerzon equality** (concrete `GaloisField p (2 * k)` form):
whenever $p$ is prime, $k > 0$, $r$ is a prime power, $p \mid r - 1$, and
$d := r^2 + r + 1 \mid p^k + 1$, there exists a primitive element
$\alpha \in (\mathrm{GF}(p^{2k}))^\times$ such that for $\omega = \alpha^{(p^{2k} - 1)/d}$, the
Singer Gabor system $\{M_\omega^s T^t \mathbf{1}_D\}$ is a $(2, 1, 2d)$-equiangular tight frame of
$d^2$ vectors in $(\mathrm{GF}(p^{2k}))^d$. -/
theorem thm_gerzon_eq_galoisField {p k r : ℕ} [Fact p.Prime] (hk : 0 < k) (hr : IsPrimePow r)
    (hpr : p ∣ r - 1) (hdvd : r ^ 2 + r + 1 ∣ p ^ k + 1) :
    let d : ℕ := r ^ 2 + r + 1
    let F := GaloisField p (2 * k)
    let σ := iterateFrobenius F p k
    ∃ α : Fˣ, orderOf α = (p ^ k) ^ 2 - 1 ∧
      IsFFETF σ (⊤ : Submodule F (Fin d → F)) 2 1 (2 * (d : F))
        (singerGaborSystem r ((α : F) ^ (((p ^ k) ^ 2 - 1) / d))) := by
  dsimp only
  rcases isQuadraticInvolution_galoisField_frobenius p hk with ⟨hσ, hcard_base⟩
  let _ : FiniteField.IsQuadraticInvolution (iterateFrobenius (GaloisField p (2 * k)) p k) := hσ
  obtain ⟨α, hord⟩ := exists_primitive_unit_galoisField p hk
  exact ⟨α, hord, thm_gerzon_eq_finite_field (Fact.out : p.Prime) hk hr hpr hdvd
    (iterateFrobenius (GaloisField p (2 * k)) p k) hcard_base hord⟩

end SingerGaborETF

/-! ### 4. Tight Projective `2`-Designs from Singer Gabor ETFs for `p > 3` -/

section ProjectiveTwoDesignCorollary

/-- When $p > 3$, the Singer Gabor $(2, 1, 2d)$-ETF over $(E, \sigma)$ satisfies the tight-design
parameter condition $a^2 - b = 3 = d = b c_1 / a$ in $E$ and therefore forms a
$(2, 2d, 6)$-projective $2$-design of $d^2$ vectors in $E^d$. -/
theorem cor_singer_gabor_projective_two_design_of_three_lt {E : Type*} [Field E] [Finite E]
    {p k r : ℕ} (hp : p.Prime) (h3 : 3 < p) [CharP E p] (hk : 0 < k) (hr : IsPrimePow r)
    (hpr : p ∣ r - 1) (hdvd : r ^ 2 + r + 1 ∣ p ^ k + 1)
    (σ : E →+* E) [FiniteField.IsQuadraticInvolution σ]
    (hcard_base : Nat.card (FFBase σ) = p ^ k) {α : Eˣ}
    (hα : orderOf α = (p ^ k) ^ 2 - 1) :
    let d : ℕ := r ^ 2 + r + 1
    let ω : E := (α : E) ^ (((p ^ k) ^ 2 - 1) / d)
    IsFFProjectiveTwoDesign σ 2 (2 * (d : E)) 6 (singerGaborSystem r ω) := by
  dsimp only
  have hetf := thm_gerzon_eq_finite_field hp hk hr hpr hdvd σ hcard_base hα
  have hchar_eq : ringChar E = p := ringChar.eq E p
  have hchar : ringChar E ≠ 2 := by omega
  have hd_pos : 0 < r ^ 2 + r + 1 := by positivity
  have h2_ne : (2 : E) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  have h3_ne : (3 : E) ≠ 0 := by
    intro h30
    have h3_nat : ((3 : ℕ) : E) = 0 := by exact_mod_cast h30
    have hle3 : p ≤ 3 := Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff E p 3).mp h3_nat)
    omega
  have hab : (2 : E) ^ 2 ≠ 1 := fun heq ↦ h3_ne (by linear_combination heq)
  have hd_eq3 : ((r ^ 2 + r + 1 : ℕ) : E) = 3 := natCast_singerDim_eq_three hr.one_lt.le hpr
  have hrel : (2 : E) ^ 2 - 1 = 1 * (2 * ((r ^ 2 + r + 1 : ℕ) : E)) / 2 := by
    rw [hd_eq3]; field_simp [h2_ne]; ring
  have hc : IsFFTightDesignETF σ (r ^ 2 + r + 1) 2 1 (2 * ((r ^ 2 + r + 1 : ℕ) : E))
      (singerGaborSystem r ((α : E) ^ (((p ^ k) ^ 2 - 1) / (r ^ 2 + r + 1)))) := by
    rw [isFFTightDesignETF_iff]
    refine ⟨RingHom.mem_eqLocusField.mpr (by simp [map_ofNat]), Subfield.one_mem _,
      RingHom.mem_eqLocusField.mpr (by simp [map_ofNat]), hab, fun _ ↦ hrel,
      fun h20 ↦ absurd h20 h2_ne, hetf⟩
  have hdes := (thm_characterization_of_tight_designs σ hchar hd_pos
    (singerGaborSystem r ((α : E) ^ (((p ^ k) ^ 2 - 1) / (r ^ 2 + r + 1))))).2.2.2
    2 1 (2 * ((r ^ 2 + r + 1 : ℕ) : E)) rfl hc
  have hc₂ : (2 * ((2 : E) ^ 2 - 1) : E) = 6 := by norm_num
  rwa [hc₂] at hdes

/-- Concrete `GaloisField p (2 * k)` form of the $p > 3$ Singer Gabor tight projective $2$-design
corollary. -/
theorem cor_singer_gabor_projective_two_design_galoisField {p k r : ℕ} [Fact p.Prime]
    (h3 : 3 < p) (hk : 0 < k) (hr : IsPrimePow r) (hpr : p ∣ r - 1)
    (hdvd : r ^ 2 + r + 1 ∣ p ^ k + 1) :
    let d : ℕ := r ^ 2 + r + 1
    let F := GaloisField p (2 * k)
    let σ := iterateFrobenius F p k
    ∃ α : Fˣ, orderOf α = (p ^ k) ^ 2 - 1 ∧
      IsFFProjectiveTwoDesign σ 2 (2 * (d : F)) 6
        (singerGaborSystem r ((α : F) ^ (((p ^ k) ^ 2 - 1) / d))) := by
  dsimp only
  rcases isQuadraticInvolution_galoisField_frobenius p hk with ⟨hσ, hcard_base⟩
  let _ : FiniteField.IsQuadraticInvolution (iterateFrobenius (GaloisField p (2 * k)) p k) := hσ
  obtain ⟨α, hord⟩ := exists_primitive_unit_galoisField p hk
  exact ⟨α, hord, cor_singer_gabor_projective_two_design_of_three_lt
    (Fact.out : p.Prime) h3 hk hr hpr hdvd
    (iterateFrobenius (GaloisField p (2 * k)) p k) hcard_base hord⟩

end ProjectiveTwoDesignCorollary

/-! ### 5. Mersenne Prime Family and Conditional Infinitude -/

section MersenneInfinitude

/-- Every Mersenne prime exponent $m$ (where $m$ and $r := 2^m - 1$ are prime) yields an admissible
parameter triple $(p, k, r) = (2, 3m, 2^m - 1)$ satisfying $2 \mid r - 1$ and
$(r^2 + r + 1) \cdot (2^m + 1) = 2^{3m} + 1$. -/
theorem gerzon_eq_triple_of_mersennePrimeExponent {m : ℕ}
    (hm : PaperLib.Nat.IsMersennePrimeExponent m) :
    let r : ℕ := 2 ^ m - 1
    Nat.Prime 2 ∧ 0 < 3 * m ∧ IsPrimePow r ∧ 2 ∣ r - 1 ∧ r ^ 2 + r + 1 ∣ 2 ^ (3 * m) + 1 := by
  intro r
  have hm_ge2 : 2 ≤ m := hm.prime.two_le
  have hu_ge4 : 4 ≤ 2 ^ m :=
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm_ge2
  refine ⟨Nat.prime_two, by omega, hm.mersenne_prime.isPrimePow, ?_, ?_⟩
  · obtain ⟨t, ht⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    have h2t : 2 ≤ 2 ^ t :=
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ t)
    have hr_sub : r - 1 = 2 * (2 ^ t - 1) := by
      have hpow : 2 ^ m = 2 * 2 ^ t := by rw [ht, pow_succ']
      dsimp [r]; omega
    exact ⟨2 ^ t - 1, hr_sub⟩
  · refine ⟨2 ^ m + 1, ?_⟩
    have hpow3 : 2 ^ (3 * m) = (2 ^ m) ^ 3 := by rw [mul_comm 3 m, pow_mul]
    rw [hpow3]; dsimp [r]
    zify [show 1 ≤ 2 ^ m by omega]
    ring

/-- Conditioned on the Lenstra–Pomerance–Wagstaff conjecture
(`Nat.LenstraPomeranceWagstaffConjecture`), there are infinitely many dimensions $d = r^2 + r + 1$
admitting a Singer Gabor $(2, 1, 2d)$-ETF construction via admissible triples $(p, k, r)$. -/
theorem infinite_gerzon_eq_triples_of_lenstraPomeranceWagstaff
    (hLPW : PaperLib.Nat.LenstraPomeranceWagstaffConjecture) :
    {d : ℕ | ∃ p k r : ℕ,
      p.Prime ∧ 0 < k ∧ IsPrimePow r ∧ p ∣ r - 1 ∧ d = r ^ 2 + r + 1 ∧ d ∣ p ^ k + 1}.Infinite := by
  have hinf := PaperLib.Nat.infinite_mersennePrimeExponents_of_lenstraPomeranceWagstaff hLPW
  let f : ℕ → ℕ := fun m ↦ (2 ^ m - 1) ^ 2 + (2 ^ m - 1) + 1
  have hinj : Set.InjOn f {m : ℕ | PaperLib.Nat.IsMersennePrimeExponent m} := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hlt_imp : ∀ {a b : ℕ}, 2 ≤ a → a < b → f a < f b := by
      intro a b ha hab
      have h2a : 4 ≤ 2 ^ a :=
        calc
          4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
      have h2ab : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right one_lt_two hab
      have hr_lt : 2 ^ a - 1 < 2 ^ b - 1 := by omega
      dsimp [f]; nlinarith
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact absurd heq (hlt_imp hm₁.prime.two_le hlt).ne
    · rfl
    · exact absurd heq.symm (hlt_imp hm₂.prime.two_le hgt).ne
  refine (hinf.image hinj).mono ?_
  rintro d ⟨m, hm, rfl⟩
  rcases gerzon_eq_triple_of_mersennePrimeExponent hm with ⟨hp, hk, hr, hpr, hdvd⟩
  exact ⟨2, 3 * m, 2 ^ m - 1, hp, hk, hr, hpr, rfl, hdvd⟩

end MersenneInfinitude

/-! ### 6. Concrete Witnesses for Small Dimensions -/

section TableWitnesses

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Explicit witness $(d, p, k, r) = (13, 2, 6, 3)$: there exists $\omega \in \mathrm{GF}(2^{12})$
such that the Singer Gabor system forms a $(2, 1, 26)$-equiangular tight frame of $169$ vectors in
$(\mathrm{GF}(2^{12}))^{13}$. -/
theorem gerzon_eq_witness_d13 :
    ∃ ω : GaloisField 2 12,
      IsFFETF (iterateFrobenius (GaloisField 2 12) 2 6)
        (⊤ : Submodule (GaloisField 2 12) (Fin 13 → GaloisField 2 12))
        2 1 26 (singerGaborSystem 3 ω) := by
  have hr : IsPrimePow 3 := (by norm_num : Nat.Prime 3).isPrimePow
  obtain ⟨α, _, hetf⟩ :=
    thm_gerzon_eq_galoisField (p := 2) (k := 6) (r := 3) (by omega) hr (by norm_num) (by norm_num)
  refine ⟨(α : GaloisField 2 12) ^ (((2 ^ 6) ^ 2 - 1) / (3 ^ 2 + 3 + 1)), ?_⟩
  have hc : (2 * ((3 ^ 2 + 3 + 1 : ℕ) : GaloisField 2 12)) = 26 := by norm_num
  simpa only [hc] using hetf

/-- Explicit witness $(d, p, k, r) = (57, 2, 9, 7)$: there exists $\omega \in \mathrm{GF}(2^{18})$
such that the Singer Gabor system forms a $(2, 1, 114)$-equiangular tight frame of $3249$ vectors
in $(\mathrm{GF}(2^{18}))^{57}$. -/
theorem gerzon_eq_witness_d57 :
    ∃ ω : GaloisField 2 18,
      IsFFETF (iterateFrobenius (GaloisField 2 18) 2 9)
        (⊤ : Submodule (GaloisField 2 18) (Fin 57 → GaloisField 2 18))
        2 1 114 (singerGaborSystem 7 ω) := by
  have hr : IsPrimePow 7 := (by norm_num : Nat.Prime 7).isPrimePow
  obtain ⟨α, _, hetf⟩ :=
    thm_gerzon_eq_galoisField (p := 2) (k := 9) (r := 7) (by omega) hr (by norm_num) (by norm_num)
  refine ⟨(α : GaloisField 2 18) ^ (((2 ^ 9) ^ 2 - 1) / (7 ^ 2 + 7 + 1)), ?_⟩
  have hc : (2 * ((7 ^ 2 + 7 + 1 : ℕ) : GaloisField 2 18)) = 114 := by norm_num
  simpa only [hc] using hetf

/-- Explicit witness $(d, p, k, r) = (73, 7, 12, 8)$: there exists $\omega \in \mathrm{GF}(7^{24})$
such that the Singer Gabor system forms a $(2, 146, 6)$-projective $2$-design (and simultaneously a
$(2, 1, 146)$-ETF) of $5329$ vectors in $(\mathrm{GF}(7^{24}))^{73}$. -/
theorem gerzon_eq_design_witness_d73 :
    ∃ ω : GaloisField 7 24,
      IsFFProjectiveTwoDesign (iterateFrobenius (GaloisField 7 24) 7 12)
        2 146 6 (singerGaborSystem 8 ω) := by
  have hr : IsPrimePow 8 := ⟨2, 3, Nat.prime_two.prime, by omega, by norm_num⟩
  obtain ⟨α, _, hdes⟩ :=
    cor_singer_gabor_projective_two_design_galoisField (p := 7) (k := 12) (r := 8)
      (by omega) (by omega) hr (by norm_num) (by norm_num)
  refine ⟨(α : GaloisField 7 24) ^ (((7 ^ 12) ^ 2 - 1) / (8 ^ 2 + 8 + 1)), ?_⟩
  have hc₁ : (2 * ((8 ^ 2 + 8 + 1 : ℕ) : GaloisField 7 24)) = 146 := by norm_num
  simpa only [hc₁] using hdes

end TableWitnesses

end Papers.arxiv_2101_11756

end
