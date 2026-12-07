module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Luc Baril and Sergey Kirgizov,
   "Lattice paths with a first return decomposition constrained by the maximal height of a
   pattern", arXiv:2110.02831 (v1), https://arxiv.org/abs/2110.02831. Original paper copyright
   (c) 2021 Jean-Luc Baril and Sergey Kirgizov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2110_02831.ClosedForms

/-!
# Closed-Form `r_π = 0` Boundary Counterexamples Across All Four Path Families

Genuine-carrier counterexamples documenting every $r_\pi = 0$ ($\pi = F$) failure of the
unshifted `r = r_π` closed-form specializations in Section 3.1–3.2 of Jean-Luc Baril and Sergey
Kirgizov, *Lattice paths with a first return decomposition constrained by the maximal height of a
pattern* (`arXiv:2110.02831v2`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- **Dyck paths (``, `main.tex` lines 385–395)**: both `(r = 0, u = A_0, v = 0)`
  (`coeff 1 = 1 ≠ 0` and radical over `ℚ`) and literal `(r = 0, u = A_0, v = A_0)`
  (`coeff 0 = 1 ≠ 0` and radical over `ℚ`) fail for $\pi = F$.
- **Motzkin paths (`p = x^2` Eq. (6), `main.tex` lines 464–467, actual Table 2 pattern
  `π = F`)**: both `(r = 0, u = A_0, v = 0)` (`coeff 2 = 1 ≠ 0` and radical over `ℚ`) and literal
  `(r = 0, u = A_0, v = A_0)` (`coeff 0 = 1 ≠ 0` and radical over `ℚ`) fail for $\pi = F$.
- **Skew Dyck paths (``, `main.tex` lines 565–578)**: complements
  `skewDyck_flat_quadratic_zero_ne_zero` and `skewDyck_flat_ne_eq7_zero` (`ClosedForms.lean`)
  by refuting literal `(r = 0, u = A_0, v = A_0)` (`coeff 0 = 1 ≠ 0` and radical over `ℚ`).
- **Skew Motzkin paths (`main.tex` lines 598–605, actual Table 4 pattern `π = F`)**: refutes
  `(r = 0, p = X^2, q = X A_0 + 1, u = A_0, v = 0)` (`coeff 2 = 2 ≠ 0` and radical over `ℚ`) as
  well as Eq. `` at `p = X^2` with `(u = A_0, v = 0)` (`coeff 2 = 2 ≠ 0`).

## Source correspondence (`arXiv:2110.02831v2`)

- Section 3.1 (``, lines 385–395) and Motzkin Eq. (6) at $x^2$ (lines 464–467):
  `dyck_flat_quadratic_zero_ne_zero`, `dyck_flat_ne_eq6_zero`,
  `dyck_flat_quadratic_literal_ne_zero`, `dyck_flat_ne_eq6_literal`,
  `motzkin_flat_quadratic_zero_ne_zero`, `motzkin_flat_ne_eq6_zero`,
  `motzkin_flat_quadratic_literal_ne_zero`, `motzkin_flat_ne_eq6_literal`.
- Section 3.2 (``, lines 565–578) and Skew Motzkin `r_π = 0` prose (lines 598–605):
  `skewDyck_flat_quadratic_literal_ne_zero`, `skewDyck_flat_ne_eq7_literal`,
  `skewMotzkin_flat_quadratic_zero_ne_zero`, `skewMotzkin_flat_ne_radical_zero`,
  `skewMotzkin_flat_ne_eq7_at_X_sq_zero`.

## Formalization Notes

Documents and refutes all remaining $r_\pi = 0$ (`u = A_0, v = 0` and literal `v = A_0`) closed-form
discrepancies in Sections 3.1–3.2 (see `README.md#formalization-notes` §3).
-/

public section

namespace Papers.arxiv_2110_02831

open Combinatorics PowerSeries
open scoped PowerSeries

private lemma not_infix_of_amplitude_zero_of_no_flat {π : List SkewMotzkinStep}
    (hπ : π ≠ []) (hr : patternAmplitude π = 0) {w : List SkewMotzkinStep}
    (hw : ∀ s ∈ w, s ≠ .flat) : ¬ π <:+: w := by
  have hflat : ∀ s ∈ π, s = .flat := (patternAmplitude_eq_zero_iff π).mp hr
  cases π with
  | nil => exact absurd rfl hπ
  | cons s₀ _ =>
    rintro ⟨u, v, heq⟩
    have hm : .flat ∈ w := by rw [← heq]; simp [hflat s₀ List.mem_cons_self]
    exact hw .flat hm rfl

private lemma patternHeight_flat_eq_zero_of_length_lt_three {P : SkewMotzkinPath}
    (hP : P.length < 3) : P.patternHeight [.flat] = 0 := by
  by_cases hs : P.semilength = 0
  · rw [SkewMotzkinPath.patternHeight_def]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun i hi ↦ ?_)
    have hZ : (P.occHeight [.flat] i : ℤ) = 0 := by
      rw [P.coe_occHeight [.flat] i]
      have hc := P.count_up_eq_count_down_add_count_left
      rw [SkewMotzkinPath.semilength_def] at hs
      have hno : ∀ s ∈ P.toList, s.dy = 0 := fun s hm ↦ by
        cases s with
        | flat => rfl
        | up => have := List.count_pos_iff.mpr hm; omega
        | down => have := List.count_pos_iff.mpr hm; omega
        | left => have := List.count_pos_iff.mpr hm; omega
      have htake : ∀ s ∈ (P.toList.take i), s.dy = 0 :=
        fun s hm ↦ hno s (List.mem_of_mem_take hm)
      have hend0 : ∀ (w : List SkewMotzkinStep) (x₀ : ℤ),
          (∀ s ∈ w, s.dy = 0) → (SkewMotzkinStep.endPoint (x₀, 0) w).2 = 0 := by
        intro w; induction w with
        | nil => intro _ _; rfl
        | cons t w ih =>
          intro x₀ hw
          rw [SkewMotzkinStep.endPoint_cons, zero_add, hw t List.mem_cons_self]
          exact ih (x₀ + t.dx) fun s hm ↦ hw s (List.mem_cons_of_mem _ hm)
      rw [hend0 (P.toList.take i) 0 htake]
      have hsub : (P.toList.drop i).take 1 = [.flat] := by simpa using (mem_occIndices.mp hi).2
      rw [show ([.flat] : List SkewMotzkinStep).length = 1 from rfl, hsub]
      decide
    omega
  · have hc : P.toList.count .flat = 0 := by
      have := P.length_eq_two_mul_semilength_add_count_flat; omega
    have hno : ¬ [.flat] <:+: P.toList := fun ⟨u, v, heq⟩ ↦
      have hm : .flat ∈ P.toList := by rw [← heq]; simp
      by have := List.count_pos_iff.mpr hm; omega
    rw [SkewMotzkinPath.patternHeight_eq_zero_of_not_infix hno]

private lemma coeff_motzkin_sub_fiber_zero_flat_of_le_two (R : Type*) [CommRing R] :
    ∀ n ≤ 2,
      coeff n (motzkinConstrainedSeries R [.flat] -
        motzkinConstrainedFiberSeries R [.flat] 0) = 0 := by
  intro n hn
  rw [map_sub, coeff_motzkinConstrainedSeries, coeff_motzkinConstrainedFiberSeries]
  have hself :
      ((finite_motzkinConstrainedPath [.flat] n).toFinset).filter
          (fun P ↦ P.1.patternHeight [.flat] = 0) =
        (finite_motzkinConstrainedPath [.flat] n).toFinset := by
    rw [Finset.filter_eq_self]
    intro P hP
    have hlen : P.1.length = n := by simpa using hP
    exact patternHeight_flat_eq_zero_of_length_lt_three (by omega)
  rw [hself, sub_self]

private lemma coeff_skewMotzkin_sub_fiber_zero_flat_of_le_two (R : Type*) [CommRing R] :
    ∀ n ≤ 2,
      coeff n (skewMotzkinConstrainedSeries R [.flat] -
        skewMotzkinConstrainedFiberSeries R [.flat] 0) = 0 := by
  intro n hn
  rw [map_sub, coeff_skewMotzkinConstrainedSeries, coeff_skewMotzkinConstrainedFiberSeries]
  have hself :
      ((finite_skewMotzkinConstrainedPath [.flat] n).toFinset).filter
          (fun P ↦ P.1.patternHeight [.flat] = 0) =
        (finite_skewMotzkinConstrainedPath [.flat] n).toFinset := by
    rw [Finset.filter_eq_self]
    intro P hP
    have hlen : P.1.length = n := by simpa using hP
    exact patternHeight_flat_eq_zero_of_length_lt_three (by omega)
  rw [hself, sub_self]

private lemma r_zero_literal_quad_ne {p q u S : ℤ⟦X⟧} (hp : constantCoeff p = 0)
    (hu : constantCoeff u = 1) (hS : constantCoeff S = 1) :
    mobiusD p q u u * S ^ 2 + (mobiusC p q u u - mobiusB p q u u) * S -
      mobiusA p q u u ≠ 0 := fun hz ↦ by
  have hc := congrArg constantCoeff hz
  simp [mobiusA_def, mobiusB_def, mobiusC_def, mobiusD_def, hp, hu, hS] at hc

private lemma r_zero_literal_rad_ne {m : ℕ} (hm : 1 ≤ m) {q u S : ℚ⟦X⟧}
    (hq : 0 ≤ constantCoeff q) (hu : constantCoeff u = 1) (hS : constantCoeff S = 1) :
    2 * mobiusD (X ^ m) q u u * S ≠
      -(mobiusC (X ^ m) q u u - mobiusB (X ^ m) q u u) -
        posSqrt (mobiusDiscriminant (X ^ m) q u u) := fun heq ↦ by
  have hp : constantCoeff ((X : ℚ⟦X⟧) ^ m) = 0 := by simp [show m ≠ 0 by omega]
  have hprod := four_mul_mobiusD_mul_quadratic_eq_zero_of_posSqrt_eq hp heq
  have hd : 4 * mobiusD ((X : ℚ⟦X⟧) ^ m) q u u *
      (mobiusD (X ^ m) q u u * S ^ 2 + (mobiusC (X ^ m) q u u - mobiusB (X ^ m) q u u) * S -
        mobiusA (X ^ m) q u u) =
      X ^ (2 * m) * (4 * (q + u + u) * (mobiusD (X ^ m) q u u * S ^ 2 +
        (mobiusC (X ^ m) q u u - mobiusB (X ^ m) q u u) * S - mobiusA (X ^ m) q u u)) := by
    rw [mobiusD_def]; ring
  rw [hd] at hprod
  have hc := congrArg (coeff (2 * m)) hprod
  rw [coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
    map_zero, map_mul, map_mul, map_ofNat, map_add, map_add, map_sub, map_add, map_mul, map_mul,
    map_pow, mobiusA_def, mobiusB_def, mobiusC_def, mobiusD_def] at hc
  simp [hp, hu, hS] at hc
  linarith

private lemma r_zero_v_zero_quad_id {K : Type*} [CommRing K] (p q u A : K⟦X⟧) :
    mobiusD p q u 0 * A ^ 2 + (mobiusC p q u 0 - mobiusB p q u 0) * A - mobiusA p q u 0 =
      p ^ 2 * ((q + u) * A * (A + q)) + p * (u * (A + q)) - (A - u) := by
  rw [mobiusA_def, mobiusB_def, mobiusC_def, mobiusD_def]; ring

private lemma r_zero_v_zero_coeff_k {K : Type*} [CommRing K] {k : ℕ} (hk : 1 ≤ k)
    {q u A : K⟦X⟧} (hA : ∀ n ≤ k, coeff n (A - u) = 0) (hu : constantCoeff u = 1) :
    coeff k (mobiusD (X ^ k) q u 0 * A ^ 2 +
      (mobiusC (X ^ k) q u 0 - mobiusB (X ^ k) q u 0) * A - mobiusA (X ^ k) q u 0) =
      1 + constantCoeff q := by
  rw [r_zero_v_zero_quad_id, map_sub, map_add, show ((X : K⟦X⟧) ^ k) ^ 2 = X ^ (2 * k) by
    rw [← pow_mul, mul_comm k 2]]
  rw [coeff_X_pow_mul', ite_eq_right (by omega), zero_add, coeff_X_pow_mul', ite_eq_left le_rfl,
    Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_mul, map_add, hA k le_rfl, sub_zero, hu,
    one_mul]
  have h0 : coeff 0 A = coeff 0 u := sub_eq_zero.mp (by simpa using hA 0 (Nat.zero_le k))
  rw [← coeff_zero_eq_constantCoeff_apply, h0, coeff_zero_eq_constantCoeff_apply, hu, add_comm]

private lemma r_zero_v_zero_rad_ne {k : ℕ} (hk : 1 ≤ k) {q u A : ℚ⟦X⟧}
    (hq : 0 ≤ constantCoeff q) (hA : ∀ n ≤ k, coeff n (A - u) = 0)
    (hu : constantCoeff u = 1) :
    2 * mobiusD (X ^ k) q u 0 * A ≠
      -(mobiusC (X ^ k) q u 0 - mobiusB (X ^ k) q u 0) -
        posSqrt (mobiusDiscriminant (X ^ k) q u 0) := fun heq ↦ by
  set Q := mobiusD ((X : ℚ⟦X⟧) ^ k) q u 0 * A ^ 2 +
    (mobiusC (X ^ k) q u 0 - mobiusB (X ^ k) q u 0) * A - mobiusA (X ^ k) q u 0
  have hprod := four_mul_mobiusD_mul_quadratic_eq_zero_of_posSqrt_eq
    (by simp [show k ≠ 0 by omega]) heq
  rw [show 4 * mobiusD ((X : ℚ⟦X⟧) ^ k) q u 0 * Q =
      X ^ (2 * k) * (4 * (q + u) * Q) by rw [mobiusD_def]; ring] at hprod
  have hc := congrArg (coeff (2 * k + k)) hprod
  rw [coeff_X_pow_mul', ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    map_zero, coeff_mul] at hc
  have hlt : ∀ j < k, coeff j Q = 0 := fun j hj ↦ by
    rw [show Q = (X ^ (2 * k) * ((q + u) * A * (A + q))) + X ^ k * (u * (A + q)) - (A - u) by
      simp only [Q, r_zero_v_zero_quad_id]; ring]
    rw [map_sub, map_add, coeff_X_pow_mul', ite_eq_right (by omega), coeff_X_pow_mul',
      ite_eq_right (by omega), hA j (le_of_lt hj)]; norm_num
  rw [Finset.sum_eq_single (0, k) (fun ab hab hne ↦ by
    have hsum := Finset.mem_antidiagonal.mp hab
    have hb : ab.2 < k := by
      rcases eq_or_ne ab.2 k with he | hne2
      · exact absurd (Prod.ext (by omega) he) hne
      · omega
    rw [hlt ab.2 hb, mul_zero]) (fun h0 ↦ absurd (Finset.mem_antidiagonal.mpr (zero_add k)) h0),
    coeff_zero_eq_constantCoeff_apply, map_mul, map_ofNat, map_add, hu] at hc
  have hck : coeff k Q = 1 + constantCoeff q := r_zero_v_zero_coeff_k hk hA hu
  rw [hck] at hc
  nlinarith

/-! ### Dyck `r_π = 0` (`π = [.flat]`) Eq. `` counterexamples -/

/-- For any nonempty pattern `π` of amplitude `0`, `dyckConstrainedSeries R π` coincides with
`dyckConstrainedFiberSeries R π 0`. -/
theorem dyckConstrainedSeries_eq_fiber_zero_of_amplitude_zero (R : Type*) [Semiring R]
    {π : List SkewMotzkinStep} (hπ : π ≠ []) (hr : patternAmplitude π = 0) :
    dyckConstrainedSeries R π = dyckConstrainedFiberSeries R π 0 := by
  ext n
  rw [coeff_dyckConstrainedSeries, coeff_dyckConstrainedFiberSeries]
  congr 2
  symm
  rw [Finset.filter_eq_self]
  intro P _
  exact SkewMotzkinPath.patternHeight_eq_zero_of_not_infix
    (not_infix_of_amplitude_zero_of_no_flat hπ hr fun s hs hfl ↦ (P.2.1 s hs).2 hfl)

/-- For `π = [.flat]` (`r_π = 0`), the `(u = A_0, v = 0)` Dyck Möbius quadratic expression fails at
coefficient `1` (`1 ≠ 0`) over `ℤ`. -/
theorem dyck_flat_quadratic_zero_ne_zero :
    mobiusD X 0 (dyckConstrainedFiberSeries ℤ [.flat] 0) 0 *
        dyckConstrainedSeries ℤ [.flat] ^ 2 +
      (mobiusC X 0 (dyckConstrainedFiberSeries ℤ [.flat] 0) 0 -
        mobiusB X 0 (dyckConstrainedFiberSeries ℤ [.flat] 0) 0) *
        dyckConstrainedSeries ℤ [.flat] -
      mobiusA X 0 (dyckConstrainedFiberSeries ℤ [.flat] 0) 0 ≠ 0 := by
  have hA : dyckConstrainedSeries ℤ [.flat] = dyckConstrainedFiberSeries ℤ [.flat] 0 :=
    dyckConstrainedSeries_eq_fiber_zero_of_amplitude_zero ℤ (by decide) rfl
  have hc1 := r_zero_v_zero_coeff_k (K := ℤ) (k := 1) le_rfl (q := 0)
    (u := dyckConstrainedFiberSeries ℤ [.flat] 0) (A := dyckConstrainedSeries ℤ [.flat])
    (fun n _ ↦ by simp [hA]) (by simp)
  intro hz
  rw [pow_one] at hc1
  rw [hz, map_zero, map_zero, add_zero] at hc1
  norm_num at hc1

/-- Over `ℚ`, for `π = [.flat]`, the `(r = 0, u = A_0, v = 0)` specialization of Dyck Eq.
`` fails. -/
theorem dyck_flat_ne_eq6_zero :
    2 * X ^ 2 * (0 + dyckConstrainedFiberSeries ℚ [.flat] 0) *
        dyckConstrainedSeries ℚ [.flat] ≠
      X ^ 2 * dyckConstrainedFiberSeries ℚ [.flat] 0 * 0 + X ^ 2 * (0 : ℚ⟦X⟧) ^ 2 -
        dyckConstrainedFiberSeries ℚ [.flat] 0 * X + 1 -
        posSqrt (dyckClosedDiscriminant X (dyckConstrainedFiberSeries ℚ [.flat] 0) 0) := by
  have hA : dyckConstrainedSeries ℚ [.flat] = dyckConstrainedFiberSeries ℚ [.flat] 0 :=
    dyckConstrainedSeries_eq_fiber_zero_of_amplitude_zero ℚ (by decide) rfl
  have hne := r_zero_v_zero_rad_ne (k := 1) le_rfl (q := (0 : ℚ⟦X⟧))
    (u := dyckConstrainedFiberSeries ℚ [.flat] 0) (A := dyckConstrainedSeries ℚ [.flat])
    (by simp) (fun n _ ↦ by simp [hA]) (by simp)
  intro heq; apply hne
  rw [two_mul_mobiusD_zero, neg_mobiusC_sub_mobiusB_zero,
    ← dyckClosedDiscriminant_eq_mobiusDiscriminant]
  simpa only [pow_one] using heq

/-- For `π = [.flat]` (`r_π = 0`), the literal `v = A_0` Dyck Möbius quadratic expression fails at
constant term `1 ≠ 0` over `ℤ`. -/
theorem dyck_flat_quadratic_literal_ne_zero :
    mobiusD X 0 (dyckConstrainedFiberSeries ℤ [.flat] 0)
        (dyckConstrainedFiberSeries ℤ [.flat] 0) *
        dyckConstrainedSeries ℤ [.flat] ^ 2 +
      (mobiusC X 0 (dyckConstrainedFiberSeries ℤ [.flat] 0)
          (dyckConstrainedFiberSeries ℤ [.flat] 0) -
        mobiusB X 0 (dyckConstrainedFiberSeries ℤ [.flat] 0)
          (dyckConstrainedFiberSeries ℤ [.flat] 0)) *
        dyckConstrainedSeries ℤ [.flat] -
      mobiusA X 0 (dyckConstrainedFiberSeries ℤ [.flat] 0)
        (dyckConstrainedFiberSeries ℤ [.flat] 0) ≠ 0 :=
  r_zero_literal_quad_ne constantCoeff_X (by simp) (by simp)

/-- Over `ℚ`, for `π = [.flat]`, the literal `(r = 0, u = A_0, v = A_0)` specialization of Dyck Eq.
`` fails. -/
theorem dyck_flat_ne_eq6_literal :
    2 * X ^ 2 *
        (dyckConstrainedFiberSeries ℚ [.flat] 0 + dyckConstrainedFiberSeries ℚ [.flat] 0) *
        dyckConstrainedSeries ℚ [.flat] ≠
      X ^ 2 * dyckConstrainedFiberSeries ℚ [.flat] 0 *
          dyckConstrainedFiberSeries ℚ [.flat] 0 +
        X ^ 2 * dyckConstrainedFiberSeries ℚ [.flat] 0 ^ 2 -
        dyckConstrainedFiberSeries ℚ [.flat] 0 * X + 1 -
        posSqrt
          (dyckClosedDiscriminant X (dyckConstrainedFiberSeries ℚ [.flat] 0)
            (dyckConstrainedFiberSeries ℚ [.flat] 0)) := by
  have hne := r_zero_literal_rad_ne (m := 1) le_rfl (q := (0 : ℚ⟦X⟧))
    (u := dyckConstrainedFiberSeries ℚ [.flat] 0) (S := dyckConstrainedSeries ℚ [.flat])
    (by simp) (by simp) (by simp)
  intro heq; apply hne
  rw [two_mul_mobiusD_zero, neg_mobiusC_sub_mobiusB_zero,
    ← dyckClosedDiscriminant_eq_mobiusDiscriminant]
  simpa only [pow_one] using heq

/-! ### Motzkin `r_π = 0` (`π = [.flat]`, Table 2 pattern) Eq. (6) at `x^2` counterexamples -/

/-- For the Table 2 pattern `π = [.flat]` (`r_π = 0`), the `(u = A_0, v = 0)` Motzkin `p = X^2`
Möbius quadratic expression fails at coefficient `2` (`1 ≠ 0`) over `ℤ`. -/
theorem motzkin_flat_quadratic_zero_ne_zero :
    mobiusD (X ^ 2) 0 (motzkinConstrainedFiberSeries ℤ [.flat] 0) 0 *
        motzkinConstrainedSeries ℤ [.flat] ^ 2 +
      (mobiusC (X ^ 2) 0 (motzkinConstrainedFiberSeries ℤ [.flat] 0) 0 -
        mobiusB (X ^ 2) 0 (motzkinConstrainedFiberSeries ℤ [.flat] 0) 0) *
        motzkinConstrainedSeries ℤ [.flat] -
      mobiusA (X ^ 2) 0 (motzkinConstrainedFiberSeries ℤ [.flat] 0) 0 ≠ 0 := by
  have hc2 := r_zero_v_zero_coeff_k (K := ℤ) (k := 2) (by decide) (q := 0)
    (u := motzkinConstrainedFiberSeries ℤ [.flat] 0) (A := motzkinConstrainedSeries ℤ [.flat])
    (coeff_motzkin_sub_fiber_zero_flat_of_le_two ℤ) (by simp)
  intro hz
  rw [hz, map_zero, map_zero, add_zero] at hc2
  norm_num at hc2

/-- Over `ℚ`, for `π = [.flat]`, the `(r = 0, u = A_0, v = 0)` specialization of Eq. ``
at `p = X^2` fails. -/
theorem motzkin_flat_ne_eq6_zero :
    2 * X ^ 4 * (0 + motzkinConstrainedFiberSeries ℚ [.flat] 0) *
        motzkinConstrainedSeries ℚ [.flat] ≠
      X ^ 4 * motzkinConstrainedFiberSeries ℚ [.flat] 0 * 0 + X ^ 4 * (0 : ℚ⟦X⟧) ^ 2 -
        motzkinConstrainedFiberSeries ℚ [.flat] 0 * X ^ 2 + 1 -
        posSqrt
          (dyckClosedDiscriminant (X ^ 2) (motzkinConstrainedFiberSeries ℚ [.flat] 0) 0) := by
  have hne := r_zero_v_zero_rad_ne (k := 2) (by decide) (q := (0 : ℚ⟦X⟧))
    (u := motzkinConstrainedFiberSeries ℚ [.flat] 0) (A := motzkinConstrainedSeries ℚ [.flat])
    (by simp) (coeff_motzkin_sub_fiber_zero_flat_of_le_two ℚ) (by simp)
  intro heq; apply hne
  rw [two_mul_mobiusD_zero, neg_mobiusC_sub_mobiusB_zero,
    ← dyckClosedDiscriminant_eq_mobiusDiscriminant]
  have hp4 : ((X ^ 2 : ℚ⟦X⟧) ^ 2) = X ^ 4 := by ring
  linear_combination heq + (2 * (0 + motzkinConstrainedFiberSeries ℚ [.flat] 0) *
    motzkinConstrainedSeries ℚ [.flat] - motzkinConstrainedFiberSeries ℚ [.flat] 0 * 0 -
    (0 : ℚ⟦X⟧) ^ 2) * hp4

/-- For `π = [.flat]` (`r_π = 0`), the literal `v = A_0` Motzkin `p = X^2` Möbius quadratic
expression fails at constant term `1 ≠ 0` over `ℤ`. -/
theorem motzkin_flat_quadratic_literal_ne_zero :
    mobiusD (X ^ 2) 0 (motzkinConstrainedFiberSeries ℤ [.flat] 0)
        (motzkinConstrainedFiberSeries ℤ [.flat] 0) *
        motzkinConstrainedSeries ℤ [.flat] ^ 2 +
      (mobiusC (X ^ 2) 0 (motzkinConstrainedFiberSeries ℤ [.flat] 0)
          (motzkinConstrainedFiberSeries ℤ [.flat] 0) -
        mobiusB (X ^ 2) 0 (motzkinConstrainedFiberSeries ℤ [.flat] 0)
          (motzkinConstrainedFiberSeries ℤ [.flat] 0)) *
        motzkinConstrainedSeries ℤ [.flat] -
      mobiusA (X ^ 2) 0 (motzkinConstrainedFiberSeries ℤ [.flat] 0)
        (motzkinConstrainedFiberSeries ℤ [.flat] 0) ≠ 0 :=
  r_zero_literal_quad_ne (by simp) (by simp) (by simp)

/-- Over `ℚ`, for `π = [.flat]`, the literal `(r = 0, u = A_0, v = A_0)` specialization of Eq.
`` at `p = X^2` fails. -/
theorem motzkin_flat_ne_eq6_literal :
    2 * X ^ 4 *
        (motzkinConstrainedFiberSeries ℚ [.flat] 0 + motzkinConstrainedFiberSeries ℚ [.flat] 0) *
        motzkinConstrainedSeries ℚ [.flat] ≠
      X ^ 4 * motzkinConstrainedFiberSeries ℚ [.flat] 0 *
          motzkinConstrainedFiberSeries ℚ [.flat] 0 +
        X ^ 4 * motzkinConstrainedFiberSeries ℚ [.flat] 0 ^ 2 -
        motzkinConstrainedFiberSeries ℚ [.flat] 0 * X ^ 2 + 1 -
        posSqrt
          (dyckClosedDiscriminant (X ^ 2) (motzkinConstrainedFiberSeries ℚ [.flat] 0)
            (motzkinConstrainedFiberSeries ℚ [.flat] 0)) := by
  have hne := r_zero_literal_rad_ne (m := 2) (by decide) (q := (0 : ℚ⟦X⟧))
    (u := motzkinConstrainedFiberSeries ℚ [.flat] 0) (S := motzkinConstrainedSeries ℚ [.flat])
    (by simp) (by simp) (by simp)
  intro heq; apply hne
  rw [two_mul_mobiusD_zero, neg_mobiusC_sub_mobiusB_zero,
    ← dyckClosedDiscriminant_eq_mobiusDiscriminant]
  have hp4 : ((X ^ 2 : ℚ⟦X⟧) ^ 2) = X ^ 4 := by ring
  linear_combination heq + (2 * (motzkinConstrainedFiberSeries ℚ [.flat] 0 +
    motzkinConstrainedFiberSeries ℚ [.flat] 0) * motzkinConstrainedSeries ℚ [.flat] -
    motzkinConstrainedFiberSeries ℚ [.flat] 0 * motzkinConstrainedFiberSeries ℚ [.flat] 0 -
    motzkinConstrainedFiberSeries ℚ [.flat] 0 ^ 2) * hp4

/-! ### Skew Dyck literal `v = A_0` and Skew Motzkin `r_π = 0` (`π = [.flat]`) counterexamples -/

/-- For `π = [.flat]` (`r_π = 0`), the literal `v = A_0` skew Dyck Möbius quadratic expression fails
at constant term `1 ≠ 0` over `ℤ`. -/
theorem skewDyck_flat_quadratic_literal_ne_zero :
    mobiusD X 1 (skewDyckConstrainedFiberSeries ℤ [.flat] 0)
        (skewDyckConstrainedFiberSeries ℤ [.flat] 0) *
        skewDyckConstrainedSeries ℤ [.flat] ^ 2 +
      (mobiusC X 1 (skewDyckConstrainedFiberSeries ℤ [.flat] 0)
          (skewDyckConstrainedFiberSeries ℤ [.flat] 0) -
        mobiusB X 1 (skewDyckConstrainedFiberSeries ℤ [.flat] 0)
          (skewDyckConstrainedFiberSeries ℤ [.flat] 0)) *
        skewDyckConstrainedSeries ℤ [.flat] -
      mobiusA X 1 (skewDyckConstrainedFiberSeries ℤ [.flat] 0)
        (skewDyckConstrainedFiberSeries ℤ [.flat] 0) ≠ 0 :=
  r_zero_literal_quad_ne constantCoeff_X (by simp) (by simp)

/-- Over `ℚ`, for `π = [.flat]`, the literal `(r = 0, u = A_0, v = A_0)` specialization of skew
Dyck Eq. `` fails. -/
theorem skewDyck_flat_ne_eq7_literal :
    2 * X ^ 2 *
        (1 + skewDyckConstrainedFiberSeries ℚ [.flat] 0 +
          skewDyckConstrainedFiberSeries ℚ [.flat] 0) *
        skewDyckConstrainedSeries ℚ [.flat] ≠
      skewDyckConstrainedFiberSeries ℚ [.flat] 0 * skewDyckConstrainedFiberSeries ℚ [.flat] 0 *
          X ^ 2 +
        skewDyckConstrainedFiberSeries ℚ [.flat] 0 ^ 2 * X ^ 2 -
        X ^ 2 * skewDyckConstrainedFiberSeries ℚ [.flat] 0 -
        X * skewDyckConstrainedFiberSeries ℚ [.flat] 0 - X ^ 2 + 1 -
        posSqrt
          (skewDyckClosedDiscriminant X (skewDyckConstrainedFiberSeries ℚ [.flat] 0)
            (skewDyckConstrainedFiberSeries ℚ [.flat] 0)) := by
  have hne := r_zero_literal_rad_ne (m := 1) le_rfl (q := (1 : ℚ⟦X⟧))
    (u := skewDyckConstrainedFiberSeries ℚ [.flat] 0) (S := skewDyckConstrainedSeries ℚ [.flat])
    (by simp) (by simp) (by simp)
  intro heq; apply hne
  rw [two_mul_mobiusD_one, neg_mobiusC_sub_mobiusB_one,
    ← skewDyckClosedDiscriminant_eq_mobiusDiscriminant]
  simpa only [pow_one] using heq

/-- For the Table 4 pattern `π = [.flat]` (`r_π = 0`), the `(r = 0, p = X^2, q = X * A_0 + 1,
u = A_0, v = 0)` skew Motzkin Möbius quadratic fails at coefficient `2` (`2 ≠ 0`) over `ℤ`. -/
theorem skewMotzkin_flat_quadratic_zero_ne_zero :
    mobiusD (X ^ 2) (X * skewMotzkinConstrainedFiberSeries ℤ [.flat] 0 + 1)
        (skewMotzkinConstrainedFiberSeries ℤ [.flat] 0) 0 *
        skewMotzkinConstrainedSeries ℤ [.flat] ^ 2 +
      (mobiusC (X ^ 2) (X * skewMotzkinConstrainedFiberSeries ℤ [.flat] 0 + 1)
          (skewMotzkinConstrainedFiberSeries ℤ [.flat] 0) 0 -
        mobiusB (X ^ 2) (X * skewMotzkinConstrainedFiberSeries ℤ [.flat] 0 + 1)
          (skewMotzkinConstrainedFiberSeries ℤ [.flat] 0) 0) *
        skewMotzkinConstrainedSeries ℤ [.flat] -
      mobiusA (X ^ 2) (X * skewMotzkinConstrainedFiberSeries ℤ [.flat] 0 + 1)
        (skewMotzkinConstrainedFiberSeries ℤ [.flat] 0) 0 ≠ 0 := by
  have hc2 := r_zero_v_zero_coeff_k (K := ℤ) (k := 2) (by decide)
    (q := X * skewMotzkinConstrainedFiberSeries ℤ [.flat] 0 + 1)
    (u := skewMotzkinConstrainedFiberSeries ℤ [.flat] 0)
    (A := skewMotzkinConstrainedSeries ℤ [.flat])
    (coeff_skewMotzkin_sub_fiber_zero_flat_of_le_two ℤ) (by simp)
  intro hz
  rw [hz, map_zero, map_add, map_mul, constantCoeff_X, zero_mul, zero_add, map_one] at hc2
  norm_num at hc2

/-- Over `ℚ`, for `π = [.flat]`, the `(r = 0, p = X^2, q = X * A_0 + 1, u = A_0, v = 0)` skew
Motzkin formal-square-root closed form fails. -/
theorem skewMotzkin_flat_ne_radical_zero :
    2 * mobiusD (X ^ 2) (X * skewMotzkinConstrainedFiberSeries ℚ [.flat] 0 + 1)
          (skewMotzkinConstrainedFiberSeries ℚ [.flat] 0) 0 *
        skewMotzkinConstrainedSeries ℚ [.flat] ≠
      -(mobiusC (X ^ 2) (X * skewMotzkinConstrainedFiberSeries ℚ [.flat] 0 + 1)
            (skewMotzkinConstrainedFiberSeries ℚ [.flat] 0) 0 -
          mobiusB (X ^ 2) (X * skewMotzkinConstrainedFiberSeries ℚ [.flat] 0 + 1)
            (skewMotzkinConstrainedFiberSeries ℚ [.flat] 0) 0) -
        posSqrt
          (mobiusDiscriminant (X ^ 2) (X * skewMotzkinConstrainedFiberSeries ℚ [.flat] 0 + 1)
            (skewMotzkinConstrainedFiberSeries ℚ [.flat] 0) 0) :=
  r_zero_v_zero_rad_ne (k := 2) (by decide)
    (q := X * skewMotzkinConstrainedFiberSeries ℚ [.flat] 0 + 1)
    (u := skewMotzkinConstrainedFiberSeries ℚ [.flat] 0)
    (A := skewMotzkinConstrainedSeries ℚ [.flat]) (by simp)
    (coeff_skewMotzkin_sub_fiber_zero_flat_of_le_two ℚ) (by simp)

/-- Over `ℚ`, for `π = [.flat]`, substituting `p = X^2` with `(u = A_0, v = 0)` into skew Dyck
Eq. `` (`q = 1`) also fails. -/
theorem skewMotzkin_flat_ne_eq7_at_X_sq_zero :
    2 * X ^ 4 * (1 + 0 + skewMotzkinConstrainedFiberSeries ℚ [.flat] 0) *
        skewMotzkinConstrainedSeries ℚ [.flat] ≠
      skewMotzkinConstrainedFiberSeries ℚ [.flat] 0 * 0 * X ^ 4 + (0 : ℚ⟦X⟧) ^ 2 * X ^ 4 -
        X ^ 4 * skewMotzkinConstrainedFiberSeries ℚ [.flat] 0 -
        X ^ 2 * skewMotzkinConstrainedFiberSeries ℚ [.flat] 0 - X ^ 4 + 1 -
        posSqrt
          (skewDyckClosedDiscriminant (X ^ 2)
            (skewMotzkinConstrainedFiberSeries ℚ [.flat] 0) 0) := by
  have hne := r_zero_v_zero_rad_ne (k := 2) (by decide) (q := (1 : ℚ⟦X⟧))
    (u := skewMotzkinConstrainedFiberSeries ℚ [.flat] 0)
    (A := skewMotzkinConstrainedSeries ℚ [.flat]) (by simp)
    (coeff_skewMotzkin_sub_fiber_zero_flat_of_le_two ℚ) (by simp)
  intro heq; apply hne
  rw [two_mul_mobiusD_one, neg_mobiusC_sub_mobiusB_one,
    ← skewDyckClosedDiscriminant_eq_mobiusDiscriminant]
  have hp4 : ((X ^ 2 : ℚ⟦X⟧) ^ 2) = X ^ 4 := by ring
  linear_combination heq + (2 * (1 + 0 + skewMotzkinConstrainedFiberSeries ℚ [.flat] 0) *
    skewMotzkinConstrainedSeries ℚ [.flat] - skewMotzkinConstrainedFiberSeries ℚ [.flat] 0 * 0 -
    (0 : ℚ⟦X⟧) ^ 2 + skewMotzkinConstrainedFiberSeries ℚ [.flat] 0 + 1) * hp4

end Papers.arxiv_2110_02831
