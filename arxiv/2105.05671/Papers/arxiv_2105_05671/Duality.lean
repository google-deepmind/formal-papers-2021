module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadiusz Bochniak, Leszek Hadasz,
   Piotr Korcyl, Błażej Ruba, "Dynamics of a lattice 2-group gauge theory model",
   arXiv:2105.05671 (v2), https://arxiv.org/abs/2105.05671, DOI: 10.1007/JHEP09(2021)068.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Papers.arxiv_2105_05671.Factorization

/-!
# Kramers–Wannier Dualities, Critical Couplings, and Ground-State Orbits

This module formalizes the duality, critical-coupling, and ground-state orbit analysis of Section
2.4 (`\label{phase_diag}`, `main.tex:316-344`) together with the representative coupling bounds of
Section 3.2 (`main.tex:424-428`) of `arXiv:2105.05671v2`:
- Wegner's $D = 4$ critical coupling $J_1^{\mathrm{crit}} = \frac{1}{2}\mathrm{arsinh}(1) \approx
  0.441$ and certified rational bounds.
- The Kramers–Wannier duality relation $\sinh(2 J_2)\sinh(2 J_{\mathrm{Ising}}) = 1$, its
  involution / order-reversing / $\tanh J = e^{-2 J'}$ properties,
  and the certified critical value $J_2^{\mathrm{crit}} \approx 0.953294(1)$ obtained from
  Lundow–Markström's
  $J_{\mathrm{Ising}}^{\mathrm{crit}} = 0.1496947(5)$, together with verification that
  $(0.43, 0.46) \times (0.10, 1.10)$ straddle $(J_1^{\mathrm{crit}}, J_2^{\mathrm{crit}})$.
- Exact finite-torus $\mathbb{Z}_2$ character-expansion Kramers–Wannier dualities for both
  Wegner's $\mathbb{Z}_2$ gauge model (`main.tex:326`, Footnote 1) and the trivial-sector face
  partition function $W_{\mathbf{1}, \mathrm{trivial}}(J_2)$ (`main.tex:334`, Footnote 2).
- Exact ground-state gauge-orbit counts in $D = 4$: $16$ Wegner minima (`main.tex:330`) and $256$
  $\mathbb{Z}_4$ link minima ($16$ per topological charge sector, `main.tex:332`).

## Main declarations

- `j1Crit`, `abs_j1Crit_sub_approx_lt`, `IsKramersWannierDual`, `dualCoupling`,
  `jIsingCritCorrected`, `j2Crit`, `abs_j2Crit_sub_reported_lt`: critical couplings and
  Kramers–Wannier duality calculus.
- `z2_kramers_wannier_duality`, `wegner_kramers_wannier_duality`,
  `trivialSector_kramers_wannier_duality`: exact finite-torus $\mathbb{Z}_2$ dualities.
- `flatLinkOrbitEquiv`, `wegnerFlatOrbitEquiv`, `card_wegnerFlatOrbits_dim4`,
  `card_flatLinkOrbits_dim4`, `card_flatLinkOrbits_in_sector_dim4`: ground-state orbit counts.

## Source correspondence

- `main.tex:321-343`, `424-428`,
  `\label{eq: j2 selected values}`:
  `j1Crit`, `abs_j1Crit_sub_approx_lt`, `IsKramersWannierDual`, `dualCoupling`, `j2Crit`,
  `abs_j2Crit_sub_reported_lt`, `selected_couplings_straddle_crit`,
  `wegner_kramers_wannier_duality`, `trivialSector_kramers_wannier_duality`,
  `card_wegnerFlatOrbits_dim4`, `card_flatLinkOrbits_dim4`, `card_flatLinkOrbits_in_sector_dim4`.

## Formalization Notes

- In `main.tex:339`, Lundow–Markström's 4D Ising critical coupling $0.1496947(5)$ is quoted with
  an omitted digit `9` as $0.149647(5)$; substituting $0.149647(5)$ into Eq. (2.30) yields
  $J_2 \in (0.95343, 0.95347)$, outside Eq. (2.31)'s $0.953294(1)$ (disproved in
  `Counterexamples.lean`), whereas restoring $0.1496947$ yields $|J_2^{\mathrm{crit}} - 0.953294|
  < 10^{-6}$ (`abs_j2Crit_sub_reported_lt`).
-/

@[expose] public section

namespace Papers.arxiv_2105_05671

/-! ### 1. Critical Couplings and Kramers–Wannier Duality Calculus -/

/-- Degree-10 Taylor polynomial of `Real.exp` used for certified rational coupling bounds. -/
noncomputable def expPoly11 (x : ℝ) : ℝ :=
  1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 +
    x ^ 7 / 5040 + x ^ 8 / 40320 + x ^ 9 / 362880 + x ^ 10 / 3628800

theorem expPoly11_def (x : ℝ) :
    expPoly11 x =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 +
        x ^ 7 / 5040 + x ^ 8 / 40320 + x ^ 9 / 362880 + x ^ 10 / 3628800 := rfl

private lemma sum_range_11_eq_expPoly11 (x : ℝ) :
    (∑ m ∈ Finset.range 11, x ^ m / (m.factorial : ℝ)) = expPoly11 x := by
  rw [show (11 : ℕ) = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 from rfl]
  repeat rw [Finset.sum_range_succ]
  simp only [Finset.range_zero, Finset.sum_empty, Nat.factorial]
  unfold expPoly11
  norm_num

/-- Certified degree-10 Taylor enclosure of `Real.exp x` on $[0, 1]$. -/
theorem exp_bounds_11 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    expPoly11 x - x ^ 11 / 36590400 ≤ Real.exp x ∧
      Real.exp x ≤ expPoly11 x + x ^ 11 / 36590400 := by
  have habs : |x| = x := abs_of_nonneg hx0
  have hx_le : |x| ≤ 1 := by rwa [habs]
  have hb := Real.exp_bound hx_le (by decide : 0 < 11)
  rw [habs, sum_range_11_eq_expPoly11] at hb
  have herr : x ^ 11 * ((Nat.succ 11 : ℝ) / ((Nat.factorial 11 : ℝ) * ((11 : ℕ) : ℝ))) =
      x ^ 11 / 36590400 := by
    norm_num [Nat.factorial]
    ring
  rw [herr] at hb
  have hpair := abs_sub_le_iff.mp hb
  exact ⟨by linarith [hpair.2], by linarith [hpair.1]⟩

/-- Critical coupling $J_1^{\mathrm{crit}} = \frac{1}{2}\mathrm{arsinh}(1)$ of the 4D Wegner
$\mathbb{Z}_2$ gauge sector (`main.tex:323`). -/
noncomputable def j1Crit : ℝ :=
  Real.arsinh 1 / 2

@[simp]
theorem sinh_two_mul_j1Crit : Real.sinh (2 * j1Crit) = 1 := by
  unfold j1Crit
  rw [mul_div_cancel₀ _ (by norm_num), Real.sinh_arsinh]

theorem j1Crit_pos : 0 < j1Crit := by
  unfold j1Crit
  have h : 0 < Real.arsinh 1 := Real.arsinh_pos_iff.mpr one_pos
  linarith

theorem j1Crit_eq_log : j1Crit = Real.log (1 + Real.sqrt 2) / 2 := by
  unfold j1Crit Real.arsinh
  norm_num

private lemma sinh_sub_one_eq (x : ℝ) :
    Real.sinh x - 1 = ((Real.exp x - 1) ^ 2 - 2) / (2 * Real.exp x) := by
  have hexp : Real.exp x ≠ 0 := ne_of_gt (Real.exp_pos x)
  rw [Real.sinh_eq, Real.exp_neg]
  field_simp [hexp]
  ring

/-- Certified numerical enclosure $|J_1^{\mathrm{crit}} - 0.441| < 0.001$ (`main.tex:323`). -/
theorem abs_j1Crit_sub_approx_lt : |j1Crit - 0.441| < 0.001 := by
  rw [abs_sub_lt_iff]
  have hlo : (0.440 : ℝ) < j1Crit := by
    have hexp_hi : Real.exp 0.880 < 2.411 := by
      have hb := (exp_bounds_11 (x := 0.880) (by norm_num) (by norm_num)).2
      unfold expPoly11 at hb
      linarith [show (1 : ℝ) + 0.880 + 0.880 ^ 2 / 2 + 0.880 ^ 3 / 6 + 0.880 ^ 4 / 24 +
        0.880 ^ 5 / 120 + 0.880 ^ 6 / 720 + 0.880 ^ 7 / 5040 + 0.880 ^ 8 / 40320 +
        0.880 ^ 9 / 362880 + 0.880 ^ 10 / 3628800 + 0.880 ^ 11 / 36590400 < 2.411 by norm_num]
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp 0.880 := Real.one_le_exp (by norm_num)
    have hsq : (Real.exp 0.880 - 1) ^ 2 < 2 := by nlinarith
    have hsinh_lt : Real.sinh 0.880 < Real.sinh (2 * j1Crit) := by
      rw [sinh_two_mul_j1Crit]
      have hdiv : ((Real.exp 0.880 - 1) ^ 2 - 2) / (2 * Real.exp 0.880) < 0 :=
        div_neg_of_neg_of_pos (by linarith) (by positivity)
      linarith [sinh_sub_one_eq 0.880]
    have hlt := Real.sinh_lt_sinh.mp hsinh_lt
    linarith
  have hhi : j1Crit < 0.442 := by
    have hexp_lo : (2.420 : ℝ) < Real.exp 0.884 := by
      have hb := (exp_bounds_11 (x := 0.884) (by norm_num) (by norm_num)).1
      unfold expPoly11 at hb
      linarith [show (2.420 : ℝ) < 1 + 0.884 + 0.884 ^ 2 / 2 + 0.884 ^ 3 / 6 + 0.884 ^ 4 / 24 +
        0.884 ^ 5 / 120 + 0.884 ^ 6 / 720 + 0.884 ^ 7 / 5040 + 0.884 ^ 8 / 40320 +
        0.884 ^ 9 / 362880 + 0.884 ^ 10 / 3628800 - 0.884 ^ 11 / 36590400 by norm_num]
    have hsq : (2 : ℝ) < (Real.exp 0.884 - 1) ^ 2 := by nlinarith
    have hsinh_gt : Real.sinh (2 * j1Crit) < Real.sinh 0.884 := by
      rw [sinh_two_mul_j1Crit]
      have hdiv : 0 < ((Real.exp 0.884 - 1) ^ 2 - 2) / (2 * Real.exp 0.884) :=
        div_pos (by linarith) (by positivity)
      linarith [sinh_sub_one_eq 0.884]
    have hlt := Real.sinh_lt_sinh.mp hsinh_gt
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Kramers–Wannier duality relation $\sinh(2 J) \sinh(2 J') = 1$ (`main.tex:336`). -/
def IsKramersWannierDual (J J' : ℝ) : Prop :=
  Real.sinh (2 * J) * Real.sinh (2 * J') = 1

theorem isKramersWannierDual_iff (J J' : ℝ) :
    IsKramersWannierDual J J' ↔ Real.sinh (2 * J) * Real.sinh (2 * J') = 1 := Iff.rfl

/-- Kramers–Wannier dual coupling map $J \mapsto \frac{1}{2}\mathrm{arsinh}(\sinh(2J)^{-1})$. -/
noncomputable def dualCoupling (J : ℝ) : ℝ :=
  Real.arsinh ((Real.sinh (2 * J))⁻¹) / 2

theorem isKramersWannierDual_symm {J J' : ℝ} (h : IsKramersWannierDual J J') :
    IsKramersWannierDual J' J := by
  unfold IsKramersWannierDual at h ⊢
  linarith [mul_comm (Real.sinh (2 * J)) (Real.sinh (2 * J'))]

theorem dualCoupling_pos {J : ℝ} (hJ : 0 < J) : 0 < dualCoupling J := by
  unfold dualCoupling
  have hsinh : 0 < Real.sinh (2 * J) := Real.sinh_pos_iff.mpr (by linarith)
  have hinv : 0 < (Real.sinh (2 * J))⁻¹ := inv_pos.mpr hsinh
  have hars : 0 < Real.arsinh ((Real.sinh (2 * J))⁻¹) := Real.arsinh_pos_iff.mpr hinv
  linarith

theorem isKramersWannierDual_dualCoupling {J : ℝ} (hJ : 0 < J) :
    IsKramersWannierDual J (dualCoupling J) := by
  unfold IsKramersWannierDual dualCoupling
  have hsinh : Real.sinh (2 * J) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr (by linarith))
  rw [mul_div_cancel₀ _ (by norm_num), Real.sinh_arsinh, mul_inv_cancel₀ hsinh]

@[simp]
theorem dualCoupling_involutive (J : ℝ) :
    dualCoupling (dualCoupling J) = J := by
  unfold dualCoupling
  rw [mul_div_cancel₀ _ (by norm_num), Real.sinh_arsinh, inv_inv, Real.arsinh_sinh]
  ring

@[simp]
theorem dualCoupling_j1Crit : dualCoupling j1Crit = j1Crit := by
  unfold dualCoupling
  rw [sinh_two_mul_j1Crit, inv_one]
  rfl

theorem dualCoupling_strictAntiOn : StrictAntiOn dualCoupling (Set.Ioi 0) := by
  intro J₁ hJ₁ J₂ hJ₂ hlt
  simp only [Set.mem_Ioi] at hJ₁ hJ₂
  unfold dualCoupling
  have hs1 : 0 < Real.sinh (2 * J₁) := Real.sinh_pos_iff.mpr (by linarith)
  have hs_lt : Real.sinh (2 * J₁) < Real.sinh (2 * J₂) := Real.sinh_lt_sinh.mpr (by linarith)
  have hinv_lt : (Real.sinh (2 * J₂))⁻¹ < (Real.sinh (2 * J₁))⁻¹ :=
    inv_strictAnti₀ hs1 hs_lt
  have hars_lt : Real.arsinh ((Real.sinh (2 * J₂))⁻¹) <
      Real.arsinh ((Real.sinh (2 * J₁))⁻¹) := Real.arsinh_lt_arsinh.mpr hinv_lt
  linarith

/-- Exact algebraic factorization of $\sinh(2 J_1)\sinh(2 J_2) - 1$ in terms of
$u = e^{2 J_1}$ and $v = (e^{J_2})^2$. -/
theorem sinh_mul_sinh_sub_one_eq (J₁ J₂ : ℝ) :
    let u := Real.exp (2 * J₁)
    let v := (Real.exp J₂) ^ 2
    Real.sinh (2 * J₁) * Real.sinh (2 * J₂) - 1 =
      (((u - 1) * (v - 1) - 2) * ((u + 1) * v + (u - 1))) / (4 * u * v) := by
  intro u v
  have hv_eq : Real.exp (2 * J₂) = v := by
    simp only [v, sq, ← Real.exp_add, two_mul]
  have hu_ne : u ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hv_ne : v ≠ 0 := pow_ne_zero 2 (ne_of_gt (Real.exp_pos _))
  rw [Real.sinh_eq, Real.sinh_eq, Real.exp_neg, Real.exp_neg, hv_eq]
  change (u - u⁻¹) / 2 * ((v - v⁻¹) / 2) - 1 =
    (((u - 1) * (v - 1) - 2) * ((u + 1) * v + (u - 1))) / (4 * u * v)
  field_simp [hu_ne, hv_ne]
  ring

/-- Equivalent character-expansion form of Kramers–Wannier duality: for $J, J' > 0$,
$\sinh(2J)\sinh(2J') = 1 \iff \tanh J = e^{-2 J'}$. -/
theorem isKramersWannierDual_iff_tanh_eq_exp {J J' : ℝ} (hJ : 0 < J) (hJ' : 0 < J') :
    IsKramersWannierDual J J' ↔ Real.tanh J = Real.exp (-2 * J') := by
  let u := Real.exp (2 * J)
  let v := (Real.exp J') ^ 2
  have hu1 : 1 < u := Real.one_lt_exp_iff.mpr (by linarith)
  have hv1 : 1 < v := by
    have he : 1 < Real.exp J' := Real.one_lt_exp_iff.mpr hJ'
    nlinarith
  have hpos_fac : 0 < (u + 1) * v + (u - 1) := by nlinarith
  have hpos_den : 0 < 4 * u * v := by positivity
  have hkw : IsKramersWannierDual J J' ↔ (u - 1) * (v - 1) - 2 = 0 := by
    unfold IsKramersWannierDual
    rw [← sub_eq_zero, sinh_mul_sinh_sub_one_eq J J',
      div_eq_zero_iff, mul_eq_zero]
    constructor
    · rintro ((h | h) | h)
      · exact h
      · linarith
      · linarith
    · intro h
      exact Or.inl (Or.inl h)
  have htanh : Real.tanh J = (u - 1) / (u + 1) := by
    have heJ : Real.exp J ≠ 0 := ne_of_gt (Real.exp_pos J)
    have hu_eq : u = Real.exp J * Real.exp J := by
      simp only [u, two_mul, Real.exp_add]
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, hu_eq]
    field_simp [heJ, ne_of_gt (show 0 < Real.exp J * Real.exp J + 1 by positivity),
      ne_of_gt (show 0 < Real.exp J + (Real.exp J)⁻¹ by positivity)]
  have hexp' : Real.exp (-2 * J') = v⁻¹ := by
    have hv_eq : v = Real.exp (2 * J') := by
      simp only [v, sq, ← Real.exp_add, two_mul]
    rw [hv_eq, ← Real.exp_neg, neg_mul]
  rw [hkw, htanh, hexp']
  have hu_plus : u + 1 ≠ 0 := by linarith
  have hv_ne : v ≠ 0 := by linarith
  constructor
  · intro h
    rw [div_eq_iff hu_plus]
    field_simp [hv_ne]
    linarith
  · intro h
    rw [div_eq_iff hu_plus] at h
    have hmul := congrArg (· * v) h
    have hcancel : v⁻¹ * (u + 1) * v = u + 1 := by
      field_simp [hv_ne]
    rw [hcancel] at hmul
    linarith

/-- Lundow–Markström's 4D Ising critical coupling $0.1496947$ (`main.tex:339`, restoring the
omitted digit `9` from `0.149647`). -/
def jIsingCritCorrected : ℝ :=
  0.1496947

/-- Critical coupling $J_2^{\mathrm{crit}}$ dual to `jIsingCritCorrected` (`main.tex:340`). -/
noncomputable def j2Crit : ℝ :=
  dualCoupling jIsingCritCorrected

/-- Certified numerical verification $|J_2^{\mathrm{crit}} - 0.953294| < 10^{-6}$ (`main.tex:340`,
Eq. (2.31)). -/
theorem abs_j2Crit_sub_reported_lt : |j2Crit - 0.953294| < 0.000001 := by
  rw [abs_sub_lt_iff]
  have hJi_pos : 0 < jIsingCritCorrected := by norm_num [jIsingCritCorrected]
  have hdual := isKramersWannierDual_dualCoupling hJi_pos
  unfold IsKramersWannierDual at hdual
  change Real.sinh (2 * jIsingCritCorrected) * Real.sinh (2 * j2Crit) = 1 at hdual
  have hsinh_Ji_pos : 0 < Real.sinh (2 * jIsingCritCorrected) :=
    Real.sinh_pos_iff.mpr (by norm_num [jIsingCritCorrected])
  have hu_bounds :
      (1.349034835 : ℝ) < Real.exp (2 * jIsingCritCorrected) ∧
        Real.exp (2 * jIsingCritCorrected) < 1.349034836 := by
    have h2 : 2 * jIsingCritCorrected = 0.2993894 := by norm_num [jIsingCritCorrected]
    rw [h2]
    have hb := exp_bounds_11 (x := 0.2993894) (by norm_num) (by norm_num)
    unfold expPoly11 at hb
    constructor
    · linarith [hb.1, show (1.349034835 : ℝ) < 1 + 0.2993894 + 0.2993894 ^ 2 / 2 +
        0.2993894 ^ 3 / 6 + 0.2993894 ^ 4 / 24 + 0.2993894 ^ 5 / 120 + 0.2993894 ^ 6 / 720 +
        0.2993894 ^ 7 / 5040 + 0.2993894 ^ 8 / 40320 + 0.2993894 ^ 9 / 362880 +
        0.2993894 ^ 10 / 3628800 - 0.2993894 ^ 11 / 36590400 by norm_num]
    · linarith [hb.2, show (1 : ℝ) + 0.2993894 + 0.2993894 ^ 2 / 2 + 0.2993894 ^ 3 / 6 +
        0.2993894 ^ 4 / 24 + 0.2993894 ^ 5 / 120 + 0.2993894 ^ 6 / 720 + 0.2993894 ^ 7 / 5040 +
        0.2993894 ^ 8 / 40320 + 0.2993894 ^ 9 / 362880 + 0.2993894 ^ 10 / 3628800 +
        0.2993894 ^ 11 / 36590400 < 1.349034836 by norm_num]
  have hlo : (0.953293 : ℝ) < j2Crit := by
    have hw_hi : Real.exp 0.953293 < 2.5942385 := by
      have hb := (exp_bounds_11 (x := 0.953293) (by norm_num) (by norm_num)).2
      unfold expPoly11 at hb
      linarith [show (1 : ℝ) + 0.953293 + 0.953293 ^ 2 / 2 + 0.953293 ^ 3 / 6 +
        0.953293 ^ 4 / 24 + 0.953293 ^ 5 / 120 + 0.953293 ^ 6 / 720 + 0.953293 ^ 7 / 5040 +
        0.953293 ^ 8 / 40320 + 0.953293 ^ 9 / 362880 + 0.953293 ^ 10 / 3628800 +
        0.953293 ^ 11 / 36590400 < 2.5942385 by norm_num]
    have hw_ge1 : (1 : ℝ) ≤ Real.exp 0.953293 := Real.one_le_exp (by norm_num)
    have hprod_lt :
        (Real.exp (2 * jIsingCritCorrected) - 1) * ((Real.exp 0.953293) ^ 2 - 1) - 2 < 0 := by
      have hnum : (1.349034836 - 1 : ℝ) * (2.5942385 ^ 2 - 1) - 2 < 0 := by norm_num
      nlinarith [hu_bounds.1, hu_bounds.2]
    have hfac := sinh_mul_sinh_sub_one_eq jIsingCritCorrected 0.953293
    dsimp only at hfac
    have hpos_fac : 0 < (Real.exp (2 * jIsingCritCorrected) + 1) * (Real.exp 0.953293) ^ 2 +
        (Real.exp (2 * jIsingCritCorrected) - 1) := by nlinarith [hu_bounds.1, hw_ge1]
    have hpos_den :
        0 < 4 * Real.exp (2 * jIsingCritCorrected) * (Real.exp 0.953293) ^ 2 := by positivity
    have hlt_one : Real.sinh (2 * jIsingCritCorrected) * Real.sinh (2 * 0.953293) <
        Real.sinh (2 * jIsingCritCorrected) * Real.sinh (2 * j2Crit) := by
      rw [hdual]
      have hneg : (((Real.exp (2 * jIsingCritCorrected) - 1) * ((Real.exp 0.953293) ^ 2 - 1) - 2) *
          ((Real.exp (2 * jIsingCritCorrected) + 1) * (Real.exp 0.953293) ^ 2 +
            (Real.exp (2 * jIsingCritCorrected) - 1))) /
          (4 * Real.exp (2 * jIsingCritCorrected) * (Real.exp 0.953293) ^ 2) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hprod_lt hpos_fac) hpos_den
      linarith [hfac]
    have hs_lt : Real.sinh (2 * 0.953293) < Real.sinh (2 * j2Crit) :=
      lt_of_mul_lt_mul_left hlt_one (le_of_lt hsinh_Ji_pos)
    linarith [Real.sinh_lt_sinh.mp hs_lt]
  have hhi : j2Crit < 0.953295 := by
    have hw_lo : (2.5942435 : ℝ) < Real.exp 0.953295 := by
      have hb := (exp_bounds_11 (x := 0.953295) (by norm_num) (by norm_num)).1
      unfold expPoly11 at hb
      linarith [show (2.5942435 : ℝ) < 1 + 0.953295 + 0.953295 ^ 2 / 2 + 0.953295 ^ 3 / 6 +
        0.953295 ^ 4 / 24 + 0.953295 ^ 5 / 120 + 0.953295 ^ 6 / 720 + 0.953295 ^ 7 / 5040 +
        0.953295 ^ 8 / 40320 + 0.953295 ^ 9 / 362880 + 0.953295 ^ 10 / 3628800 -
        0.953295 ^ 11 / 36590400 by norm_num]
    have hprod_gt :
        0 < (Real.exp (2 * jIsingCritCorrected) - 1) * ((Real.exp 0.953295) ^ 2 - 1) - 2 := by
      have hnum : (0 : ℝ) < (1.349034835 - 1) * (2.5942435 ^ 2 - 1) - 2 := by norm_num
      nlinarith [hu_bounds.1]
    have hfac := sinh_mul_sinh_sub_one_eq jIsingCritCorrected 0.953295
    dsimp only at hfac
    have hpos_fac : 0 < (Real.exp (2 * jIsingCritCorrected) + 1) * (Real.exp 0.953295) ^ 2 +
        (Real.exp (2 * jIsingCritCorrected) - 1) := by nlinarith [hu_bounds.1, hw_lo]
    have hpos_den :
        0 < 4 * Real.exp (2 * jIsingCritCorrected) * (Real.exp 0.953295) ^ 2 := by positivity
    have hgt_one : Real.sinh (2 * jIsingCritCorrected) * Real.sinh (2 * j2Crit) <
        Real.sinh (2 * jIsingCritCorrected) * Real.sinh (2 * 0.953295) := by
      rw [hdual]
      have hpos :
          0 < (((Real.exp (2 * jIsingCritCorrected) - 1) * ((Real.exp 0.953295) ^ 2 - 1) - 2) *
            ((Real.exp (2 * jIsingCritCorrected) + 1) * (Real.exp 0.953295) ^ 2 +
              (Real.exp (2 * jIsingCritCorrected) - 1))) /
            (4 * Real.exp (2 * jIsingCritCorrected) * (Real.exp 0.953295) ^ 2) :=
        div_pos (mul_pos hprod_gt hpos_fac) hpos_den
      linarith [hfac]
    have hs_lt : Real.sinh (2 * j2Crit) < Real.sinh (2 * 0.953295) :=
      lt_of_mul_lt_mul_left hgt_one (le_of_lt hsinh_Ji_pos)
    linarith [Real.sinh_lt_sinh.mp hs_lt]
  exact ⟨by linarith, by linarith⟩

/-- The four representative coupling pairs $(J_1, J_2) \in \{0.43, 0.46\} \times \{0.10, 1.10\}$
selected for the Monte Carlo study strictly straddle $(J_1^{\mathrm{crit}}, J_2^{\mathrm{crit}})$
(`main.tex:424-427`, Eqs. (3.5)–(3.6)). -/
theorem selected_couplings_straddle_crit :
    (0.43 : ℝ) < j1Crit ∧ j1Crit < 0.46 ∧ (0.10 : ℝ) < j2Crit ∧ j2Crit < 1.10 := by
  have h1 := abs_sub_lt_iff.mp abs_j1Crit_sub_approx_lt
  have h2 := abs_sub_lt_iff.mp abs_j2Crit_sub_reported_lt
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### 2. Exact Finite-Torus $\mathbb{Z}_2$ Kramers–Wannier Dualities (`main.tex:326, 334`) -/

/-- Character sign $(-1)^z \in \{+1, -1\} \subset \mathbb{R}$ for $z \in \mathbb{Z}_2$. -/
def z2Sign (z : ZMod 2) : ℝ :=
  if z = 0 then 1 else -1

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z
  decide

@[simp]
theorem z2Sign_zero : z2Sign 0 = 1 := rfl

@[simp]
theorem z2Sign_one : z2Sign 1 = -1 := rfl

theorem z2Sign_add (x y : ZMod 2) : z2Sign (x + y) = z2Sign x * z2Sign y := by
  rcases zmod2_cases x with rfl | rfl
  · simp
  · rcases zmod2_cases y with rfl | rfl
    · simp
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11]
      norm_num [z2Sign]

theorem z2Sign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    z2Sign (∑ i ∈ s, f i) = ∏ i ∈ s, z2Sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, z2Sign_add, Finset.prod_insert ha, ih]

/-- $\mathbb{Z}_2$-linear coboundary operator induced by an incidence matrix $M$. -/
def z2Coboundary {α β : Type*} [Fintype α] (M : β → α → ZMod 2) (σ : α → ZMod 2) (b : β) :
    ZMod 2 :=
  ∑ a : α, M b a * σ a

/-- Adjoint $\mathbb{Z}_2$-linear codifferential operator induced by $M$. -/
def z2Codiff {α β : Type*} [Fintype β] (M : β → α → ZMod 2) (κ : β → ZMod 2) (a : α) : ZMod 2 :=
  ∑ b : β, M b a * κ b

private lemma exp_z2Sign_eq_cosh_sum (J : ℝ) (s : ZMod 2) :
    Real.exp (J * z2Sign s) =
      Real.cosh J * ∑ k : ZMod 2, (Real.tanh J) ^ k.val * z2Sign (k * s) := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rw [huniv, Finset.sum_pair h01]
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  simp only [hv0, hv1, pow_zero, pow_one, zero_mul, one_mul, z2Sign_zero, mul_one, mul_add]
  have htanh : Real.cosh J * Real.tanh J = Real.sinh J := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact mul_div_cancel₀ _ (ne_of_gt (Real.cosh_pos J))
  rcases zmod2_cases s with rfl | rfl
  · rw [z2Sign_zero, mul_one]
    linarith [htanh, Real.cosh_add_sinh J]
  · rw [z2Sign_one, mul_neg, mul_one]
    have hsub : Real.exp (-J) = Real.cosh J - Real.sinh J := by
      rw [Real.cosh_eq, Real.sinh_eq]
      ring
    linarith [htanh, hsub]

private lemma sum_z2Sign_orthogonality {α : Type*} [Fintype α] [DecidableEq α]
    (ω : α → ZMod 2) :
    (∑ σ : α → ZMod 2, z2Sign (∑ a : α, σ a * ω a)) =
      if ω = 0 then (2 ^ Fintype.card α : ℝ) else 0 := by
  simp only [z2Sign_sum]
  rw [← Fintype.prod_sum (fun i c ↦ z2Sign (c * ω i))]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  by_cases hω : ω = 0
  · subst hω
    simp only [ite_true, Pi.zero_apply, mul_zero, z2Sign_zero]
    rw [Finset.prod_const, Finset.card_univ]
    have hcard2 : (∑ _x : ZMod 2, (1 : ℝ)) = 2 := by
      rw [huniv, Finset.sum_pair h01]
      norm_num
    rw [hcard2]
  · simp only [hω, ite_false]
    have hex : ∃ a₀ : α, ω a₀ ≠ 0 := by
      by_contra hall
      exact hω (funext fun a ↦ Decidable.byContradiction fun hne ↦ hall ⟨a, hne⟩)
    rcases hex with ⟨a₀, ha₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ a₀) ?_
    rcases zmod2_cases (ω a₀) with h0 | h1
    · exact absurd h0 ha₀
    · rw [h1, huniv, Finset.sum_pair h01]
      norm_num

/-- General finite-lattice $\mathbb{Z}_2$ Kramers–Wannier character-expansion duality theorem:
relates the primal Boltzmann sum at coupling $J$ over $\alpha \to \mathbb{Z}_2$ to the dual
Boltzmann sum at dual coupling $J'$ over the codifferential kernel
$\{\kappa : \beta \to \mathbb{Z}_2 \mid \mathrm{z2Codiff}\ M\ \kappa = 0\}$. -/
theorem z2_kramers_wannier_duality {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : β → α → ZMod 2) {J J' : ℝ} (hJ : 0 < J) (hJ' : 0 < J')
    (hkw : IsKramersWannierDual J J') :
    (∑ σ : α → ZMod 2, Real.exp (J * ∑ b : β, z2Sign (z2Coboundary M σ b))) =
      (2 ^ Fintype.card α : ℝ) * (Real.cosh J) ^ Fintype.card β *
        Real.exp (-(Fintype.card β : ℝ) * J') *
        ∑ κ ∈ Finset.univ.filter (fun κ : β → ZMod 2 ↦ z2Codiff M κ = 0),
          Real.exp (J' * ∑ b : β, z2Sign (κ b)) := by
  have htanh := (isKramersWannierDual_iff_tanh_eq_exp hJ hJ').mp hkw
  have hstep1 : ∀ σ : α → ZMod 2,
      Real.exp (J * ∑ b : β, z2Sign (z2Coboundary M σ b)) =
        (Real.cosh J) ^ Fintype.card β *
          ∑ κ : β → ZMod 2,
            (∏ b : β, (Real.tanh J) ^ (κ b).val) *
              z2Sign (∑ a : α, σ a * z2Codiff M κ a) := by
    intro σ
    rw [Finset.mul_sum, Real.exp_sum]
    have hprod :
        (∏ b : β, Real.exp (J * z2Sign (z2Coboundary M σ b))) =
          (Real.cosh J) ^ Fintype.card β *
            ∏ b : β, ∑ k : ZMod 2, (Real.tanh J) ^ k.val * z2Sign (k * z2Coboundary M σ b) := by
      simp only [exp_z2Sign_eq_cosh_sum, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ]
    rw [hprod]
    congr 1
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [Finset.prod_mul_distrib, ← z2Sign_sum]
    congr 2
    unfold z2Coboundary z2Codiff
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  simp only [hstep1, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner :
      (∑ x : β → ZMod 2, ∑ y : α → ZMod 2,
        (∏ b : β, (Real.tanh J) ^ (x b).val) * z2Sign (∑ a : α, y a * z2Codiff M x a)) =
      (2 ^ Fintype.card α : ℝ) *
        Real.exp (-(Fintype.card β : ℝ) * J') *
        ∑ κ ∈ Finset.univ.filter (fun κ : β → ZMod 2 ↦ z2Codiff M κ = 0),
          Real.exp (J' * ∑ b : β, z2Sign (κ b)) := by
    have horth : ∀ κ : β → ZMod 2,
        (∑ y : α → ZMod 2,
          (∏ b : β, (Real.tanh J) ^ (κ b).val) * z2Sign (∑ a : α, y a * z2Codiff M κ a)) =
        if z2Codiff M κ = 0 then
          (2 ^ Fintype.card α : ℝ) * (∏ b : β, (Real.tanh J) ^ (κ b).val)
        else 0 := by
      intro κ
      rw [← Finset.mul_sum, sum_z2Sign_orthogonality]
      split_ifs
      · ring
      · ring
    simp only [horth]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    rw [show (2 ^ Fintype.card α : ℝ) * Real.exp (-(Fintype.card β : ℝ) * J') *
        (∑ κ ∈ Finset.univ.filter (fun κ : β → ZMod 2 ↦ z2Codiff M κ = 0),
          Real.exp (J' * ∑ b : β, z2Sign (κ b))) =
      (2 ^ Fintype.card α : ℝ) *
        (Real.exp (-(Fintype.card β : ℝ) * J') *
          ∑ κ ∈ Finset.univ.filter (fun κ : β → ZMod 2 ↦ z2Codiff M κ = 0),
            Real.exp (J' * ∑ b : β, z2Sign (κ b))) by ring]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    have hwt : ∀ b : β,
        (Real.tanh J) ^ (κ b).val = Real.exp (-J' + J' * z2Sign (κ b)) := by
      intro b
      rw [htanh]
      rcases zmod2_cases (κ b) with h0 | h1
      · rw [h0]
        have hv0 : (0 : ZMod 2).val = 0 := rfl
        rw [hv0, pow_zero, z2Sign_zero]
        norm_num
      · rw [h1]
        have hv1 : (1 : ZMod 2).val = 1 := rfl
        rw [hv1, pow_one, z2Sign_one]
        congr 1
        ring
    simp only [hwt, ← Real.exp_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum]
    rw [Real.exp_add]
    congr 2
    ring
  rw [hinner]
  ring

/-- Wegner link-to-plaquette $\mathbb{Z}_2$ incidence matrix on `TorusSite D L`. -/
def wegnerIncidence {D : ℕ} {L : Fin D → ℕ}
    (px : OrientedPair D × TorusSite D L) (μy : Fin D × TorusSite D L) : ZMod 2 :=
  (if μy = (px.1.1.1, px.2) then 1 else 0) +
    (if μy = (px.1.1.2, px.2 + unitVec L px.1.1.1) then 1 else 0) +
    (if μy = (px.1.1.1, px.2 + unitVec L px.1.1.2) then 1 else 0) +
    (if μy = (px.1.1.2, px.2) then 1 else 0)

private lemma decide_ite_one_zero_zmod2 (u : Bool) :
    decide ((if u then (1 : ZMod 2) else 0) = 1) = u := by
  revert u
  decide

private lemma ite_decide_eq_one_zmod2 (s : ZMod 2) :
    (if decide (s = 1) then (1 : ZMod 2) else 0) = s := by
  revert s
  decide

private lemma evenSign_wegner_plaq_eq_z2Sign (u₁ u₂ u₃ u₄ : Bool) :
    evenSign ((if u₁ then (2 : ZMod 4) else 0) + (if u₂ then 2 else 0) -
      (if u₃ then 2 else 0) - (if u₄ then 2 else 0)) =
    z2Sign ((if u₁ then (1 : ZMod 2) else 0) + (if u₂ then 1 else 0) +
      (if u₃ then 1 else 0) + (if u₄ then 1 else 0)) := by
  have hev : ∀ u : Bool, (if u then (2 : ZMod 4) else 0) =
      2 * (((if u then (1 : ZMod 2) else 0).val : ZMod 4)) := by
    decide
  have h1 : ∀ z : ZMod 2, evenSign (2 * ((z.val : ZMod 4))) = z2Sign z := by
    intro z
    rcases zmod2_cases z with rfl | rfl
    · have hv0 : ((0 : ZMod 2).val : ZMod 4) = 0 := rfl
      rw [hv0, mul_zero, evenSign_zero, z2Sign_zero]
    · have hv1 : (2 : ZMod 4) * ((1 : ZMod 2).val : ZMod 4) = 2 := rfl
      rw [hv1, evenSign_two, z2Sign_one]
  have hneg2 : ∀ z : ZMod 2, -(2 * (z.val : ZMod 4)) = 2 * (z.val : ZMod 4) := by
    decide
  have hval_add : ∀ a b : ZMod 2,
      2 * (((a + b).val : ZMod 4)) = 2 * (a.val : ZMod 4) + 2 * (b.val : ZMod 4) := by
    decide
  rw [hev u₁, hev u₂, hev u₃, hev u₄, ← h1]
  congr 1
  simp only [sub_eq_add_neg, hneg2, hval_add]

/-- Exact finite-torus Kramers–Wannier duality for Wegner's $\mathbb{Z}_2$ gauge model
(`main.tex:326`, Footnote 1): relates `wegnerPartitionFn J₁` to the dual partition sum over
codifferential-closed $\mathbb{Z}_2$ 2-forms at dual coupling $J_1'$. -/
theorem wegner_kramers_wannier_duality {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    {J₁ J₁' : ℝ} (hJ₁ : 0 < J₁) (hJ₁' : 0 < J₁') (hkw : IsKramersWannierDual J₁ J₁') :
    let NL := D * Fintype.card (TorusSite D L)
    let NF := Fintype.card (OrientedPair D) * Fintype.card (TorusSite D L)
    (wegnerPartitionFn (D := D) (L := L) J₁).re =
      (2 ^ NL : ℝ) * (Real.cosh J₁) ^ NF * Real.exp (-(NF : ℝ) * J₁') *
        ∑ κ ∈ Finset.univ.filter
            (fun κ : OrientedPair D × TorusSite D L → ZMod 2 ↦ z2Codiff wegnerIncidence κ = 0),
          Real.exp (J₁' * ∑ px : OrientedPair D × TorusSite D L, z2Sign (κ px)) := by
  intro NL NF
  have hre : (wegnerPartitionFn (D := D) (L := L) J₁).re =
      ∑ b : WegnerConfig D L, Real.exp (-J₁ * plaquetteAction (wegnerToLink b)) := by
    simp_rw [wegnerPartitionFn_def, wegnerStateSum_def]
    simp only [mul_one, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [hre]
  let equivLink : WegnerConfig D L ≃ (Fin D × TorusSite D L → ZMod 2) :=
    { toFun := fun b e ↦ if b e.1 e.2 then 1 else 0
      invFun := fun σ μ x ↦ decide (σ (μ, x) = 1)
      left_inv := fun b ↦ funext fun μ ↦ funext fun x ↦ decide_ite_one_zero_zmod2 (b μ x)
      right_inv := fun σ ↦ funext fun ⟨μ, x⟩ ↦ ite_decide_eq_one_zmod2 (σ (μ, x)) }
  rw [Fintype.sum_equiv equivLink _ (fun σ ↦
    Real.exp (J₁ * ∑ px : OrientedPair D × TorusSite D L,
      z2Sign (z2Coboundary wegnerIncidence σ px)))]
  · have hkw_gen := z2_kramers_wannier_duality (wegnerIncidence (D := D) (L := L)) hJ₁ hJ₁' hkw
    have hcα : Fintype.card (Fin D × TorusSite D L) = NL := by
      simp [NL, Fintype.card_prod]
    have hcβ : Fintype.card (OrientedPair D × TorusSite D L) = NF := by
      simp [NF, Fintype.card_prod]
    rw [hcα, hcβ] at hkw_gen
    exact hkw_gen
  · intro b
    congr 1
    simp_rw [plaquetteAction_def]
    have hmul : -J₁ * -∑ x : TorusSite D L, ∑ p : OrientedPair D,
        evenSign (plaquette (wegnerToLink b) p x) =
      J₁ * ∑ x : TorusSite D L, ∑ p : OrientedPair D,
        evenSign (plaquette (wegnerToLink b) p x) := by ring
    rw [hmul, Fintype.sum_prod_type_right]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    have hcob : z2Coboundary wegnerIncidence (equivLink b) (p, x) =
        (if b p.1.1 x then 1 else 0) + (if b p.1.2 (x + unitVec L p.1.1) then 1 else 0) +
        (if b p.1.1 (x + unitVec L p.1.2) then 1 else 0) + (if b p.1.2 x then 1 else 0) := by
      unfold z2Coboundary wegnerIncidence
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
    rw [hcob]
    simp_rw [plaquette_def, wegnerToLink_def]
    exact evenSign_wegner_plaq_eq_z2Sign (b p.1.1 x) (b p.1.2 (x + unitVec L p.1.1))
      (b p.1.1 (x + unitVec L p.1.2)) (b p.1.2 x)

/-- Face-to-cube $\mathbb{Z}_2$ incidence matrix for $W_{\mathbf{1}, \mathrm{trivial}}(J_2)$. -/
def cubeIncidence {D : ℕ} {L : Fin D → ℕ}
    (tx : OrientedTriple D × TorusSite D L) (py : OrientedPair D × TorusSite D L) : ZMod 2 :=
  (if py = (tx.1.face12, tx.2) then 1 else 0) +
    (if py = (tx.1.face13, tx.2) then 1 else 0) +
    (if py = (tx.1.face23, tx.2) then 1 else 0) +
    (if py = (tx.1.face12, tx.2 + unitVec L tx.1.1.2.2) then 1 else 0) +
    (if py = (tx.1.face13, tx.2 + unitVec L tx.1.1.2.1) then 1 else 0) +
    (if py = (tx.1.face23, tx.2 + unitVec L tx.1.1.1) then 1 else 0)

private lemma zmod4_two_mul_to_z2Sign (z₁ z₂ z₃ z₄ z₅ z₆ : ZMod 2) :
    evenSign (-((2 : ZMod 4) * (z₁.val : ZMod 4)) + 2 * (z₂.val : ZMod 4) -
      2 * (z₃.val : ZMod 4) + 2 * (z₄.val : ZMod 4) -
      2 * (z₅.val : ZMod 4) + 2 * (z₆.val : ZMod 4)) =
    z2Sign (z₁ + z₂ + z₃ + z₄ + z₅ + z₆) := by
  have h1 : ∀ z : ZMod 2,
      evenSign (2 * ((z.val : ZMod 4))) = z2Sign z := by
    intro z
    rcases zmod2_cases z with rfl | rfl
    · have hv0 : ((0 : ZMod 2).val : ZMod 4) = 0 := rfl
      rw [hv0, mul_zero, evenSign_zero, z2Sign_zero]
    · have hv1 : (2 : ZMod 4) * ((1 : ZMod 2).val : ZMod 4) = 2 := rfl
      rw [hv1, evenSign_two, z2Sign_one]
  have hneg2 : ∀ z : ZMod 2, -(2 * (z.val : ZMod 4)) = 2 * (z.val : ZMod 4) := by
    intro z
    rcases zmod2_cases z with rfl | rfl
    · decide
    · decide
  have hval_add : ∀ a b : ZMod 2,
      2 * (((a + b).val : ZMod 4)) = 2 * (a.val : ZMod 4) + 2 * (b.val : ZMod 4) := by
    intro a b
    rcases zmod2_cases a with rfl | rfl
    · simp
    · rcases zmod2_cases b with rfl | rfl
      · simp
      · decide
  rw [← h1 (z₁ + z₂ + z₃ + z₄ + z₅ + z₆)]
  congr 1
  simp only [sub_eq_add_neg, hneg2, hval_add]

private lemma two_mul_val_ite_eq_self {z : ZMod 4} (hz : 2 * z = 0) :
    2 * (((if z = 2 then (1 : ZMod 2) else 0).val : ZMod 4)) = z := by
  revert z hz
  decide

private lemma ite_two_mul_val_eq_self (s : ZMod 2) :
    (if 2 * (s.val : ZMod 4) = 2 then (1 : ZMod 2) else 0) = s := by
  revert s
  decide

/-- Exact finite-torus Kramers–Wannier duality for $W_{\mathbf{1}, \mathrm{trivial}}(J_2)$
(`main.tex:334`, Footnote 2): relates `realSectorPartitionWeight J₂ trivial` at coupling $J_2$ to
the codifferential-closed 3-cube partition sum (Poincaré-dual on the 4-torus to the 4D Ising model
summed over flat background $\mathbb{Z}_2$ gauge fields) at dual coupling $J_{\mathrm{Ising}}$. -/
theorem trivialSector_kramers_wannier_duality {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    {J₂ J_Ising : ℝ} (hJ₂ : 0 < J₂) (hJI : 0 < J_Ising)
    (hkw : IsKramersWannierDual J₂ J_Ising) :
    let NF := Fintype.card (OrientedPair D) * Fintype.card (TorusSite D L)
    let NC := Fintype.card (OrientedTriple D) * Fintype.card (TorusSite D L)
    realSectorPartitionWeight (L := L) J₂ (fun _ ↦ false) =
      (2 ^ NF : ℝ) * (Real.cosh J₂) ^ NC * Real.exp (-(NC : ℝ) * J_Ising) *
        ∑ κ ∈ Finset.univ.filter
            (fun κ : OrientedTriple D × TorusSite D L → ZMod 2 ↦ z2Codiff cubeIncidence κ = 0),
          Real.exp (J_Ising * ∑ tx : OrientedTriple D × TorusSite D L, z2Sign (κ tx)) := by
  intro NF NC
  simp_rw [realSectorPartitionWeight_def]
  have hcan0 : canonicalSectorLink (L := L) (fun _ ↦ false) = 0 := by
    funext μ x
    simp [canonicalSectorLink_def]
  rw [hcan0]
  let equivFace : { n : FaceField D L // n ∈ compatibleFaceFinset (0 : LinkField D L) } ≃
      (OrientedPair D × TorusSite D L → ZMod 2) :=
    { toFun := fun ⟨n, _⟩ px ↦ if n px.1 px.2 = 2 then 1 else 0
      invFun := fun σ ↦ ⟨fun p x ↦ 2 * ((σ (p, x)).val : ZMod 4), by
        rw [mem_compatibleFaceFinset]
        intro p x
        simp only [plaquette_zero, ← mul_assoc]
        have h4 : (2 : ZMod 4) * 2 = 0 := by decide
        rw [h4, zero_mul]⟩
      left_inv := fun ⟨n, hn⟩ ↦ by
        apply Subtype.ext
        funext p x
        rw [mem_compatibleFaceFinset] at hn
        have hev : 2 * n p x = 0 := by rw [hn p x, plaquette_zero]
        exact two_mul_val_ite_eq_self hev
      right_inv := fun σ ↦ funext fun ⟨p, x⟩ ↦ ite_two_mul_val_eq_self (σ (p, x)) }
  rw [← Finset.sum_coe_sort (compatibleFaceFinset (0 : LinkField D L))]
  rw [Fintype.sum_equiv equivFace _ (fun σ ↦
    Real.exp (J₂ * ∑ tx : OrientedTriple D × TorusSite D L,
      z2Sign (z2Coboundary cubeIncidence σ tx)))]
  · have hkw_gen := z2_kramers_wannier_duality (cubeIncidence (D := D) (L := L)) hJ₂ hJI hkw
    have hcα : Fintype.card (OrientedPair D × TorusSite D L) = NF := by
      simp [NF, Fintype.card_prod]
    have hcβ : Fintype.card (OrientedTriple D × TorusSite D L) = NC := by
      simp [NC, Fintype.card_prod]
    rw [hcα, hcβ] at hkw_gen
    exact hkw_gen
  · rintro ⟨n, hn⟩
    congr 1
    have hn_eq : ∀ p x, n p x = 2 * (((equivFace ⟨n, hn⟩ (p, x)).val : ZMod 4)) := by
      intro p x
      have hl := congrFun (congrFun (congrArg Subtype.val (equivFace.left_inv ⟨n, hn⟩)) p) x
      exact hl.symm
    simp_rw [cubeAction_def]
    have hmul : -J₂ * -∑ x : TorusSite D L, ∑ t : OrientedTriple D,
        evenSign (cubeObservable ⟨0, n⟩ t x) =
      J₂ * ∑ x : TorusSite D L, ∑ t : OrientedTriple D,
        evenSign (cubeObservable ⟨0, n⟩ t x) := by ring
    rw [hmul, Fintype.sum_prod_type_right]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    have hcob : z2Coboundary cubeIncidence (equivFace ⟨n, hn⟩) (t, x) =
        equivFace ⟨n, hn⟩ (t.face12, x) + equivFace ⟨n, hn⟩ (t.face13, x) +
        equivFace ⟨n, hn⟩ (t.face23, x) +
        equivFace ⟨n, hn⟩ (t.face12, x + unitVec L t.1.2.2) +
        equivFace ⟨n, hn⟩ (t.face13, x + unitVec L t.1.2.1) +
        equivFace ⟨n, hn⟩ (t.face23, x + unitVec L t.1.1) := by
      unfold z2Coboundary cubeIncidence
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hcob]
    simp_rw [cubeObservable_def]
    simp only [Pi.zero_apply, zmod4Sign_zero, one_mul, hn_eq]
    exact zmod4_two_mul_to_z2Sign _ _ _ _ _ _

/-! ### 3. Ground-State Gauge Orbits in $D = 4$ (`main.tex:330-332`) -/

private lemma polyakovSum_eq_of_plaquette_eq_zero {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    {m : LinkField D L} (μ : Fin D)
    (hflat : ∀ (p : OrientedPair D) (z : TorusSite D L), plaquette m p z = 0)
    (x y : TorusSite D L) :
    polyakovSum m μ x = polyakovSum m μ y := by
  refine torusSite_eq_of_unitVec_invariant (polyakovSum m μ) (fun ν z ↦ ?_) x y
  rcases lt_trichotomy μ ν with hlt | rfl | hgt
  · have h := polyakovSum_add_unitVec_of_lt m hlt z
    have h0 : (∑ c : ZMod (L μ), plaquette m ⟨(μ, ν), hlt⟩ (withCoord z μ c)) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ hflat _ _
    rw [h0, neg_zero, sub_eq_zero] at h
    exact h
  · exact polyakovSum_add_unitVec_same m μ z
  · have h := polyakovSum_add_unitVec_of_gt m hgt z
    have h0 : (∑ c : ZMod (L μ), plaquette m ⟨(ν, μ), hgt⟩ (withCoord z μ c)) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ hflat _ _
    rw [h0, sub_eq_zero] at h
    exact h

/-- Canonical flat link configuration with prescribed Polyakov sums $w_\mu \in \mathbb{Z}_4$. -/
def canonicalHolonomyLink {D : ℕ} {L : Fin D → ℕ} (w : Fin D → ZMod 4) :
    LinkField D L :=
  fun μ x ↦ if x μ = 0 then w μ else 0

theorem plaquette_canonicalHolonomyLink {D : ℕ} {L : Fin D → ℕ}
    (w : Fin D → ZMod 4) (p : OrientedPair D) (x : TorusSite D L) :
    plaquette (canonicalHolonomyLink w) p x = 0 := by
  have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  simp_rw [plaquette_def]
  unfold canonicalHolonomyLink
  have h1 : (x + unitVec L p.1.1) p.1.2 = x p.1.2 := by simp [hne.symm]
  have h2 : (x + unitVec L p.1.2) p.1.1 = x p.1.1 := by simp [hne]
  rw [h1, h2]
  ring

@[simp]
theorem polyakovSum_canonicalHolonomyLink {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (w : Fin D → ZMod 4) (μ : Fin D) (x : TorusSite D L) :
    polyakovSum (canonicalHolonomyLink w) μ x = w μ := by
  have hinv := polyakovSum_eq_of_plaquette_eq_zero (m := canonicalHolonomyLink w) μ
    (fun p z ↦ plaquette_canonicalHolonomyLink w p z) x 0
  rw [hinv]
  simp_rw [polyakovSum_def]
  let j₀ : Fin (L μ) := ⟨0, NeZero.pos (L μ)⟩
  have hcoord : ∀ j : Fin (L μ),
      ((0 : TorusSite D L) + (j : ℕ) • unitVec L μ) μ = (j.val : ZMod (L μ)) := by
    intro j
    simp
  rw [Finset.sum_eq_single j₀]
  · simp only [canonicalHolonomyLink, hcoord j₀, j₀, Nat.cast_zero, ite_true]
  · intro j _ hjne
    have hnz : ((0 : TorusSite D L) + (j : ℕ) • unitVec L μ) μ ≠ 0 := by
      rw [hcoord j]
      intro hz
      have hv := congrArg ZMod.val hz
      rw [ZMod.val_cast_of_lt j.isLt, ZMod.val_zero] at hv
      exact hjne (Fin.ext hv)
    simp only [canonicalHolonomyLink, hnz, ite_false]
  · intro habs
    exact absurd (Finset.mem_univ j₀) habs

/-- Setoid identifying two flat link fields when they lie in the same `siteGaugeLink` orbit. -/
def flatLinkSetoid (D : ℕ) (L : Fin D → ℕ) :
    Setoid { m : LinkField D L // ∀ p x, plaquette m p x = 0 } where
  r m₁ m₂ := ∃ ξ : TorusSite D L → ZMod 4, siteGaugeLink ξ m₁.1 = m₂.1
  iseqv :=
    { refl := fun m ↦ ⟨0, siteGaugeLink_zero m.1⟩
      symm := fun {m₁ m₂} ⟨ξ, hξ⟩ ↦ ⟨-ξ, by
        rw [← hξ, ← siteGaugeLink_add, add_neg_cancel, siteGaugeLink_zero]⟩
      trans := fun {m₁ m₂ m₃} ⟨ξ₁, h₁⟩ ⟨ξ₂, h₂⟩ ↦
        ⟨ξ₁ + ξ₂, by rw [siteGaugeLink_add, h₁, h₂]⟩ }

/-- Exact classification of $S_1$-minimizing (`plaquette = 0`) $\mathbb{Z}_4$ link configurations
up to site gauge transformations by their Polyakov holonomies `Fin D → ZMod 4`
(`main.tex:330-332`). -/
def flatLinkOrbitEquiv (D : ℕ) (L : Fin D → ℕ) [∀ ν, NeZero (L ν)] :
    Quotient (flatLinkSetoid D L) ≃ (Fin D → ZMod 4) where
  toFun := Quotient.lift (fun m μ ↦ polyakovSum m.1 μ 0) (by
    intro m₁ m₂ ⟨ξ, hξ⟩
    funext μ
    rw [← hξ, polyakovSum_siteGaugeLink])
  invFun w := Quotient.mk (flatLinkSetoid D L)
    ⟨canonicalHolonomyLink w, plaquette_canonicalHolonomyLink w⟩
  left_inv := Quotient.ind (fun ⟨m, hm⟩ ↦ by
    apply Quotient.sound
    let w : Fin D → ZMod 4 := fun μ ↦ polyakovSum m μ 0
    let δ : LinkField D L := m - canonicalHolonomyLink w
    have hδ_flat : ∀ p x, plaquette δ p x = 0 := by
      intro p x
      rw [plaquette_sub, hm p x, plaquette_canonicalHolonomyLink, sub_self]
    have hδ_hol : ∀ μ, polyakovSum δ μ 0 = 0 := by
      intro μ
      unfold δ
      simp_rw [polyakovSum_def]
      simp only [Pi.sub_apply, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (polyakovSum_canonicalHolonomyLink w μ 0).symm
    let ξ := torusPotential δ
    refine ⟨ξ, ?_⟩
    funext μ x
    -- On strictly flat δ with 0 holonomies, torusPotential integrates δ exactly in ZMod 4
    have hstep_lt : ∀ ν : Fin D, ν.val < μ.val →
        axisSum δ (x + unitVec L μ) ν - axisSum δ x ν = 0 := by
      intro ν hν
      have hne : ν ≠ μ := fun h ↦ Nat.ne_of_lt hν (congrArg Fin.val h)
      have hxν : (x + unitVec L μ) ν = x ν := by simp [hne]
      have hpref : prefixSite (x + unitVec L μ) ν.val = prefixSite x ν.val := by
        funext ρ
        by_cases hρ : ρ.val < ν.val
        · have hρμ : ρ ≠ μ := fun h ↦ Nat.ne_of_lt (lt_trans hρ hν) (congrArg Fin.val h)
          simp [prefixSite_def, hρ, hρμ]
        · simp [prefixSite_def, hρ]
      simp [axisSum_def, hxν, hpref]
    have hstep_eq : axisSum δ (x + unitVec L μ) μ - axisSum δ x μ =
        δ μ (prefixSite x (μ.val + 1)) := by
      have hpref : prefixSite (x + unitVec L μ) μ.val = prefixSite x μ.val := by
        funext ρ
        by_cases hρ : ρ.val < μ.val
        · have hρμ : ρ ≠ μ := fun h ↦ Nat.ne_of_lt hρ (congrArg Fin.val h)
          simp [prefixSite_def, hρ, hρμ]
        · simp [prefixSite_def, hρ]
      have hxμ : (x + unitVec L μ) μ = x μ + 1 := by simp
      have hp0 : prefixSite x μ.val μ = 0 := by simp [prefixSite_def]
      by_cases hwrap : (x μ).val + 1 < L μ
      · have hval : (x μ + 1).val = (x μ).val + 1 := by
          have h1 : (x μ + 1 : ZMod (L μ)) = (((x μ).val + 1 : ℕ) : ZMod (L μ)) := by
            push_cast
            rw [ZMod.natCast_zmod_val]
          rw [h1, ZMod.val_cast_of_lt hwrap]
        simp_rw [axisSum_def]
        rw [hxμ, hpref, hval, Finset.sum_range_succ, ZMod.natCast_zmod_val, ← prefixSite_succ]
        ring
      · have htop : (x μ).val + 1 = L μ := by
          have hlt := ZMod.val_lt (x μ)
          omega
        have hx1 : x μ + 1 = 0 := by
          have h1 : (x μ + 1 : ZMod (L μ)) = (((x μ).val + 1 : ℕ) : ZMod (L μ)) := by
            push_cast
            rw [ZMod.natCast_zmod_val]
          rw [h1, htop, ZMod.natCast_self]
        have hfull : (∑ j ∈ Finset.range (L μ),
            δ μ (withCoord (prefixSite x μ.val) μ (j : ZMod (L μ)))) =
            polyakovSum δ μ (prefixSite x μ.val) := by
          rw [← Fin.sum_univ_eq_sum_range]
          simp_rw [polyakovSum_def]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [shift_unitVec_eq_withCoord, hp0, zero_add]
        have hps0 : polyakovSum δ μ (prefixSite x μ.val) = 0 := by
          rw [polyakovSum_eq_of_plaquette_eq_zero μ hδ_flat _ 0, hδ_hol]
        rw [hps0] at hfull
        have hrange : Finset.range (L μ) = Finset.range ((x μ).val + 1) :=
          congrArg Finset.range htop.symm
        rw [hrange, Finset.sum_range_succ, ZMod.natCast_zmod_val, ← prefixSite_succ] at hfull
        simp_rw [axisSum_def]
        rw [hxμ, hpref, hx1]
        simp only [ZMod.val_zero, Finset.range_zero, Finset.sum_empty]
        linear_combination -hfull
    have hstep_gt : ∀ ν : Fin D, μ < ν →
        axisSum δ (x + unitVec L μ) ν - axisSum δ x ν =
          δ μ (prefixSite x (ν.val + 1)) - δ μ (prefixSite x ν.val) := by
      intro ν hμν
      have hxν : (x + unitVec L μ) ν = x ν := by simp [ne_of_gt hμν]
      have hpref : prefixSite (x + unitVec L μ) ν.val = prefixSite x ν.val + unitVec L μ := by
        funext ρ
        by_cases hρ : ρ = μ
        · subst hρ
          simp [prefixSite_def, hμν]
        · simp [prefixSite_def, hρ]
      simp_rw [axisSum_def]
      rw [hxν, hpref]
      have hind : ∀ r : ℕ, r < L ν →
          (∑ j ∈ Finset.range r,
              δ ν (withCoord (prefixSite x ν.val + unitVec L μ) ν (j : ZMod (L ν)))) -
            (∑ j ∈ Finset.range r, δ ν (withCoord (prefixSite x ν.val) ν (j : ZMod (L ν)))) =
          δ μ (withCoord (prefixSite x ν.val) ν (r : ZMod (L ν))) - δ μ (prefixSite x ν.val) := by
        intro r hr
        induction r with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty, sub_self, Nat.cast_zero]
          have hp0 : prefixSite x ν.val ν = 0 := by simp [prefixSite_def]
          conv_rhs => rw [← hp0, withCoord_self, sub_self]
        | succ r ihr =>
          have hr_lt : r < L ν := Nat.lt_of_succ_lt hr
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          set y := withCoord (prefixSite x ν.val) ν (r : ZMod (L ν))
          have hy1 : withCoord (prefixSite x ν.val + unitVec L μ) ν (r : ZMod (L ν)) =
              y + unitVec L μ := (withCoord_add_unitVec_ne _ (ne_of_gt hμν) _).symm
          have hy2 : withCoord (prefixSite x ν.val) ν (((r + 1 : ℕ) : ZMod (L ν))) =
              y + unitVec L ν := by
            simp only [y, withCoord_add_unitVec_same]
            push_cast
            rfl
          let q : OrientedPair D := ⟨(μ, ν), hμν⟩
          have hp := hδ_flat q y
          rw [plaquette_def] at hp
          dsimp only [q] at hp
          rw [hy1, hy2]
          linear_combination ihr hr_lt + hp
      have hres := hind (x ν).val (ZMod.val_lt (x ν))
      rw [ZMod.natCast_zmod_val, ← prefixSite_succ] at hres
      exact hres
    have htel : ∀ k : ℕ, k ≤ D → μ.val < k →
        (∑ ν ∈ Finset.univ.filter (fun ν : Fin D ↦ ν.val < k),
          (axisSum δ (x + unitVec L μ) ν - axisSum δ x ν)) =
        δ μ (prefixSite x k) := by
      intro k hkD hμk
      induction k with
      | zero => omega
      | succ k ih =>
        let νk : Fin D := ⟨k, hkD⟩
        have hsplit_set :
            Finset.univ.filter (fun ν : Fin D ↦ ν.val < k + 1) =
              insert νk (Finset.univ.filter (fun ν : Fin D ↦ ν.val < k)) := by
          ext ν
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hlt
            by_cases heq : ν.val = k
            · left
              exact Fin.ext heq
            · right
              omega
          · rintro (rfl | hlt)
            · exact Nat.lt_succ_self k
            · exact Nat.lt_succ_of_lt hlt
        have hnotmem : νk ∉ Finset.univ.filter (fun ν : Fin D ↦ ν.val < k) := by simp [νk]
        rw [hsplit_set, Finset.sum_insert hnotmem]
        by_cases hmk : μ.val = k
        · have hνk : νk = μ := Fin.ext hmk.symm
          have hz : (∑ ν ∈ Finset.univ.filter (fun ν : Fin D ↦ ν.val < k),
              (axisSum δ (x + unitVec L μ) ν - axisSum δ x ν)) = 0 := by
            refine Finset.sum_eq_zero fun ν hν ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hν
            exact hstep_lt ν (hmk ▸ hν)
          rw [hz, add_zero, hνk, ← hmk]
          exact hstep_eq
        · have hμ_lt_k : μ.val < k := by omega
          have hμ_lt_νk : μ < νk := hμ_lt_k
          rw [ih (Nat.le_of_succ_le hkD) hμ_lt_k, hstep_gt νk hμ_lt_νk]
          have hval : νk.val = k := rfl
          rw [hval]
          ring
    have huniv : Finset.univ.filter (fun ν : Fin D ↦ ν.val < D) = Finset.univ := by
      ext ν
      simp
    have hcob := htel D le_rfl μ.isLt
    rw [huniv, prefixSite_dim, Finset.sum_sub_distrib] at hcob
    change siteGaugeLink ξ (canonicalHolonomyLink w) μ x = m μ x
    simp only [siteGaugeLink_def, ξ, torusPotential_def]
    have hδ_def : δ μ x = m μ x - canonicalHolonomyLink w μ x := rfl
    linear_combination hcob + hδ_def)
  right_inv w := by
    funext μ
    exact polyakovSum_canonicalHolonomyLink w μ 0

private lemma ite_two_add_self_zmod4 (u : Bool) :
    (if u then (2 : ZMod 4) else 0) + (if u then 2 else 0) = 0 := by
  revert u
  decide

private lemma ite_two_add_ite_two_zmod4 (u v : Bool) :
    (if u then (2 : ZMod 4) else 0) + (if v then 2 else 0) = if Bool.xor u v then 2 else 0 := by
  revert u v
  decide

private lemma wegnerToLink_and_eq_canonical {D : ℕ} {L : Fin D → ℕ}
    (s : Fin D → Bool) :
    wegnerToLink (fun ν y ↦ s ν && decide (y ν = 0)) =
      canonicalHolonomyLink (L := L) (fun ν ↦ if s ν then 2 else 0) := by
  funext ν y
  simp_rw [wegnerToLink_def]
  unfold canonicalHolonomyLink
  by_cases hs : s ν = true
  · by_cases hy : y ν = 0
    · simp [hs, hy]
    · simp [hs, hy]
  · by_cases hy : y ν = 0
    · simp [hs, hy]
    · simp [hs, hy]

/-- Setoid identifying two flat Wegner $\mathbb{Z}_2$ configurations up to $\mathbb{Z}_2$ site
gauge transformations. -/
def wegnerFlatSetoid (D : ℕ) (L : Fin D → ℕ) :
    Setoid { b : WegnerConfig D L // ∀ p x, plaquette (wegnerToLink b) p x = 0 } where
  r b₁ b₂ := ∃ ξb : TorusSite D L → Bool,
    wegnerToLink b₂.1 = siteGaugeLink (fun x ↦ if ξb x then 2 else 0) (wegnerToLink b₁.1)
  iseqv :=
    { refl := fun b ↦ ⟨fun _ ↦ false, by
        have hz : (fun _ : TorusSite D L ↦ if false then (2 : ZMod 4) else 0) = 0 := rfl
        rw [hz, siteGaugeLink_zero]⟩
      symm := fun {b₁ b₂} ⟨ξb, hξ⟩ ↦ ⟨ξb, by
        rw [hξ, ← siteGaugeLink_add]
        have h22 : ((fun x ↦ if ξb x then (2 : ZMod 4) else 0) +
            fun x ↦ if ξb x then 2 else 0) = 0 :=
          funext fun x ↦ ite_two_add_self_zmod4 (ξb x)
        rw [h22, siteGaugeLink_zero]⟩
      trans := fun {b₁ b₂ b₃} ⟨ξ₁, h₁⟩ ⟨ξ₂, h₂⟩ ↦
        ⟨fun x ↦ Bool.xor (ξ₁ x) (ξ₂ x), by
          rw [h₂, h₁, ← siteGaugeLink_add]
          congr 1
          exact funext fun x ↦ ite_two_add_ite_two_zmod4 (ξ₁ x) (ξ₂ x)⟩ }

/-- Equivalence between flat Wegner $\mathbb{Z}_2$ gauge orbits and Polyakov-loop sign tuples
`Fin D → Bool` (`main.tex:330`). -/
def wegnerFlatOrbitEquiv (D : ℕ) (L : Fin D → ℕ) [∀ ν, NeZero (L ν)] :
    Quotient (wegnerFlatSetoid D L) ≃ (Fin D → Bool) where
  toFun := Quotient.lift (fun b μ ↦ decide (polyakovSum (wegnerToLink b.1) μ 0 = 2)) (by
    intro b₁ b₂ ⟨ξb, hξ⟩
    funext μ
    rw [hξ, polyakovSum_siteGaugeLink])
  invFun s := Quotient.mk (wegnerFlatSetoid D L)
    ⟨fun μ (x : TorusSite D L) ↦ s μ && decide (x μ = 0), by
      intro p x
      rw [wegnerToLink_and_eq_canonical (L := L) s]
      exact plaquette_canonicalHolonomyLink _ p x⟩
  left_inv := Quotient.ind (fun ⟨b, hb⟩ ↦ by
    apply Quotient.sound
    let s : Fin D → Bool := fun μ ↦ decide (polyakovSum (wegnerToLink b) μ 0 = 2)
    change (wegnerFlatSetoid D L).r
      ⟨fun μ (x : TorusSite D L) ↦ s μ && decide (x μ = 0), _⟩ ⟨b, hb⟩
    have hm_eq : wegnerToLink (fun μ (y : TorusSite D L) ↦ s μ && decide (y μ = 0)) =
        canonicalHolonomyLink (fun μ ↦ polyakovSum (wegnerToLink b) μ 0) := by
      rw [wegnerToLink_and_eq_canonical (L := L) s]
      congr 1
      funext μ
      have heven : 2 * polyakovSum (wegnerToLink b) μ 0 = 0 := by
        simp_rw [polyakovSum_def]
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun j _ ↦ isEvenLinkField_wegnerToLink b μ _
      have hrec02 : ∀ z : ZMod 4, 2 * z = 0 →
          (if decide (z = 2) then (2 : ZMod 4) else 0) = z := by decide
      exact hrec02 (polyakovSum (wegnerToLink b) μ 0) heven
    have hquot : Quotient.mk (flatLinkSetoid D L)
        ⟨canonicalHolonomyLink (fun μ ↦ polyakovSum (wegnerToLink b) μ 0),
          plaquette_canonicalHolonomyLink _⟩ =
        Quotient.mk (flatLinkSetoid D L) ⟨wegnerToLink b, hb⟩ :=
      (flatLinkOrbitEquiv D L).left_inv (Quotient.mk (flatLinkSetoid D L) ⟨wegnerToLink b, hb⟩)
    rcases Quotient.exact hquot with ⟨ξ, hξ⟩
    let ξ' : TorusSite D L → ZMod 4 := fun x ↦ ξ x - ξ 0
    have hξ' : siteGaugeLink ξ' (canonicalHolonomyLink
        (fun μ ↦ polyakovSum (wegnerToLink b) μ 0)) = wegnerToLink b := by
      funext μ x
      have h1 := congrFun (congrFun hξ μ) x
      simp only [siteGaugeLink_def, ξ'] at h1 ⊢
      linear_combination h1
    have heven_ξ' : ∀ x : TorusSite D L, 2 * ξ' x = 0 := by
      intro x
      have hconst := torusSite_eq_of_unitVec_invariant (fun z ↦ 2 * ξ' z) (fun ν z ↦ ?_) x 0
      · simpa [ξ'] using hconst
      · have h1 := congrArg (2 * ·) (congrFun (congrFun hξ' ν) z)
        simp only [siteGaugeLink_def] at h1
        have hev1 := isEvenLinkField_wegnerToLink b ν z
        have hev0 : 2 * canonicalHolonomyLink
            (fun μ ↦ polyakovSum (wegnerToLink b) μ 0) ν z = 0 := by
          rw [← hm_eq]
          exact isEvenLinkField_wegnerToLink _ ν z
        have hlin : 2 * (canonicalHolonomyLink
            (fun μ ↦ polyakovSum (wegnerToLink b) μ 0) ν z + ξ' (z + unitVec L ν) - ξ' z) =
            2 * canonicalHolonomyLink (fun μ ↦ polyakovSum (wegnerToLink b) μ 0) ν z +
              2 * ξ' (z + unitVec L ν) - 2 * ξ' z := by ring
        rw [hlin, hev0, zero_add, hev1] at h1
        exact sub_eq_zero.mp h1
    refine ⟨fun x ↦ decide (ξ' x = 2), ?_⟩
    conv_lhs => rw [← hξ']
    conv_rhs => rw [hm_eq]
    congr 1
    funext x
    have hrec2 : ∀ z : ZMod 4, 2 * z = 0 → z = if decide (z = 2) then 2 else 0 := by decide
    exact hrec2 (ξ' x) (heven_ξ' x))
  right_inv s := by
    funext μ
    change decide (polyakovSum (wegnerToLink (fun ν y ↦ s ν && decide (y ν = 0))) μ 0 = 2) = s μ
    rw [wegnerToLink_and_eq_canonical s, polyakovSum_canonicalHolonomyLink]
    have h2 : ∀ u : Bool, decide ((if u then (2 : ZMod 4) else 0) = 2) = u := by decide
    exact h2 (s μ)


noncomputable instance instFintypeQuotientWegnerFlat (D : ℕ) (L : Fin D → ℕ) [∀ ν, NeZero (L ν)] :
    Fintype (Quotient (wegnerFlatSetoid D L)) :=
  Fintype.ofEquiv (Fin D → Bool) (wegnerFlatOrbitEquiv D L).symm

noncomputable instance instFintypeQuotientFlatLink (D : ℕ) (L : Fin D → ℕ) [∀ ν, NeZero (L ν)] :
    Fintype (Quotient (flatLinkSetoid D L)) :=
  Fintype.ofEquiv (Fin D → ZMod 4) (flatLinkOrbitEquiv D L).symm

/-- In $D = 4$, Wegner's $\mathbb{Z}_2$ gauge model has $2^4 = 16$ gauge-inequivalent action minima
(`main.tex:330`). -/
theorem card_wegnerFlatOrbits_dim4 (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] :
    Fintype.card (Quotient (wegnerFlatSetoid 4 L)) = 16 := by
  rw [Fintype.card_congr (wegnerFlatOrbitEquiv 4 L)]
  simp

/-- In $D = 4$, the $\mathbb{Z}_4$ link sector has $4^4 = 256$ gauge-inequivalent $S_1$-minima
(`main.tex:332`). -/
theorem card_flatLinkOrbits_dim4 (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] :
    Fintype.card (Quotient (flatLinkSetoid 4 L)) = 256 := by
  rw [Fintype.card_congr (flatLinkOrbitEquiv 4 L)]
  simp

/-- Restricting the $D = 4$ flat $\mathbb{Z}_4$ link orbits to any fixed topological sector $s$
yields $2^4 = 16$ gauge orbits, matching Wegner's model (`main.tex:332`). -/
theorem card_flatLinkOrbits_in_sector_dim4 (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (s : TopologicalSector 4) :
    Fintype.card { q : Quotient (flatLinkSetoid 4 L) //
      (fun μ ↦ decide (((flatLinkOrbitEquiv 4 L q μ).val % 2) = 1)) = s } = 16 := by
  let e : { q : Quotient (flatLinkSetoid 4 L) //
      (fun μ ↦ decide (((flatLinkOrbitEquiv 4 L q μ).val % 2) = 1)) = s } ≃
      (Fin 4 → Bool) :=
    { toFun := fun ⟨q, _⟩ μ ↦ decide ((flatLinkOrbitEquiv 4 L q μ).val ≥ 2)
      invFun := fun b ↦
        ⟨(flatLinkOrbitEquiv 4 L).symm
          (fun μ ↦ (if s μ then 1 else 0) + (if b μ then 2 else 0)), by
          funext μ
          simp only [Equiv.apply_symm_apply]
          have h1 : ∀ u v : Bool,
              decide ((((if u then (1 : ZMod 4) else 0) + if v then 2 else 0)).val % 2 = 1) = u :=
            by decide
          exact h1 (s μ) (b μ)⟩
      left_inv := fun ⟨q, hq⟩ ↦ by
        apply Subtype.ext
        apply (flatLinkOrbitEquiv 4 L).injective
        funext μ
        simp only [Equiv.apply_symm_apply]
        have hsμ : decide (((flatLinkOrbitEquiv 4 L q μ).val % 2) = 1) = s μ := congrFun hq μ
        rw [← hsμ]
        have hrec : ∀ z : ZMod 4,
            (if decide (z.val % 2 = 1) then (1 : ZMod 4) else 0) +
              (if decide (z.val ≥ 2) then 2 else 0) = z := by decide
        exact hrec (flatLinkOrbitEquiv 4 L q μ)
      right_inv := fun b ↦ by
        funext μ
        simp only [Equiv.apply_symm_apply]
        have h2 : ∀ u v : Bool,
            decide ((((if u then (1 : ZMod 4) else 0) + if v then 2 else 0)).val ≥ 2) = v :=
          by decide
        exact h2 (s μ) (b μ) }
  rw [Fintype.card_congr e]
  simp

end Papers.arxiv_2105_05671
