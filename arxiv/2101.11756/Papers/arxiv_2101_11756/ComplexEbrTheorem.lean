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

public import Papers.arxiv_2101_11756.ComplexChoiThreshold
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic

/-!
# Characterization of $\mathrm{ebr}(\mathfrak{Z}_d)$ via Weighted Complex Projective $2$-Designs

Formalization of flat-extension weighted $2$-designs, Sidon / Golomb-ruler harmonic character
constructions, unconditional existence of weighted complex projective $2$-designs, the
entanglement breaking property of the quantum depolarizing channel $\mathfrak{Z}_d$, and Theorem 4
(`thm.weighted2designtoebr`) from Section 2 of Iverson–King–Mixon,
*A note on tight projective $2$-designs* (`arXiv:2101.11756v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2101_11756.ebr_depolarizingZ_zero`:
  $\mathrm{ebr}(\mathfrak{Z}_0) = 0$ in degenerate dimension $d = 0$.
- `Papers.arxiv_2101_11756.weightedTwoDesign_of_flat_fourth_moment`,
  `Papers.arxiv_2101_11756.weightedTwoDesign_of_sidon_pairing`,
  `Papers.arxiv_2101_11756.weightedTwoDesign_of_sidon_commRing`,
  `Papers.arxiv_2101_11756.exists_weightedTwoDesign`:
  flat-extension weighted $2$-design construction adjoining the standard basis $\{e_j\}_{j \in
  [d]}$, Sidon / Golomb-ruler harmonic character constructions over finite abelian groups and
  finite commutative rings, and unconditional existence of weighted projective $2$-designs for
  every $0 < d$.
- `Papers.arxiv_2101_11756.ebr_depolarizingZ_le_of_weightedTwoDesign`,
  `Papers.arxiv_2101_11756.isEntanglementBreaking_depolarizingZ`,
  `Papers.arxiv_2101_11756.sum_weights_eq_one_of_symProj_eq`,
  `Papers.arxiv_2101_11756.exists_weightedTwoDesign_ebr`,
  `Papers.arxiv_2101_11756.thm_weighted2design_to_ebr`,
  `Papers.arxiv_2101_11756.sInf_weightedTwoDesign_eq_ebr`:
  entanglement breaking property of $\mathfrak{Z}_d$ and exact identification of
  $\mathrm{ebr}(\mathfrak{Z}_d)$ as the minimum size of a weighted complex projective $2$-design.

## Source correspondence

- `main.tex` (`arXiv:2101.11756v2`, Section 2):
  - Entanglement breaking property of $\mathfrak{Z}_d$ (`L165-L170`, `L219`):
    `ebr_depolarizingZ_zero`, `exists_weightedTwoDesign`, `isEntanglementBreaking_depolarizingZ`.
  - Theorem 4 (`thm.weighted2designtoebr`, `L198-L201`, proof `L340-L385`):
    `ebr_depolarizingZ_le_of_weightedTwoDesign`, `exists_weightedTwoDesign_ebr`,
    `thm_weighted2design_to_ebr`, `sInf_weightedTwoDesign_eq_ebr`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_11756

open scoped BigOperators Matrix

/-! ### Degenerate Dimension, Flat-Extension Designs, and Sidon Character Constructions -/

private theorem isEntanglementBreakingDecomp_depolarizingZ_zero :
    IsEntanglementBreakingDecomp (depolarizingZ 0)
      (Fin.elim0 : Fin 0 → Matrix (Fin 0) (Fin 0) ℂ) := by
  rw [isEntanglementBreakingDecomp_iff]
  exact ⟨fun _ ↦ Matrix.ext fun i ↦ Fin.elim0 i, Matrix.ext fun i ↦ Fin.elim0 i,
    fun k ↦ Fin.elim0 k⟩

/-- In degenerate dimension $d = 0$, the entanglement breaking rank of $\mathfrak{Z}_0$ is $0$. -/
theorem ebr_depolarizingZ_zero : ebr (depolarizingZ 0) = 0 :=
  Nat.eq_zero_of_le_zero
    (ebr_le_of_isEntanglementBreakingDecomp isEntanglementBreakingDecomp_depolarizingZ_zero)

private theorem norm_stdBasisVec {d : ℕ} (j : Fin d) : ‖stdBasisVec d j‖ = 1 := by
  have hsq : ‖stdBasisVec d j‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin d, ‖stdBasisVec d j i‖ ^ 2 = if i = j then 1 else 0 := fun i ↦ by
      rw [stdBasisVec_apply]
      by_cases hij : i = j <;> simp [hij]
    simp_rw [hterm]
    simp
  nlinarith [norm_nonneg (stdBasisVec d j)]

private theorem inner_stdBasisVec_right {d : ℕ} (u : CSpace d) (j : Fin d) :
    inner ℂ u (stdBasisVec d j) = star (u j) := by
  rw [inner_cSpace_eq_sum]
  simp [stdBasisVec_apply]

private theorem inner_stdBasisVec_self {d : ℕ} (j j' : Fin d) :
    inner ℂ (stdBasisVec d j) (stdBasisVec d j') = if j = j' then 1 else 0 := by
  rw [inner_stdBasisVec_right, stdBasisVec_apply]
  by_cases h : j = j' <;> simp [h, eq_comm]

/-- **Master flat-extension lemma**: if $u \colon \mathrm{Fin}\,v \to \mathbb{C}^d$ ($0 < d$,
$0 < v$) consists of flat vectors ($|u_{m,j}|^2 = 1/d$) with fourth-moment frame sum
$\sum_{m,m'} |\langle u_m, u_{m'} \rangle|^4 = v^2 (2d - 1) / d^3$, then adjoining the standard
basis $\{e_j\}_{j \in [d]}$ with weights $d / ((d+1)v)$ and $1 / (d(d+1))$ yields a weighted
complex projective $2$-design of size $v + d$. -/
theorem weightedTwoDesign_of_flat_fourth_moment {d v : ℕ} (hd : 0 < d) (hv : 0 < v)
    {u : Fin v → CSpace d} (hu_coord : ∀ (m : Fin v) (j : Fin d), ‖u m j‖ ^ 2 = (d : ℝ)⁻¹)
    (hu_fourth : (∑ m : Fin v, ∑ m' : Fin v, ‖inner ℂ (u m) (u m')‖ ^ 4) =
      (v : ℝ) ^ 2 * (2 * (d : ℝ) - 1) / (d : ℝ) ^ 3) :
    ∃ (x : Fin (v + d) → CSpace d) (w : Fin (v + d) → ℝ),
      IsWeightedComplexProjectiveTDesign x w 2 := by
  let w₁ : ℝ := (d : ℝ) / (((d : ℝ) + 1) * (v : ℝ))
  let w₂ : ℝ := 1 / ((d : ℝ) * ((d : ℝ) + 1))
  let xSum : Fin v ⊕ Fin d → CSpace d := Sum.elim u (stdBasisVec d)
  let wSum : Fin v ⊕ Fin d → ℝ := Sum.elim (fun _ ↦ w₁) (fun _ ↦ w₂)
  let x : Fin (v + d) → CSpace d := fun k ↦ xSum (finSumFinEquiv.symm k)
  let w : Fin (v + d) → ℝ := fun k ↦ wSum (finSumFinEquiv.symm k)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hu_norm : ∀ m : Fin v, ‖u m‖ = 1 := fun m ↦ by
    have hsq : ‖u m‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [hu_coord m, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hd_pos.ne'
    nlinarith [norm_nonneg (u m)]
  refine ⟨x, w, (isWeightedComplexProjectiveTDesign_iff_potential hd x w 2).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro k
    dsimp only [x, xSum]
    rcases finSumFinEquiv.symm k with m | j
    · exact hu_norm m
    · exact norm_stdBasisVec j
  · intro k
    dsimp only [w, wSum, w₁, w₂]
    rcases finSumFinEquiv.symm k with _ | _
    · dsimp only [Sum.elim_inl]; positivity
    · dsimp only [Sum.elim_inr]; positivity
  · have hsum : (∑ k : Fin (v + d), w k) = ∑ s : Fin v ⊕ Fin d, wSum s :=
      finSumFinEquiv.symm.sum_comp wSum
    rw [hsum, Fintype.sum_sum_type]
    simp only [wSum, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, w₁, w₂]
    field_simp [hd_pos.ne', hv_pos.ne']
  · have hpot : (∑ k : Fin (v + d), ∑ ℓ : Fin (v + d),
          w k * w ℓ * ‖inner ℂ (x k) (x ℓ)‖ ^ (2 * 2)) =
        ∑ s₁ : Fin v ⊕ Fin d, ∑ s₂ : Fin v ⊕ Fin d,
          wSum s₁ * wSum s₂ * ‖inner ℂ (xSum s₁) (xSum s₂)‖ ^ 4 := by
      refine (finSumFinEquiv.symm.sum_comp fun s₁ ↦
        ∑ ℓ : Fin (v + d), wSum s₁ * w ℓ * ‖inner ℂ (xSum s₁) (x ℓ)‖ ^ 4).trans ?_
      exact Finset.sum_congr rfl fun s₁ _ ↦
        finSumFinEquiv.symm.sum_comp fun s₂ ↦
          wSum s₁ * wSum s₂ * ‖inner ℂ (xSum s₁) (xSum s₂)‖ ^ 4
    rw [hpot]
    simp_rw [Fintype.sum_sum_type]
    simp only [Finset.sum_add_distrib, xSum, wSum, Sum.elim_inl, Sum.elim_inr]
    have hb11 : (∑ m : Fin v, ∑ m' : Fin v, w₁ * w₁ * ‖inner ℂ (u m) (u m')‖ ^ 4) =
        w₁ ^ 2 * ((v : ℝ) ^ 2 * (2 * (d : ℝ) - 1) / (d : ℝ) ^ 3) := by
      rw [← hu_fourth, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m' _ ↦ by ring
    have hb12 : (∑ m : Fin v, ∑ j : Fin d, w₁ * w₂ * ‖inner ℂ (u m) (stdBasisVec d j)‖ ^ 4) =
        (v : ℝ) * (d : ℝ) * w₁ * w₂ * ((d : ℝ)⁻¹) ^ 2 := by
      have hterm : ∀ (m : Fin v) (j : Fin d),
          ‖inner ℂ (u m) (stdBasisVec d j)‖ ^ 4 = ((d : ℝ)⁻¹) ^ 2 := fun m j ↦ by
        rw [inner_stdBasisVec_right, norm_star, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hu_coord m j]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hb21 : (∑ j : Fin d, ∑ m : Fin v, w₂ * w₁ * ‖inner ℂ (stdBasisVec d j) (u m)‖ ^ 4) =
        (v : ℝ) * (d : ℝ) * w₁ * w₂ * ((d : ℝ)⁻¹) ^ 2 := by
      have hterm : ∀ (j : Fin d) (m : Fin v),
          ‖inner ℂ (stdBasisVec d j) (u m)‖ ^ 4 = ((d : ℝ)⁻¹) ^ 2 := fun j m ↦ by
        rw [← inner_conj_symm (stdBasisVec d j) (u m), RCLike.norm_conj,
          inner_stdBasisVec_right, norm_star, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hu_coord m j]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hb22 : (∑ j : Fin d, ∑ j' : Fin d,
          w₂ * w₂ * ‖inner ℂ (stdBasisVec d j) (stdBasisVec d j')‖ ^ 4) =
        (d : ℝ) * w₂ ^ 2 := by
      have hrow : ∀ j : Fin d,
          (∑ j' : Fin d, w₂ * w₂ * ‖inner ℂ (stdBasisVec d j) (stdBasisVec d j')‖ ^ 4) =
            w₂ ^ 2 := fun j ↦ by
        have hite : ∀ j' : Fin d,
            w₂ * w₂ * ‖inner ℂ (stdBasisVec d j) (stdBasisVec d j')‖ ^ 4 =
              if j = j' then w₂ ^ 2 else 0 := fun j' ↦ by
          rw [inner_stdBasisVec_self]
          split_ifs <;> simp [sq]
        simp_rw [hite]
        simp
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hb11, hb12, hb21, hb22, inv_choose_add_one_two]
    dsimp [w₁, w₂]
    field_simp [hd_pos.ne', hv_pos.ne']
    ring

/-- **Harmonic Sidon / Golomb-ruler weighted $2$-design lemma**: if $G$ and $\mathrm{Dual}$ are
finite abelian groups ($|\mathrm{Dual}| = v > 0$) paired by $\chi \colon \mathrm{Dual} \to G \to
\mathbb{C}$ with $|\chi(m, g)| = 1$, $\overline{\chi(m,g)}\chi(m',g) = \chi(m' - m, g)$,
$\chi(m, g_1 - g_2) = \chi(m, g_1)\overline{\chi(m, g_2)}$, and $\sum_m \chi(m, \Delta) = 0$ for
$\Delta \neq 0$, then any $\iota \colon \mathrm{Fin}\,d \to G$ ($0 < d$) with injective
off-diagonal differences yields a weighted projective $2$-design of size $v + d$. -/
theorem weightedTwoDesign_of_sidon_pairing {G Dual : Type*} [AddCommGroup G] [AddCommGroup Dual]
    [Fintype Dual] {d v : ℕ} (hd : 0 < d) (hv : 0 < v) (hcard : Fintype.card Dual = v)
    (χ : Dual → G → ℂ) (hχ_norm : ∀ (m : Dual) (g : G), ‖χ m g‖ = 1)
    (hχ_dual_sub : ∀ (m m' : Dual) (g : G), star (χ m g) * χ m' g = χ (m' - m) g)
    (hχ_sub : ∀ (m : Dual) (g₁ g₂ : G), χ m (g₁ - g₂) = χ m g₁ * star (χ m g₂))
    (hχ_orth : ∀ Δ : G, Δ ≠ 0 → ∑ m : Dual, χ m Δ = 0)
    {ι : Fin d → G}
    (hι : ∀ j₁ j₂ j₃ j₄ : Fin d, j₁ ≠ j₂ → ι j₁ - ι j₂ = ι j₃ - ι j₄ → j₁ = j₃ ∧ j₂ = j₄) :
    ∃ (x : Fin (v + d) → CSpace d) (w : Fin (v + d) → ℝ),
      IsWeightedComplexProjectiveTDesign x w 2 := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hχ_zero : ∀ m : Dual, χ m 0 = 1 := fun m ↦ by
    have h1 := hχ_sub m 0 0
    rw [sub_self, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hχ_norm m 0,
      one_pow, Complex.ofReal_one] at h1
    exact h1
  have hχ_sum : ∀ Δ : G, (∑ m : Dual, χ m Δ) = if Δ = 0 then (v : ℂ) else 0 := fun Δ ↦ by
    split_ifs with hΔ
    · subst hΔ
      simp [hχ_zero, hcard]
    · exact hχ_orth Δ hΔ
  have hι_inj : Function.Injective ι := fun j₁ j₂ heq ↦ by
    by_contra hne
    have h0 : ι j₁ - ι j₂ = ι j₁ - ι j₁ := by rw [heq, sub_self]
    exact hne (hι j₁ j₂ j₁ j₁ hne h0).2.symm
  let e : Fin v ≃ Dual := Fintype.equivOfCardEq (by simp [hcard])
  let u₀ : Dual → CSpace d := fun m ↦
    WithLp.toLp 2 fun j ↦ (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * χ m (ι j)
  let u : Fin v → CSpace d := fun r ↦ u₀ (e r)
  have hu_coord : ∀ (r : Fin v) (j : Fin d), ‖u r j‖ ^ 2 = (d : ℝ)⁻¹ := fun r j ↦ by
    change ‖(((Real.sqrt d)⁻¹ : ℝ) : ℂ) * χ (e r) (ι j)‖ ^ 2 = (d : ℝ)⁻¹
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hχ_norm, mul_one,
      inv_pow, Real.sq_sqrt hd_pos.le]
  refine weightedTwoDesign_of_flat_fourth_moment hd hv hu_coord ?_
  have hre_sum : (∑ r : Fin v, ∑ r' : Fin v, ‖inner ℂ (u r) (u r')‖ ^ 4) =
      ∑ m : Dual, ∑ m' : Dual, ‖inner ℂ (u₀ m) (u₀ m')‖ ^ 4 := by
    refine (e.sum_comp fun m ↦ ∑ r' : Fin v, ‖inner ℂ (u₀ m) (u r')‖ ^ 4).trans ?_
    exact Finset.sum_congr rfl fun m _ ↦ e.sum_comp fun m' ↦ ‖inner ℂ (u₀ m) (u₀ m')‖ ^ 4
  rw [hre_sum]
  let S : Dual → ℂ := fun δ ↦ ∑ j : Fin d, χ δ (ι j)
  have hinner_eq : ∀ m m' : Dual,
      ‖inner ℂ (u₀ m) (u₀ m')‖ ^ 4 = ((d : ℝ)⁻¹) ^ 4 * ‖S (m' - m)‖ ^ 4 := fun m m' ↦ by
    have hin : inner ℂ (u₀ m) (u₀ m') = (((d : ℝ)⁻¹ : ℝ) : ℂ) * S (m' - m) := by
      rw [inner_cSpace_eq_sum]
      have hterm : ∀ j : Fin d,
          star (u₀ m j) * u₀ m' j = (((d : ℝ)⁻¹ : ℝ) : ℂ) * χ (m' - m) (ι j) := fun j ↦ by
        change star ((((Real.sqrt d)⁻¹ : ℝ) : ℂ) * χ m (ι j)) *
          ((((Real.sqrt d)⁻¹ : ℝ) : ℂ) * χ m' (ι j)) = _
        have hsq : ((Real.sqrt d)⁻¹ : ℝ) * (Real.sqrt d)⁻¹ = (d : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hd_pos.le]
        have hconj_r : star (((Real.sqrt d)⁻¹ : ℝ) : ℂ) = (((Real.sqrt d)⁻¹ : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal]
        rw [star_mul', hconj_r]
        calc
          (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * star (χ m (ι j)) *
              ((((Real.sqrt d)⁻¹ : ℝ) : ℂ) * χ m' (ι j))
              = ((((Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹ : ℝ)) : ℂ) *
                  (star (χ m (ι j)) * χ m' (ι j)) := by push_cast; ring
          _ = (((d : ℝ)⁻¹ : ℝ) : ℂ) * χ (m' - m) (ι j) := by rw [hsq, hχ_dual_sub]
      simp_rw [hterm, ← Finset.mul_sum]
      rfl
    rw [hin, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
  have hshift : (∑ m : Dual, ∑ m' : Dual, ‖inner ℂ (u₀ m) (u₀ m')‖ ^ 4) =
      (v : ℝ) * ((d : ℝ)⁻¹) ^ 4 * ∑ δ : Dual, ‖S δ‖ ^ 4 := by
    simp_rw [hinner_eq]
    have hrow : ∀ m : Dual,
        (∑ m' : Dual, ((d : ℝ)⁻¹) ^ 4 * ‖S (m' - m)‖ ^ 4) =
          ((d : ℝ)⁻¹) ^ 4 * ∑ δ : Dual, ‖S δ‖ ^ 4 := fun m ↦ by
      rw [← Finset.mul_sum]
      congr 1
      exact Fintype.sum_equiv (Equiv.subRight m) _ _ fun _ ↦ rfl
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    ring
  have hS_fourth : (∑ δ : Dual, ‖S δ‖ ^ 4) = (v : ℝ) * (d : ℝ) * (2 * (d : ℝ) - 1) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    let P : Dual → ℂ := fun δ ↦ ∑ j₁ : Fin d, ∑ j₂ : Fin d, χ δ (ι j₁ - ι j₂)
    have hP_eq : ∀ δ : Dual, (((‖S δ‖ ^ 4 : ℝ) : ℂ)) = P δ * star (P δ) := fun δ ↦ by
      have hsq : (((‖S δ‖ ^ 2 : ℝ) : ℂ)) = P δ := by
        have hzz : (((‖S δ‖ ^ 2 : ℝ) : ℂ)) = S δ * star (S δ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hzz]
        dsimp only [S, P]
        rw [star_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j₁ _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j₂ _ ↦ (hχ_sub δ (ι j₁) (ι j₂)).symm
      have hconj_P : star (P δ) = P δ := by
        rw [← hsq, Complex.star_def, Complex.conj_ofReal]
      rw [hconj_P, ← hsq]
      push_cast; ring
    simp_rw [hP_eq]
    have hexp : ∀ δ : Dual,
        P δ * star (P δ) =
          ∑ j₁ : Fin d, ∑ j₂ : Fin d, ∑ j₃ : Fin d, ∑ j₄ : Fin d,
            χ δ ((ι j₁ - ι j₂) - (ι j₃ - ι j₄)) := fun δ ↦ by
      dsimp only [P]
      simp_rw [star_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j₃ _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j₄ _ ↦ (hχ_sub δ (ι j₁ - ι j₂) (ι j₃ - ι j₄)).symm
    simp_rw [hexp]
    have hcomm :
        (∑ δ : Dual, ∑ j₁ : Fin d, ∑ j₂ : Fin d, ∑ j₃ : Fin d, ∑ j₄ : Fin d,
          χ δ ((ι j₁ - ι j₂) - (ι j₃ - ι j₄))) =
        ∑ j₁ : Fin d, ∑ j₂ : Fin d, ∑ j₃ : Fin d, ∑ j₄ : Fin d,
          ∑ δ : Dual, χ δ ((ι j₁ - ι j₂) - (ι j₃ - ι j₄)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j₃ _ ↦ Finset.sum_comm
    rw [hcomm]
    simp_rw [hχ_sum, sub_eq_zero]
    have hinner34 : ∀ j₁ j₂ : Fin d,
        (∑ j₃ : Fin d, ∑ j₄ : Fin d,
          if ι j₁ - ι j₂ = ι j₃ - ι j₄ then (v : ℂ) else 0) =
        (v : ℂ) + if j₁ = j₂ then ((d : ℂ) - 1) * (v : ℂ) else 0 := fun j₁ j₂ ↦ by
      by_cases hj : j₁ = j₂
      · subst hj
        have hdiag : ∀ j₃ j₄ : Fin d,
            (ι j₁ - ι j₁ = ι j₃ - ι j₄) ↔ j₃ = j₄ := fun j₃ j₄ ↦ by
          rw [sub_self, eq_comm, sub_eq_zero]
          exact ⟨fun h ↦ hι_inj h, fun h ↦ h ▸ rfl⟩
        simp_rw [hdiag]
        simp only [↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      · have hoff : ∀ j₃ j₄ : Fin d,
            (ι j₁ - ι j₂ = ι j₃ - ι j₄) ↔ (j₃ = j₁ ∧ j₄ = j₂) := fun j₃ j₄ ↦
          ⟨fun h ↦ ⟨(hι j₁ j₂ j₃ j₄ hj h).1.symm, (hι j₁ j₂ j₃ j₄ hj h).2.symm⟩,
            fun ⟨h3, h4⟩ ↦ by rw [h3, h4]⟩
        simp_rw [hoff]
        have hsum4 : ∀ j₃ : Fin d,
            (∑ j₄ : Fin d, if j₃ = j₁ ∧ j₄ = j₂ then (v : ℂ) else 0) =
              if j₃ = j₁ then (v : ℂ) else 0 := fun j₃ ↦ by
          by_cases h3 : j₃ = j₁ <;> simp [h3]
        simp_rw [hsum4]
        simp [hj]
    simp_rw [hinner34, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hshift, hS_fourth]
  field_simp [hd_pos.ne']

private theorem addChar_norm_eq_one {G : Type*} [AddCommGroup G] [Finite G]
    (ψ : AddChar G ℂ) (a : G) : ‖ψ a‖ = 1 := by
  let _ : Fintype G := Fintype.ofFinite G
  have hnsmul : Fintype.card G • a = 0 := by
    have hsum : (∑ x : G, (a + x)) = ∑ x : G, x :=
      Fintype.sum_equiv (Equiv.addLeft a) _ _ fun _ ↦ rfl
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ] at hsum
    exact add_right_cancel (hsum.trans (zero_add _).symm)
  have hpow : (ψ a) ^ Fintype.card G = 1 := by
    rw [← ψ.map_nsmul_eq_pow, hnsmul, ψ.map_zero_eq_one]
  have hnpow : ‖ψ a‖ ^ Fintype.card G = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hnpow

private theorem addChar_star_apply {G : Type*} [AddCommGroup G] [Finite G]
    (ψ : AddChar G ℂ) (a : G) : star (ψ a) = ψ (-a) := by
  have hne : ψ a ≠ 0 := norm_ne_zero_iff.mp (by rw [addChar_norm_eq_one]; exact one_ne_zero)
  apply mul_left_cancel₀ hne
  have h1 : ψ a * star (ψ a) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      addChar_norm_eq_one ψ a, one_pow, Complex.ofReal_one]
  have h2 : ψ a * ψ (-a) = 1 := by
    rw [← ψ.map_add_eq_mul, add_neg_cancel, ψ.map_zero_eq_one]
  exact h1.trans h2.symm

/-- **Finite commutative-ring Sidon weighted $2$-design construction**: if $R$ is a finite
commutative ring of cardinality $v > 0$ equipped with a primitive complex additive character
$\psi \colon \mathrm{AddChar}\,R\,\mathbb{C}$, then any $\iota \colon \mathrm{Fin}\,d \to R$
($0 < d$) with injective off-diagonal differences yields a weighted complex projective $2$-design
of size $v + d$. -/
theorem weightedTwoDesign_of_sidon_commRing {R : Type*} [CommRing R] [Fintype R]
    {d v : ℕ} (hd : 0 < d) (hv : 0 < v) (hcard : Fintype.card R = v)
    {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive) {ι : Fin d → R}
    (hι : ∀ j₁ j₂ j₃ j₄ : Fin d, j₁ ≠ j₂ → ι j₁ - ι j₂ = ι j₃ - ι j₄ → j₁ = j₃ ∧ j₂ = j₄) :
    ∃ (x : Fin (v + d) → CSpace d) (w : Fin (v + d) → ℝ),
      IsWeightedComplexProjectiveTDesign x w 2 := by
  refine weightedTwoDesign_of_sidon_pairing hd hv hcard (fun m g ↦ ψ (m * g))
    (fun m g ↦ addChar_norm_eq_one ψ (m * g))
    (fun m m' g ↦ ?_) (fun m g₁ g₂ ↦ ?_) (fun Δ hΔ ↦ ?_) hι
  · rw [addChar_star_apply, ← ψ.map_add_eq_mul]
    congr 1; ring
  · rw [addChar_star_apply, ← ψ.map_add_eq_mul]
    congr 1; ring
  · have hshift : (∑ m : R, ψ (m * Δ)) = ∑ m : R, (ψ.mulShift Δ) m :=
      Finset.sum_congr rfl fun m _ ↦ by rw [AddChar.mulShift_apply, mul_comm]
    rw [hshift]
    exact AddChar.sum_eq_zero_of_ne_one (hψ hΔ)

private theorem two_pow_add_two_pow_eq_iff :
    ∀ {a b c e : ℕ}, 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ e → (a = c ∧ b = e) ∨ (a = e ∧ b = c) := by
  have hord : ∀ {a b c e : ℕ}, a ≤ b → c ≤ e → 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ e →
      a = c ∧ b = e := by
    intro a b c e hab hce heq
    have hnot_lt : ∀ {x y z w : ℕ}, x ≤ y → z ≤ w → 2 ^ x + 2 ^ y = 2 ^ z + 2 ^ w → ¬ x < z := by
      intro x y z w hxy hzw h hlt
      have h1 : 2 ^ x * (1 + 2 ^ (y - x)) = 2 ^ x * (2 ^ (z - x) + 2 ^ (w - x)) := by
        rw [mul_add, mul_one, mul_add, ← pow_add, ← pow_add, ← pow_add,
          Nat.add_sub_of_le hxy, Nat.add_sub_of_le hlt.le,
          Nat.add_sub_of_le (hlt.le.trans hzw), h]
      have h2 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ x) h1
      have hz_ge : 2 ≤ 2 ^ (z - x) := by
        have hpos : 1 ≤ z - x := by omega
        calc
          2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (z - x) := Nat.pow_le_pow_right (by decide) hpos
      have hw_ge : 2 ≤ 2 ^ (w - x) := by
        have hpos : 1 ≤ w - x := by omega
        calc
          2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (w - x) := Nat.pow_le_pow_right (by decide) hpos
      rcases eq_or_ne (y - x) 0 with hyx | hyx
      · rw [hyx, pow_zero] at h2
        omega
      · have hdvd_rhs : 2 ∣ 2 ^ (z - x) + 2 ^ (w - x) :=
          Nat.dvd_add (dvd_pow_self 2 (by omega)) (dvd_pow_self 2 (by omega))
        have hdvd_lhs : 2 ∣ 1 + 2 ^ (y - x) := h2 ▸ hdvd_rhs
        have hdvd_one : 2 ∣ 1 := (Nat.dvd_add_iff_left (dvd_pow_self 2 hyx)).mpr hdvd_lhs
        omega
    have hac : a = c := le_antisymm
      (not_lt.mp (hnot_lt hce hab heq.symm))
      (not_lt.mp (hnot_lt hab hce heq))
    subst hac
    exact ⟨rfl, Nat.pow_right_injective (by decide) (Nat.add_left_cancel heq)⟩
  intro a b c e heq
  rcases le_total a b with hab | hba <;> rcases le_total c e with hce | hec
  · exact Or.inl (hord hab hce heq)
  · obtain ⟨h1, h2⟩ := hord hab hec (by omega)
    exact Or.inr ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := hord hba hce (by omega)
    exact Or.inr ⟨h2, h1⟩
  · obtain ⟨h1, h2⟩ := hord hba hec (by omega)
    exact Or.inl ⟨h2, h1⟩

/-- For every positive dimension $0 < d$, there exists a finite weighted complex projective
$2$-design in $\mathbb{C}^d$ (constructed via the binary Golomb ruler $\{2^j\}_{j < d}$ in
$\mathbb{Z} / 2^{d+1}\mathbb{Z}$). -/
theorem exists_weightedTwoDesign {d : ℕ} (hd : 0 < d) :
    ∃ (n : ℕ) (x : Fin n → CSpace d) (w : Fin n → ℝ),
      IsWeightedComplexProjectiveTDesign x w 2 := by
  let v := 2 ^ (d + 1)
  have hv : 0 < v := by positivity
  have : NeZero v := ⟨hv.ne'⟩
  let ι : Fin d → ZMod v := fun j ↦ ((2 ^ j.val : ℕ) : ZMod v)
  have hlt : ∀ j : Fin d, 2 ^ j.val < 2 ^ d := fun j ↦
    Nat.pow_lt_pow_right (by decide) j.isLt
  have hι : ∀ j₁ j₂ j₃ j₄ : Fin d,
      j₁ ≠ j₂ → ι j₁ - ι j₂ = ι j₃ - ι j₄ → j₁ = j₃ ∧ j₂ = j₄ := by
    intro j₁ j₂ j₃ j₄ hj₁₂ heq
    have hadd : ι j₁ + ι j₄ = ι j₃ + ι j₂ := by linear_combination heq
    have hcast : (((2 ^ j₁.val + 2 ^ j₄.val : ℕ) : ZMod v)) =
        (((2 ^ j₃.val + 2 ^ j₂.val : ℕ) : ZMod v)) := by
      simpa [ι, Nat.cast_add] using hadd
    have hlt1 : 2 ^ j₁.val + 2 ^ j₄.val < v := by
      have := hlt j₁; have := hlt j₄; dsimp [v]; rw [pow_succ]; omega
    have hlt2 : 2 ^ j₃.val + 2 ^ j₂.val < v := by
      have := hlt j₃; have := hlt j₂; dsimp [v]; rw [pow_succ]; omega
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
    rcases two_pow_add_two_pow_eq_iff hval with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact ⟨Fin.ext h1, Fin.ext h2.symm⟩
    · exact False.elim (hj₁₂ (Fin.ext h1))
  obtain ⟨x, w, hw⟩ := weightedTwoDesign_of_sidon_commRing hd hv (ZMod.card v)
    (ZMod.isPrimitive_stdAddChar v) hι
  exact ⟨v + d, x, w, hw⟩

/-! ### Theorem 4: Weighted Projective $2$-Designs and $\mathrm{ebr}(\mathfrak{Z}_d)$ -/

private theorem conjVec_weightedTwoDesign {d n : ℕ} (hd : 0 < d)
    {x : Fin n → CSpace d} {w : Fin n → ℝ}
    (hw : IsWeightedComplexProjectiveTDesign x w 2) :
    IsWeightedComplexProjectiveTDesign (fun k ↦ conjVec (x k)) w 2 := by
  rw [isWeightedComplexProjectiveTDesign_iff_potential hd] at hw ⊢
  refine ⟨fun k ↦ by rw [norm_conjVec, hw.1 k], hw.2.1, hw.2.2.1, ?_⟩
  have hinner : ∀ k ℓ : Fin n,
      ‖inner ℂ (conjVec (x k)) (conjVec (x ℓ))‖ = ‖inner ℂ (x k) (x ℓ)‖ := fun k ℓ ↦ by
    have heq : inner ℂ (conjVec (x k)) (conjVec (x ℓ)) = star (inner ℂ (x k) (x ℓ)) := by
      rw [inner_cSpace_eq_sum, inner_cSpace_eq_sum, star_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [conjVec_apply, conjVec_apply, star_mul', star_star, mul_comm]
    rw [heq, norm_star]
  simp_rw [hinner]
  exact hw.2.2.2

private theorem sum_smul_vectorProjMatrix_eq_one {d n : ℕ} (hd : 0 < d)
    {x : Fin n → CSpace d} {w : Fin n → ℝ}
    (hw : IsWeightedComplexProjectiveTDesign x w 2) :
    ∑ k : Fin n, ((d : ℂ) * (w k : ℂ)) • vectorProjMatrix (x k) = 1 := by
  have hexp := weightedTwoDesign_matrix_expansion hd hw 1
  have htr : ∀ k : Fin n, (vectorProjMatrix (x k)).trace = 1 := fun k ↦ by
    simp only [Matrix.trace, Matrix.diag_apply]
    have h1 : (∑ i : Fin d, vectorProjMatrix (x k) i i) =
        ((∑ i : Fin d, ‖x k i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [vectorProjMatrix_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, ← EuclideanSpace.norm_sq_eq, hw.1 k, one_pow, Complex.ofReal_one]
  simp only [mul_one, htr, Matrix.trace_one, Fintype.card_fin] at hexp
  conv_rhs => rw [hexp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1; ring

private theorem exists_decomp_depolarizingZ_of_weightedTwoDesign {d n : ℕ} (hd : 0 < d)
    {x : Fin n → CSpace d} {w : Fin n → ℝ}
    (hw : IsWeightedComplexProjectiveTDesign x w 2) :
    ∃ m ≤ n, ∃ R : Fin m → Matrix (Fin d) (Fin d) ℂ,
      IsEntanglementBreakingDecomp (depolarizingZ d) R := by
  classical
  let S_pos : Finset (Fin n) := Finset.univ.filter fun k ↦ 0 < w k
  let n' := S_pos.card
  let e : Fin n' ≃ S_pos := S_pos.equivFin.symm
  have hn' : n' ≤ n := (Finset.card_le_univ S_pos).trans (by simp)
  have hsum_pos : ∀ {M : Type} [AddCommMonoid M] (F : Fin n → M),
      (∀ k, w k = 0 → F k = 0) →
        (∑ r : Fin n', F (e r).1) = ∑ k : Fin n, F k := by
    intro M _ F h0
    rw [e.sum_comp (fun s : S_pos ↦ F s.1), Finset.sum_coe_sort S_pos F]
    refine Finset.sum_subset (Finset.subset_univ S_pos) fun k _ hk ↦ h0 k ?_
    have hle : w k ≤ 0 := not_lt.mp fun hpos ↦
      hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hpos⟩)
    linarith [hw.2.1 k]
  let a : Fin n' → CSpace d := fun r ↦ conjVec (x (e r).1)
  let b : Fin n' → CSpace d := fun r ↦
    ((Real.sqrt ((d : ℝ) * w (e r).1) : ℝ) : ℂ) • conjVec (x (e r).1)
  let R : Fin n' → Matrix (Fin d) (Fin d) ℂ := fun r ↦ vecOuter (a r) (b r)
  have hdecomp : IsEntanglementBreakingDecomp (transposeOp d ∘ₗ depolarizingZ d) R := by
    rw [isEntanglementBreakingDecomp_iff]
    refine ⟨(lem_decomp_vs_choi (transposeOp d ∘ₗ depolarizingZ d) a b).mpr ?_, ?_, ?_⟩
    · rw [lem_choi_of_T_comp_depolarizingZ]
      have hconj := (conjVec_weightedTwoDesign hd hw).2.2.2
      let F : Fin n → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := fun k ↦
        Matrix.of fun p q ↦
          ((d : ℂ) * (w k : ℂ)) *
            (conjVec (x k) p.1 * conjVec (x k) p.2 *
              star (conjVec (x k) q.1 * conjVec (x k) q.2))
      have hR_eq : (∑ r : Fin n', Matrix.of fun p q ↦
            kronVec (b r) (a r) p * star (kronVec (b r) (a r) q)) =
          ∑ r : Fin n', F (e r).1 := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        ext p q
        have hdw_nn : 0 ≤ (d : ℝ) * w (e r).1 := mul_nonneg (Nat.cast_nonneg d) (hw.2.1 _)
        have hsq : (((Real.sqrt ((d : ℝ) * w (e r).1) : ℝ) : ℂ)) *
            star (((Real.sqrt ((d : ℝ) * w (e r).1) : ℝ) : ℂ)) = (d : ℂ) * (w (e r).1 : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            Real.mul_self_sqrt hdw_nn, Complex.ofReal_mul, Complex.ofReal_natCast]
        simp only [Matrix.of_apply, kronVec_apply, a, b, PiLp.smul_apply, smul_eq_mul, F,
          star_mul']
        linear_combination (conjVec (x (e r).1) p.1 * conjVec (x (e r).1) p.2 *
          (star (conjVec (x (e r).1) q.1) * star (conjVec (x (e r).1) q.2))) * hsq
      rw [hR_eq, hsum_pos F fun k hk ↦ by ext p q; simp [F, hk]]
      ext ⟨i, r⟩ ⟨j, s⟩
      have hmat := congrFun (congrFun (congrArg tensorOpMatrix hconj) ![i, r]) ![j, s]
      rw [tensorOpMatrix_sum, tensorOpMatrix_smul] at hmat
      simp only [Matrix.sum_apply, tensorOpMatrix_smul, Matrix.smul_apply, smul_eq_mul,
        tensorOpMatrix_rankOneProj, tensorPower_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, ← symProjMatrix_def, Matrix.submatrix_apply,
        finTwoProdEquiv_symm_apply, F, Matrix.of_apply] at hmat ⊢
      have hm := congrArg ((d : ℂ) * ·) hmat
      rw [Finset.mul_sum] at hm
      have hlhs : (∑ k : Fin n, (d : ℂ) * ((w k : ℂ) *
            (conjVec (x k) i * conjVec (x k) r * star (conjVec (x k) j * conjVec (x k) s)))) =
          ∑ k : Fin n, (d : ℂ) * (w k : ℂ) *
            (conjVec (x k) i * conjVec (x k) r * star (conjVec (x k) j * conjVec (x k) s)) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [← hlhs, hm, ← mul_assoc]
      congr 1
      have hch : ((Nat.choose (d + 2 - 1) 2 : ℂ)⁻¹) = (2 : ℂ) / ((d : ℂ) * ((d : ℂ) + 1)) := by
        have h := congrArg Complex.ofReal (inv_choose_add_one_two d)
        simpa using h
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have hd1_ne : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
      rw [hch]
      field_simp [hd_ne, hd1_ne]
    · let G : Fin n → Matrix (Fin d) (Fin d) ℂ := fun k ↦
        ((d : ℂ) * (w k : ℂ)) • vectorProjMatrix (x k)
      have hR_adj : ∀ r : Fin n', (R r)ᴴ * R r = G (e r).1 := fun r ↦ by
        ext i j
        have hdw_nn : 0 ≤ (d : ℝ) * w (e r).1 := mul_nonneg (Nat.cast_nonneg d) (hw.2.1 _)
        have hsq : (((Real.sqrt ((d : ℝ) * w (e r).1) : ℝ) : ℂ)) *
            (((Real.sqrt ((d : ℝ) * w (e r).1) : ℝ) : ℂ)) = (d : ℂ) * (w (e r).1 : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hdw_nn, Complex.ofReal_mul,
            Complex.ofReal_natCast]
        have ha_norm : ∑ s : Fin d, x (e r).1 s * star (x (e r).1 s) = 1 := by
          have h1 : (∑ s : Fin d, x (e r).1 s * star (x (e r).1 s)) =
              ((∑ s : Fin d, ‖x (e r).1 s‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.ofReal_sum]
            exact Finset.sum_congr rfl fun s _ ↦ by
              rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [h1, ← EuclideanSpace.norm_sq_eq, hw.1 (e r).1, one_pow, Complex.ofReal_one]
        simp only [R, Matrix.mul_apply, Matrix.conjTranspose_apply, vecOuter_apply, a, b,
          PiLp.smul_apply, conjVec_apply, smul_eq_mul, star_mul', star_star, G,
          Matrix.smul_apply, vectorProjMatrix_apply]
        have hconj_s : star (((Real.sqrt ((d : ℝ) * w (e r).1) : ℝ) : ℂ)) =
            (((Real.sqrt ((d : ℝ) * w (e r).1) : ℝ) : ℂ)) := by
          rw [Complex.star_def, Complex.conj_ofReal]
        simp_rw [hconj_s]
        have hsum_s : (∑ s : Fin d,
              x (e r).1 s * (((Real.sqrt ((d : ℝ) * w (e r).1) : ℝ) : ℂ) * x (e r).1 i) *
                (star (x (e r).1 s) *
                  (((Real.sqrt ((d : ℝ) * w (e r).1) : ℝ) : ℂ) * star (x (e r).1 j)))) =
            (∑ s : Fin d, x (e r).1 s * star (x (e r).1 s)) *
              ((((Real.sqrt ((d : ℝ) * w (e r).1) : ℝ) : ℂ) *
                (((Real.sqrt ((d : ℝ) * w (e r).1) : ℝ) : ℂ))) *
                (x (e r).1 i * star (x (e r).1 j))) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum_s, ha_norm, one_mul, hsq]
      simp_rw [hR_adj]
      rw [hsum_pos G fun k hk ↦ by ext i j; simp [G, hk]]
      exact sum_smul_vectorProjMatrix_eq_one hd hw
    · intro r
      have ha_ne : a r ≠ 0 := by
        have hnorm : ‖a r‖ = 1 := by simp [a, hw.1 (e r).1]
        exact norm_ne_zero_iff.mp (hnorm ▸ one_ne_zero)
      have hpos_w : 0 < w (e r).1 := (Finset.mem_filter.mp (e r).2).2
      have hpos : 0 < Real.sqrt ((d : ℝ) * w (e r).1) :=
        Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hd) hpos_w)
      refine (rank_eq_one_iff_exists_vecOuter (R r)).mpr ⟨a r, b r, ha_ne, ?_, rfl⟩
      exact smul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') ha_ne
  exact ⟨n', hn', (exists_entanglementBreakingDecomp_transposeOp_comp_iff (depolarizingZ d)).mpr
    ⟨R, hdecomp⟩⟩

/-- Every weighted complex projective $2$-design of size $n$ in $\mathbb{C}^d$ ($0 < d$) yields an
upper bound $\mathrm{ebr}(\mathfrak{Z}_d) \le n$ on the entanglement breaking rank of
$\mathfrak{Z}_d$. -/
theorem ebr_depolarizingZ_le_of_weightedTwoDesign {d n : ℕ} (hd : 0 < d)
    {x : Fin n → CSpace d} {w : Fin n → ℝ}
    (hw : IsWeightedComplexProjectiveTDesign x w 2) :
    ebr (depolarizingZ d) ≤ n := by
  obtain ⟨m, hm, _, hR⟩ := exists_decomp_depolarizingZ_of_weightedTwoDesign hd hw
  exact (ebr_le_of_isEntanglementBreakingDecomp hR).trans hm

/-- The quantum depolarizing channel $\mathfrak{Z}_d$ is entanglement breaking for every $d \in
\mathbb{N}$. -/
theorem isEntanglementBreaking_depolarizingZ (d : ℕ) :
    IsEntanglementBreaking (depolarizingZ d) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · exact ⟨0, Fin.elim0, isEntanglementBreakingDecomp_depolarizingZ_zero⟩
  · obtain ⟨_, _, _, hw⟩ := exists_weightedTwoDesign (Nat.pos_of_ne_zero hd0)
    obtain ⟨m, _, R, hR⟩ :=
      exists_decomp_depolarizingZ_of_weightedTwoDesign (Nat.pos_of_ne_zero hd0) hw
    exact ⟨m, R, hR⟩

/-- If unit vectors $\{x_k\}_{k \in [n]}$ in $\mathbb{C}^d$ ($0 < d$) and real weights
$\{w_k\}_{k \in [n]}$ satisfy $\sum_{k \in [n]} w_k (x_k^{\otimes 2})(x_k^{\otimes 2})^* =
\binom{d+1}{2}^{-1} \Pi_d^{(2)}$, then $\sum_{k \in [n]} w_k = 1$. -/
theorem sum_weights_eq_one_of_symProj_eq {d n : ℕ} (hd : 0 < d)
    {x : Fin n → CSpace d} (hx : ∀ k, ‖x k‖ = 1) {w : Fin n → ℝ}
    (hop : ∑ k : Fin n, (w k : ℂ) • rankOneProj (tensorPower (x k) 2) =
      ((Nat.choose (d + 2 - 1) 2 : ℂ)⁻¹) • symProjComplex d 2) :
    ∑ k : Fin n, w k = 1 := by
  have htr := congrArg (fun L ↦ (tensorOpMatrix L).trace) hop
  rw [tensorOpMatrix_sum, Matrix.trace_sum, tensorOpMatrix_smul, Matrix.trace_smul,
    ← symProjMatrix_def, trace_symProjMatrix hd] at htr
  have hch_ne : (Nat.choose (d + 2 - 1) 2 : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : 2 ≤ d + 2 - 1)).ne'
  rw [smul_eq_mul, inv_mul_cancel₀ hch_ne] at htr
  have hterm : ∀ k : Fin n,
      (tensorOpMatrix ((w k : ℂ) • rankOneProj (tensorPower (x k) 2))).trace = (w k : ℂ) :=
    fun k ↦ by
      rw [tensorOpMatrix_smul, Matrix.trace_smul, smul_eq_mul]
      have h1 : (tensorOpMatrix (rankOneProj (tensorPower (x k) 2))).trace = 1 := by
        simp only [Matrix.trace, Matrix.diag_apply, tensorOpMatrix_rankOneProj]
        have hsq : (∑ f : Fin 2 → Fin d, tensorPower (x k) 2 f * star (tensorPower (x k) 2 f)) =
            ((∑ f : Fin 2 → Fin d, ‖tensorPower (x k) 2 f‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          exact Finset.sum_congr rfl fun f _ ↦ by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hsq, ← EuclideanSpace.norm_sq_eq, norm_tensorPower_eq_one (hx k) 2, one_pow,
          Complex.ofReal_one]
      rw [h1, mul_one]
  simp_rw [hterm] at htr
  exact Complex.ofReal_injective (by simpa using htr)

/-- For every $0 < d$, there exists a weighted complex projective $2$-design in $\mathbb{C}^d$ of
size $\mathrm{ebr}(\mathfrak{Z}_d)$. -/
theorem exists_weightedTwoDesign_ebr {d : ℕ} (hd : 0 < d) :
    ∃ (x : Fin (ebr (depolarizingZ d)) → CSpace d) (w : Fin (ebr (depolarizingZ d)) → ℝ),
      IsWeightedComplexProjectiveTDesign x w 2 := by
  let n := ebr (depolarizingZ d)
  have hn_eq : ebr (transposeOp d ∘ₗ depolarizingZ d) = n :=
    (lem_ebr_of_T_comp (depolarizingZ d)).symm
  have hT_eb : IsEntanglementBreaking (transposeOp d ∘ₗ depolarizingZ d) :=
    (isEntanglementBreaking_transposeOp_comp_iff (depolarizingZ d)).mpr
      (isEntanglementBreaking_depolarizingZ d)
  obtain ⟨R₀, hR₀⟩ := hT_eb.exists_decomp_ebr
  let eFin : Fin n ≃ Fin (ebr (transposeOp d ∘ₗ depolarizingZ d)) := finCongr hn_eq.symm
  let R : Fin n → Matrix (Fin d) (Fin d) ℂ := fun k ↦ R₀ (eFin k)
  have hR_decomp : IsEntanglementBreakingDecomp (transposeOp d ∘ₗ depolarizingZ d) R := by
    rw [isEntanglementBreakingDecomp_iff] at hR₀ ⊢
    refine ⟨fun X ↦ ?_, ?_, fun k ↦ hR₀.2.2 (eFin k)⟩
    · rw [hR₀.1 X]
      exact (eFin.sum_comp fun r ↦ R₀ r * X * (R₀ r)ᴴ).symm
    · rw [← hR₀.2.1]
      exact eFin.sum_comp fun r ↦ (R₀ r)ᴴ * R₀ r
  have hex : ∀ k : Fin n, ∃ (a b : CSpace d), a ≠ 0 ∧ b ≠ 0 ∧ R k = vecOuter a b :=
    fun k ↦ (rank_eq_one_iff_exists_vecOuter (R k)).mp (hR_decomp.2.2 k)
  choose a b ha hb hR_outer using hex
  have hchoi : choiMatrix (transposeOp d ∘ₗ depolarizingZ d) =
      ∑ k : Fin n, Matrix.of fun p q ↦
        kronVec (b k) (a k) p * star (kronVec (b k) (a k) q) :=
    (lem_decomp_vs_choi (transposeOp d ∘ₗ depolarizingZ d) a b).mp fun X ↦ by
      simpa [hR_outer] using hR_decomp.1 X
  rw [lem_choi_of_T_comp_depolarizingZ] at hchoi
  have hsym : ∀ (k : Fin n) (i j : Fin d), b k i * a k j = b k j * a k i := by
    intro k i j
    let C := (((2 : ℂ) / ((d : ℂ) + 1)) •
      (symProjMatrix d 2).submatrix finTwoProdEquiv.symm finTwoProdEquiv.symm)
    have hC_anti : C (i, j) (i, j) + C (j, i) (j, i) - C (i, j) (j, i) - C (j, i) (i, j) = 0 := by
      simp only [C, Matrix.smul_apply, Matrix.submatrix_apply, finTwoProdEquiv_symm_apply,
        symProjMatrix_two_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; ring
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    have hsum_anti :
        (∑ k' : Fin n, ((‖b k' i * a k' j - b k' j * a k' i‖ ^ 2 : ℝ) : ℂ)) = 0 := by
      have hterm : ∀ k' : Fin n,
          ((‖b k' i * a k' j - b k' j * a k' i‖ ^ 2 : ℝ) : ℂ) =
            kronVec (b k') (a k') (i, j) * star (kronVec (b k') (a k') (i, j)) +
              kronVec (b k') (a k') (j, i) * star (kronVec (b k') (a k') (j, i)) -
              kronVec (b k') (a k') (i, j) * star (kronVec (b k') (a k') (j, i)) -
              kronVec (b k') (a k') (j, i) * star (kronVec (b k') (a k') (i, j)) := fun k' ↦ by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
        simp only [kronVec_apply, star_sub]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hentry : ∀ p q : Fin d × Fin d,
          (∑ k' : Fin n, kronVec (b k') (a k') p * star (kronVec (b k') (a k') q)) = C p q :=
        fun p q ↦ by
          have h := congrFun (congrFun hchoi p) q
          simpa [C, Matrix.sum_apply] using h.symm
      rw [hentry, hentry, hentry, hentry, hC_anti]
    have hreal : (∑ k' : Fin n, ‖b k' i * a k' j - b k' j * a k' i‖ ^ 2) = 0 :=
      Complex.ofReal_injective (by simpa using hsum_anti)
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
      sq_nonneg ‖b k' i * a k' j - b k' j * a k' i‖).mp hreal k (Finset.mem_univ k)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hk0))
  have hprop : ∀ k : Fin n, ∃ c : ℂ, b k = c • a k := fun k ↦ by
    have hex_j : ∃ j₀ : Fin d, a k j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact ha k (by ext j; exact hall j)
    obtain ⟨j₀, hj₀⟩ := hex_j
    refine ⟨b k j₀ / a k j₀, ?_⟩
    ext i
    rw [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← hsym k i j₀,
      mul_div_cancel_right₀ _ hj₀]
  choose c hc using hprop
  let x : Fin n → CSpace d := fun k ↦ ((‖a k‖⁻¹ : ℝ) : ℂ) • a k
  let w : Fin n → ℝ := fun k ↦ ‖a k‖ ^ 2 * ‖b k‖ ^ 2 / (d : ℝ)
  have hx_norm : ∀ k : Fin n, ‖x k‖ = 1 := fun k ↦ by
    have hpos : 0 < ‖a k‖ := norm_pos_iff.mpr (ha k)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hpos.ne']
  have hw_nn : ∀ k : Fin n, 0 ≤ w k := fun k ↦ by dsimp [w]; positivity
  have hop : ∑ k : Fin n, (w k : ℂ) • rankOneProj (tensorPower (x k) 2) =
      ((Nat.choose (d + 2 - 1) 2 : ℂ)⁻¹) • symProjComplex d 2 := by
    refine tensorOpMatrix_injective (Matrix.ext fun f g ↦ ?_)
    rw [tensorOpMatrix_sum, Matrix.sum_apply, tensorOpMatrix_smul, Matrix.smul_apply,
      smul_eq_mul, ← symProjMatrix_def]
    have hf : f = ![f 0, f 1] := by ext r; fin_cases r <;> rfl
    have hg : g = ![g 0, g 1] := by ext r; fin_cases r <;> rfl
    have hterm : ∀ k : Fin n,
        (d : ℂ) * (tensorOpMatrix ((w k : ℂ) • rankOneProj (tensorPower (x k) 2)) f g) =
          kronVec (b k) (a k) (f 0, f 1) * star (kronVec (b k) (a k) (g 0, g 1)) := fun k ↦ by
      have ha_ne : ‖a k‖ ≠ 0 := norm_ne_zero_iff.mpr (ha k)
      have hb_norm : ‖b k‖ = ‖c k‖ * ‖a k‖ := by rw [hc k, norm_smul]
      have hd_ne_r : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have hdw : (d : ℝ) * w k = ‖c k‖ ^ 2 * ‖a k‖ ^ 4 := by
        dsimp [w]
        rw [hb_norm]
        field_simp [hd_ne_r]
      have hcc : c k * star (c k) = ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [tensorOpMatrix_smul, Matrix.smul_apply, smul_eq_mul, tensorOpMatrix_rankOneProj,
        tensorPower_apply, tensorPower_apply, Fin.prod_univ_two, Fin.prod_univ_two,
        kronVec_apply, kronVec_apply, hc k]
      simp only [x, PiLp.smul_apply, smul_eq_mul, star_mul']
      have hconj_inv : star (((‖a k‖⁻¹ : ℝ) : ℂ)) = (((‖a k‖⁻¹ : ℝ) : ℂ)) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      rw [hconj_inv]
      have hscale : (d : ℂ) * (w k : ℂ) * ((((‖a k‖⁻¹ : ℝ) : ℂ)) ^ 4) = c k * star (c k) := by
        rw [hcc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, hdw]
        push_cast
        field_simp [ha_ne]
      linear_combination (a k (f 0) * a k (f 1) * (star (a k (g 0)) * star (a k (g 1)))) * hscale
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    apply mul_left_cancel₀ hd_ne
    rw [Finset.mul_sum]
    simp_rw [hterm]
    have hfg := congrFun (congrFun hchoi (f 0, f 1)) (g 0, g 1)
    simp only [Matrix.smul_apply, Matrix.submatrix_apply, finTwoProdEquiv_symm_apply,
      Matrix.sum_apply, Matrix.of_apply, smul_eq_mul] at hfg
    rw [← hfg, ← hf, ← hg]
    have hch : ((Nat.choose (d + 2 - 1) 2 : ℂ)⁻¹) = (2 : ℂ) / ((d : ℂ) * ((d : ℂ) + 1)) := by
      have h := congrArg Complex.ofReal (inv_choose_add_one_two d)
      simpa using h
    have hd1_ne : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
    rw [hch]
    field_simp [hd_ne, hd1_ne]
  exact ⟨x, w, hx_norm, hw_nn, sum_weights_eq_one_of_symProj_eq hd hx_norm hop, hop⟩

/-- For every $0 < d$, the entanglement breaking rank $\mathrm{ebr}(\mathfrak{Z}_d)$ is the least
cardinality $n$ of a weighted complex projective $2$-design in $\mathbb{C}^d$. -/
theorem thm_weighted2design_to_ebr {d : ℕ} (hd : 0 < d) :
    IsLeast
      {n : ℕ | ∃ (x : Fin n → CSpace d) (w : Fin n → ℝ),
        IsWeightedComplexProjectiveTDesign x w 2}
      (ebr (depolarizingZ d)) :=
  ⟨exists_weightedTwoDesign_ebr hd,
    fun _ ⟨_, _, hw⟩ ↦ ebr_depolarizingZ_le_of_weightedTwoDesign hd hw⟩

/-- For every $0 < d$, the infimum of cardinalities of weighted complex projective $2$-designs in
$\mathbb{C}^d$ equals $\mathrm{ebr}(\mathfrak{Z}_d)$. -/
theorem sInf_weightedTwoDesign_eq_ebr {d : ℕ} (hd : 0 < d) :
    sInf {n : ℕ | ∃ (x : Fin n → CSpace d) (w : Fin n → ℝ),
      IsWeightedComplexProjectiveTDesign x w 2} = ebr (depolarizingZ d) :=
  (thm_weighted2design_to_ebr hd).csInf_eq

end Papers.arxiv_2101_11756
