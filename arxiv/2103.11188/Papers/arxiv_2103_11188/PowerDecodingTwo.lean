module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabella Panaccione, "Attaining Sudan's
   decoding radius with no genus penalty for algebraic geometry codes", arXiv:2103.11188 (v2),
   https://arxiv.org/abs/2103.11188. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11188.ResidueDuality

/-!
# Power Decoding for $\ell = 2$: Adaptation, Empirical Drop, and Decoding Radius

This module formalizes the error-locator inclusion, Ehrhard-type adaptation, empirical 3-drop
criterion, and decoding-radius estimate of Section 3.2 of Isabella Panaccione,
*"Attaining Sudan's decoding radius with no genus penalty for algebraic geometry codes"*
(`arXiv:2103.11188v2`).

The nonspecialty complementary-dimension lemma and Weil residue duality
equivalence `ev_P(S_m(F₀)) = K_y^{(m)}` are factored into `Papers.arxiv_2103_11188.ResidueDuality`.

## Main declarations

- `Papers.arxiv_2103_11188.riemannRochSpace_sub_errorDivisor_le_locatorStepSpace_of_eval`,
  `Papers.arxiv_2103_11188.riemannRochSpace_sub_errorDivisor_le_powerLocatorSpace`:
  error-locator inclusions `L(F₀ - D_e) ≤ S_m(F₀)` and `L(F₀ - D_e) ≤ S(F₀)` for all `ℓ : ℕ`.
- `Papers.arxiv_2103_11188.card_error_filter_powerLocatorSpace_le`,
  `Papers.arxiv_2103_11188.card_error_filter_powerLocatorSpace_two_le`,
  `Papers.arxiv_2103_11188.card_error_filter_inter_locatorStepSpace_eq`,
  `Papers.arxiv_2103_11188.card_error_filter_inter_locatorStepSpace_two_eq`,
  `Papers.arxiv_2103_11188.powerLocatorSpace_eq_or_exists_finrank_drop`,
  `Papers.arxiv_2103_11188.powerLocatorSpace_two_eq_or_exists_finrank_drop`: generalizations of
  `\label{lem1}`, and `\label{prop:chiave2}` to arbitrary `1 ≤ ℓ` and `ℓ = 2`.
- `Papers.arxiv_2103_11188.mem_locatorStepSpace_two_sub_ofPoint_iff`,
  `Papers.arxiv_2103_11188.inter_locatorStepSpace_two_sub_ofPoint_eq_iff`,
  `Papers.arxiv_2103_11188.finrank_powerLocatorSpace_two_add_three_le_of_strict`,
  `Papers.arxiv_2103_11188.locatorGap_sub_ofPoint_add_two_le`,
  `Papers.arxiv_2103_11188.recoverErrorSection_of_mem_sub_errorDivisor`,
  `Papers.arxiv_2103_11188.powerDecodingTwo_termination_of_empirical_drop`,
  `Papers.arxiv_2103_11188.powerDecodingTwo_decoding_radius_bound`,
  `Papers.arxiv_2103_11188.locatorGap_two_gt_of_decoding_radius_lt`,
  `Papers.arxiv_2103_11188.powerDecodingTwo_theorem`: `\label{appart}`, empirical
  3-drop termination in `≤ g` steps, and `\label{thm:dec_rad}` (`3t ≤ 2n - 3 deg G - 2`)
  together with its `Δ₀ > 2g` radius-exceeded contrapositive.

## Source correspondence

- `ms.tex` (`arXiv:2103.11188v2`):
  - Section 3.2 (`ms.tex:606–777`):
    `riemannRochSpace_sub_errorDivisor_le_powerLocatorSpace`,
    `card_error_filter_powerLocatorSpace_two_le`,
    `card_error_filter_inter_locatorStepSpace_two_eq`,
    `powerLocatorSpace_two_eq_or_exists_finrank_drop`, `mem_locatorStepSpace_two_sub_ofPoint_iff`,
    `powerDecodingTwo_termination_of_empirical_drop`, `powerDecodingTwo_decoding_radius_bound`,
    `locatorGap_two_gt_of_decoding_radius_lt`, `powerDecodingTwo_theorem`.

## Formalization Notes

Minor sign typos in `ms.tex:681` (`L(F - 2G)` for `L(F + 2G)`) and `ms.tex:691`
(`L(F - P - 2G' - D + D_e)` for `L(F - P + 2G' - D + D_e)`) are corrected here and attested by
concrete counterexamples in `Papers.arxiv_2103_11188.Errata`.
-/

public section

namespace Papers.arxiv_2103_11188

open scoped BigOperators
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Divisor

/-! ### Part 1: Error Locator Inclusion and Adaptation (`prop:loc_in_S_2`, `prop:chiave2`) -/

section LocatorInclusionAndChiave

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]

omit [Fintype ι] in
private lemma goppaEvalLinearMap_congr_val {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {A B : Divisor k F} (hA : ∀ i, A.coeff (P i) = 0) (hB : ∀ i, B.coeff (P i) = 0)
    (a : riemannRochSpace A) (b : riemannRochSpace B) (hab : a.1 = b.1) (i : ι) :
    goppaEvalLinearMap hP hA a i = goppaEvalLinearMap hP hB b i := by
  rw [goppaEvalLinearMap_apply, goppaEvalLinearMap_apply]
  congr 1
  exact Subtype.ext hab

private lemma exists_error_section_sub_of_mem_code {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {G G' : Divisor k F}
    (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    {y c e : ι → k} (hc : c ∈ goppaEvalCode hP hG) (hy : y = c + e)
    {fy : riemannRochSpace G'} (hfy : goppaEvalLinearMap hP hG' fy = y) :
    ∃ (fc : riemannRochSpace G) (fe : riemannRochSpace G'),
      goppaEvalLinearMap hP hG fc = c ∧ goppaEvalLinearMap hP hG' fe = e ∧
      fy.1 = fc.1 + fe.1 ∧
      fe.1 ∈ riemannRochSpace (G' - goppaEvalDivisor P + errorDivisor P e) := by
  obtain ⟨fc, hfc⟩ := mem_goppaEvalCode_iff.mp hc
  let fc' : riemannRochSpace G' := ⟨fc.1, riemannRochSpace_mono hGG' fc.2⟩
  let fe : riemannRochSpace G' := fy - fc'
  have hfe : goppaEvalLinearMap hP hG' fe = e := by
    ext i
    have hfc_eq : goppaEvalLinearMap hP hG' fc' i = goppaEvalLinearMap hP hG fc i :=
      goppaEvalLinearMap_congr_val hP hG' hG fc' fc rfl i
    rw [map_sub, Pi.sub_apply, hfy, hfc_eq, hfc, hy, Pi.add_apply, add_sub_cancel_left]
  refine ⟨fc, fe, hfc, hfe, by change fy.1 = fc'.1 + (fy.1 - fc'.1); ring,
    mem_riemannRochSpace_sub_add_errorDivisor hPinj hP hG' hfe⟩

/-- For every `m : ℕ`, `L(F₀ - D_e) ≤ S_m(F₀)` (`prop:loc_in_S_2` at `m = 2` and `LFDeInSi` at
general `m`, `ms.tex:606–619, 868–877`). -/
theorem riemannRochSpace_sub_errorDivisor_le_locatorStepSpace_of_eval {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {G G' : Divisor k F}
    (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    {y c e : ι → k} (hc : c ∈ goppaEvalCode hP hG) (hy : y = c + e)
    {fy : riemannRochSpace G'} (hfy : goppaEvalLinearMap hP hG' fy = y) (m : ℕ)
    (F₀ : Divisor k F) :
    riemannRochSpace (F₀ - errorDivisor P e) ≤ locatorStepSpace P G G' fy.1 m F₀ := by
  intro Λ hΛ
  have hΛ₀ : Λ ∈ riemannRochSpace F₀ :=
    riemannRochSpace_mono (sub_le_self F₀ (errorDivisor_nonneg P e)) hΛ
  rw [mem_locatorStepSpace_iff]
  refine ⟨hΛ₀, ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · rw [pow_zero, mul_one, zero_smul, add_zero]
    exact Submodule.mem_sup_left hΛ₀
  · obtain ⟨fc, fe, _, _, hfy_split, hfe_mem⟩ :=
      exists_error_section_sub_of_mem_code hPinj hP hG hG' hGG' hc hy hfy
    have hdiff_pow : ∀ k : ℕ, 1 ≤ k →
        fy.1 ^ k - fc.1 ^ k ∈
          riemannRochSpace (k • G' - goppaEvalDivisor P + errorDivisor P e) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simpa [hfy_split] using hfe_mem
        · have hrec : fy.1 ^ (k + 1) - fc.1 ^ (k + 1) =
              fy.1 * (fy.1 ^ k - fc.1 ^ k) + fe.1 * fc.1 ^ k := by
            have hfe_val : fe.1 = fy.1 - fc.1 := by rw [hfy_split]; ring
            rw [hfe_val]; ring
          have h1 : fy.1 * (fy.1 ^ k - fc.1 ^ k) ∈
              riemannRochSpace ((k + 1) • G' - goppaEvalDivisor P + errorDivisor P e) := by
            have hdiv : G' + (k • G' - goppaEvalDivisor P + errorDivisor P e) =
                (k + 1) • G' - goppaEvalDivisor P + errorDivisor P e := by rw [succ_nsmul']; abel
            exact hdiv ▸ mul_mem_riemannRochSpace_add fy.2 (ih hkpos)
          have hfc_pow : fc.1 ^ k ∈ riemannRochSpace (k • G') := by
            simpa [natCast_zsmul] using
              pow_mem_riemannRochSpace_zsmul (riemannRochSpace_mono hGG' fc.2) k
          have h2 : fe.1 * fc.1 ^ k ∈
              riemannRochSpace ((k + 1) • G' - goppaEvalDivisor P + errorDivisor P e) := by
            have hdiv : (G' - goppaEvalDivisor P + errorDivisor P e) + k • G' =
                (k + 1) • G' - goppaEvalDivisor P + errorDivisor P e := by rw [succ_nsmul']; abel
            exact hdiv ▸ mul_mem_riemannRochSpace_add hfe_mem hfc_pow
          rw [hrec]
          exact add_mem h1 h2
    have hsplit : Λ * fy.1 ^ m = Λ * fc.1 ^ m + Λ * (fy.1 ^ m - fc.1 ^ m) := by ring
    have hfc_m : fc.1 ^ m ∈ riemannRochSpace (m • G) := by
      simpa [natCast_zsmul] using pow_mem_riemannRochSpace_zsmul fc.2 m
    have hterm2 : Λ * (fy.1 ^ m - fc.1 ^ m) ∈
        riemannRochSpace (F₀ + m • G' - goppaEvalDivisor P) := by
      have hdiv : (F₀ - errorDivisor P e) + (m • G' - goppaEvalDivisor P + errorDivisor P e) =
          F₀ + m • G' - goppaEvalDivisor P := by abel
      exact hdiv ▸ mul_mem_riemannRochSpace_add hΛ (hdiff_pow m hmpos)
    rw [hsplit]
    exact Submodule.add_mem_sup (mul_mem_riemannRochSpace_add hΛ₀ hfc_m) hterm2

/-- `L(F₀ - D_e) ≤ S(F₀)` for every power parameter `ℓ : ℕ`. -/
theorem riemannRochSpace_sub_errorDivisor_le_powerLocatorSpace {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {G G' : Divisor k F}
    (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    {y c e : ι → k} (hc : c ∈ goppaEvalCode hP hG) (hy : y = c + e)
    {fy : riemannRochSpace G'} (hfy : goppaEvalLinearMap hP hG' fy = y) (ℓ : ℕ)
    (F₀ : Divisor k F) :
    riemannRochSpace (F₀ - errorDivisor P e) ≤ powerLocatorSpace P G G' fy.1 ℓ F₀ := by
  rw [powerLocatorSpace_def]
  exact le_inf (riemannRochSpace_mono (sub_le_self F₀ (errorDivisor_nonneg P e)))
    (le_iInf fun m ↦ le_iInf fun _ ↦
      riemannRochSpace_sub_errorDivisor_le_locatorStepSpace_of_eval hPinj hP hG hG' hGG' hc hy hfy
        m F₀)

private lemma inf_add_sub_add_of_nonneg_of_le_goppaEvalDivisor {P : ι → Place k F}
    (hPinj : Function.Injective P) (F₀ : Divisor k F) {G G' E : Divisor k F}
    (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    (hE0 : 0 ≤ E) (hED : E ≤ goppaEvalDivisor P) :
    (F₀ + G) ⊓ (F₀ + G' - goppaEvalDivisor P + E) = F₀ + G - goppaEvalDivisor P + E := by
  ext Q
  by_cases hQ : ∃ i, P i = Q
  · obtain ⟨i, rfl⟩ := hQ
    change min ((F₀ + G).coeff (P i)) ((F₀ + G' - goppaEvalDivisor P + E).coeff (P i)) =
      (F₀ + G - goppaEvalDivisor P + E).coeff (P i)
    have hEi : E.coeff (P i) ≤ 1 := by
      have := hED (P i)
      change E.coeff (P i) ≤ (goppaEvalDivisor P).coeff (P i) at this
      rwa [coeff_goppaEvalDivisor_apply hPinj i] at this
    rw [WeilDivisor.coeff_add, WeilDivisor.coeff_add, WeilDivisor.coeff_sub,
      WeilDivisor.coeff_add, WeilDivisor.coeff_add, WeilDivisor.coeff_sub,
      WeilDivisor.coeff_add, hG i, hG' i, coeff_goppaEvalDivisor_apply hPinj i]
    omega
  · push Not at hQ
    change min ((F₀ + G).coeff Q) ((F₀ + G' - goppaEvalDivisor P + E).coeff Q) =
      (F₀ + G - goppaEvalDivisor P + E).coeff Q
    have hEQ : E.coeff Q = 0 := by
      have h0 : 0 ≤ E.coeff Q := hE0 Q
      have hle : E.coeff Q ≤ (goppaEvalDivisor P).coeff Q := hED Q
      rw [coeff_goppaEvalDivisor_of_forall_ne fun i ↦ (hQ i).symm] at hle
      omega
    rw [WeilDivisor.coeff_add, WeilDivisor.coeff_add, WeilDivisor.coeff_sub,
      WeilDivisor.coeff_add, WeilDivisor.coeff_add, WeilDivisor.coeff_sub,
      WeilDivisor.coeff_add, coeff_goppaEvalDivisor_of_forall_ne fun i ↦ (hQ i).symm, hEQ]
    have hle : G.coeff Q ≤ G'.coeff Q := hGG' Q
    omega

omit [Fintype ι] in
private lemma mem_riemannRochSpace_sub_sum_ofPoint {P : ι → Place k F}
    (hPinj : Function.Injective P) {A : Divisor k F} {T : Finset ι} {x : F}
    (hxA : x ∈ riemannRochSpace A)
    (hxT : ∀ i ∈ T, x ∈ riemannRochSpace (A - WeilDivisor.ofPoint (P i))) :
    x ∈ riemannRochSpace (A - ∑ i ∈ T, WeilDivisor.ofPoint (P i)) := by
  classical
  rw [mem_riemannRochSpace_iff]
  intro Q
  by_cases hQ : ∃ i ∈ T, P i = Q
  · obtain ⟨i, hiT, rfl⟩ := hQ
    have hsum : (∑ j ∈ T, WeilDivisor.ofPoint (P j)).coeff (P i) = 1 := by
      rw [WeilDivisor.coeff, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
      · exact WeilDivisor.coeff_ofPoint_self (P i)
      · exact fun j _ hji ↦ WeilDivisor.coeff_ofPoint_of_ne (hPinj.ne hji.symm)
      · exact fun h ↦ absurd hiT h
    have hmem := mem_riemannRochSpace_iff.mp (hxT i hiT) (P i)
    rw [WeilDivisor.coeff_sub, hsum]
    simpa [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self] using hmem
  · push Not at hQ
    have hsum : (∑ j ∈ T, WeilDivisor.ofPoint (P j)).coeff Q = 0 := by
      rw [WeilDivisor.coeff, Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun j hj ↦ WeilDivisor.coeff_ofPoint_of_ne (hQ j hj).symm
    rw [WeilDivisor.coeff_sub, hsum, sub_zero]
    exact mem_riemannRochSpace_iff.mp hxA Q

private lemma bridge_deg_nonneg_and_filter_card_le (hF : IsFunctionField k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {F₀ G G' : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0)
    (hGG' : G ≤ G') {y c e : ι → k} (hc : c ∈ goppaEvalCode hP hG) (hy : y = c + e)
    {fy : riemannRochSpace G'} (hfy : goppaEvalLinearMap hP hG' fy = y) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hne : riemannRochSpace (F₀ - errorDivisor P e) ≠ powerLocatorSpace P G G' fy.1 ℓ F₀) :
    0 ≤ (F₀ + errorDivisor P e).degree - designedDistance P G ∧
      (Nat.card {i : ι //
          e i ≠ 0 ∧
            powerLocatorSpace P G G' fy.1 ℓ F₀ ≤
              riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i))} : ℤ) ≤
        (F₀ + errorDivisor P e).degree - designedDistance P G := by
  classical
  have hle_S := riemannRochSpace_sub_errorDivisor_le_powerLocatorSpace hPinj hP hG hG' hGG' hc hy
    hfy ℓ F₀
  obtain ⟨Γ, hΓS, hΓnot⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hle_S hne)
  have hΓS₁ := powerLocatorSpace_le_locatorStepSpace_one P G G' fy.1 hℓ F₀ hΓS
  rw [mem_locatorStepSpace_iff] at hΓS₁
  rcases hΓS₁ with ⟨hΓ₀, hΓmul⟩
  obtain ⟨fc, fe, _, hfe, hfy_split, hfe_mem⟩ :=
    exists_error_section_sub_of_mem_code hPinj hP hG hG' hGG' hc hy hfy
  rw [pow_one, one_nsmul] at hΓmul
  obtain ⟨g, hg, h, hh, hgh⟩ := Submodule.mem_sup.mp hΓmul
  let ΦΓ : F := Γ * fe.1 - h
  have hΦ_eq : ΦΓ = g - Γ * fc.1 := by
    have hprod : Γ * fy.1 = Γ * fc.1 + Γ * fe.1 := by rw [hfy_split, mul_add]
    calc
      ΦΓ = Γ * fe.1 - h := rfl
      _ = (Γ * fy.1 - Γ * fc.1) - h := by rw [hprod, add_sub_cancel_left]
      _ = (g + h - Γ * fc.1) - h := by rw [hgh]
      _ = g - Γ * fc.1 := by ring
  have hΦ_ne0 : ΦΓ ≠ 0 := fun h0 ↦
    hΓnot (mem_riemannRochSpace_sub_errorDivisor_of_mul_mem hPinj hP hG' hfe hΓ₀
      (by simpa [one_nsmul, sub_eq_zero.mp h0] using hh))
  have hΦ_G : ΦΓ ∈ riemannRochSpace (F₀ + G) := by
    rw [hΦ_eq]
    exact sub_mem hg (mul_mem_riemannRochSpace_add hΓ₀ fc.2)
  have hbound_of : ∀ T : Finset ι,
      (∀ i ∈ T, e i ≠ 0) →
      (∀ i ∈ T, powerLocatorSpace P G G' fy.1 ℓ F₀ ≤
        riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i))) →
      (T.card : ℤ) ≤ (F₀ + errorDivisor P e).degree - designedDistance P G := by
    intro T hTe hTS
    let Dtilde : Divisor k F := ∑ i ∈ T, WeilDivisor.ofPoint (P i)
    have hDtilde_nn : 0 ≤ Dtilde := Finset.sum_nonneg fun i _ ↦ WeilDivisor.ofPoint_nonneg (P i)
    have hDtilde_le : Dtilde ≤ errorDivisor P e := by
      rw [errorDivisor_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hTe i hi⟩)
        (fun i _ _ ↦ WeilDivisor.ofPoint_nonneg (P i))
    have hΓfe : Γ * fe.1 ∈
        riemannRochSpace (F₀ + G' - goppaEvalDivisor P + (errorDivisor P e - Dtilde)) := by
      have hdiv : (F₀ - Dtilde) + (G' - goppaEvalDivisor P + errorDivisor P e) =
          F₀ + G' - goppaEvalDivisor P + (errorDivisor P e - Dtilde) := by abel
      exact hdiv ▸ mul_mem_riemannRochSpace_add
        (mem_riemannRochSpace_sub_sum_ofPoint hPinj hΓ₀ fun i hi ↦ hTS i hi hΓS) hfe_mem
    have hh_mem : h ∈
        riemannRochSpace (F₀ + G' - goppaEvalDivisor P + (errorDivisor P e - Dtilde)) :=
      riemannRochSpace_mono (le_add_of_nonneg_right (sub_nonneg.mpr hDtilde_le))
        (by simpa [one_nsmul] using hh)
    have hΦ_inf : ΦΓ ∈ riemannRochSpace (F₀ + G) ⊓
        riemannRochSpace (F₀ + G' - goppaEvalDivisor P + (errorDivisor P e - Dtilde)) :=
      ⟨hΦ_G, sub_mem hΓfe hh_mem⟩
    rw [← riemannRochSpace_inf, inf_add_sub_add_of_nonneg_of_le_goppaEvalDivisor hPinj F₀ hG hG'
      hGG' (sub_nonneg.mpr hDtilde_le)
      ((sub_le_self _ hDtilde_nn).trans (errorDivisor_le_goppaEvalDivisor P e))] at hΦ_inf
    have hdeg_nn : 0 ≤ (F₀ + G - goppaEvalDivisor P + (errorDivisor P e - Dtilde)).degree := by
      by_contra hneg; push Not at hneg
      rw [riemannRochSpace_eq_bot_of_neg_deg hF hneg, Submodule.mem_bot] at hΦ_inf
      exact hΦ_ne0 hΦ_inf
    have hdeg_T : Dtilde.degree = T.card := by
      rw [map_sum]; simp [Divisor.degree_ofPoint, hP]
    rw [map_add, map_sub, map_add, map_sub, degree_goppaEvalDivisor hP, hdeg_T] at hdeg_nn
    rw [designedDistance_def, map_add]
    omega
  refine ⟨by simpa using hbound_of ∅ (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h), ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact hbound_of _ (fun i hi ↦ (Finset.mem_filter.mp hi).2.1)
    (fun i hi ↦ (Finset.mem_filter.mp hi).2.2)

/-- **Lemma `lem1`** (`ms.tex:627–641`): if `L(F₀ - D_e) ≠ S(F₀)`, at most
`deg(F₀ + D_e) - d^*` indices `i` with `e i ≠ 0` satisfy `S(F₀) ≤ L(F₀ - P_i)`. -/
theorem card_error_filter_powerLocatorSpace_le (hF : IsFunctionField k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {F₀ G G' : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0)
    (hGG' : G ≤ G') {y c e : ι → k} (hc : c ∈ goppaEvalCode hP hG) (hy : y = c + e)
    {fy : riemannRochSpace G'} (hfy : goppaEvalLinearMap hP hG' fy = y) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hne : riemannRochSpace (F₀ - errorDivisor P e) ≠ powerLocatorSpace P G G' fy.1 ℓ F₀) :
    (Nat.card {i : ι //
        e i ≠ 0 ∧
          powerLocatorSpace P G G' fy.1 ℓ F₀ ≤
            riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i))} : ℤ) ≤
      (F₀ + errorDivisor P e).degree - designedDistance P G :=
  (bridge_deg_nonneg_and_filter_card_le hF hPinj hP hG hG' hGG' hc hy hfy hℓ hne).2

/-- Specialization of `lem1` to `ℓ = 2`. -/
theorem card_error_filter_powerLocatorSpace_two_le (hF : IsFunctionField k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {F₀ G G' : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0)
    (hGG' : G ≤ G') {y c e : ι → k} (hc : c ∈ goppaEvalCode hP hG) (hy : y = c + e)
    {fy : riemannRochSpace G'} (hfy : goppaEvalLinearMap hP hG' fy = y)
    (hne : riemannRochSpace (F₀ - errorDivisor P e) ≠ powerLocatorSpace P G G' fy.1 2 F₀) :
    (Nat.card {i : ι //
        e i ≠ 0 ∧
          powerLocatorSpace P G G' fy.1 2 F₀ ≤
            riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i))} : ℤ) ≤
      (F₀ + errorDivisor P e).degree - designedDistance P G :=
  card_error_filter_powerLocatorSpace_le hF hPinj hP hG hG' hGG' hc hy hfy (by decide) hne

/-- **Lemma `lem2`** (`ms.tex:642–657, 879–882`): if `L(F₀ - D_e) ≠ ⊥` and `deg(F₀ + G) < n`,
at most `g` indices `i` with `e i ≠ 0` satisfy
`S₁(F₀ - P_i) ⊓ ⨅ m ∈ Icc 2 ℓ, S_m(F₀) = S(F₀) ⊓ L(F₀ - P_i)`. -/
theorem card_error_filter_inter_locatorStepSpace_eq (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') {y c e : ι → k}
    (hc : c ∈ goppaEvalCode hP hG) (hy : y = c + e) {fy : riemannRochSpace G'}
    (hfy : goppaEvalLinearMap hP hG' fy = y) {ℓ : ℕ}
    (hdeg1 : (F₀ + 1 • G).degree < Fintype.card ι)
    (hbot : riemannRochSpace (F₀ - errorDivisor P e) ≠ ⊥) :
    Nat.card {i : ι //
        e i ≠ 0 ∧
          locatorStepSpace P G G' fy.1 1 (F₀ - WeilDivisor.ofPoint (P i)) ⊓
              (⨅ m ∈ Finset.Icc 2 ℓ, locatorStepSpace P G G' fy.1 m F₀) =
            powerLocatorSpace P G G' fy.1 ℓ F₀ ⊓
              riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i))} ≤ genus k F := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let T₁ : Finset ι := Finset.univ.filter fun i ↦
    e i ≠ 0 ∧
      locatorStepSpace P G G' fy.1 1 (F₀ - WeilDivisor.ofPoint (P i)) ⊓
          (⨅ m ∈ Finset.Icc 2 ℓ, locatorStepSpace P G G' fy.1 m F₀) =
        powerLocatorSpace P G G' fy.1 ℓ F₀ ⊓
          riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i))
  let T₂ : Finset ι := Finset.univ.filter fun i ↦
    e i ≠ 0 ∧
      riemannRochSpace (F₀ - errorDivisor P e - WeilDivisor.ofPoint (P i)) =
        riemannRochSpace (F₀ - errorDivisor P e)
  have hT₁_sub_T₂ : T₁ ⊆ T₂ := by
    intro i hi
    obtain ⟨hei, heq⟩ := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei, ?_⟩
    by_contra hne
    have hlt := lt_of_le_of_ne
      (riemannRochSpace_mono (sub_le_self _ (WeilDivisor.ofPoint_nonneg (P i)))) hne
    obtain ⟨Γ, hΓmem, hΓnot⟩ := IsConcreteLE.exists_of_lt hlt
    have hΓS := riemannRochSpace_sub_errorDivisor_le_powerLocatorSpace hPinj hP hG hG' hGG' hc hy
      hfy ℓ F₀ hΓmem
    have hΓPi : Γ ∈ riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i)) :=
      riemannRochSpace_mono (sub_le_sub_left (ofPoint_le_errorDivisor e hei) F₀) hΓmem
    have hΓ_rhs : Γ ∈ powerLocatorSpace P G G' fy.1 ℓ F₀ ⊓
        riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i)) := ⟨hΓS, hΓPi⟩
    rw [← heq] at hΓ_rhs
    have hΓS₁ := (Submodule.mem_inf.mp hΓ_rhs).1
    rw [mem_locatorStepSpace_iff, pow_one] at hΓS₁
    obtain ⟨g, hg, h, hh, hgh⟩ := Submodule.mem_sup.mp hΓS₁.2
    obtain ⟨fc, fe, _, hfe, hfy_split, hfe_mem⟩ :=
      exists_error_section_sub_of_mem_code hPinj hP hG hG' hGG' hc hy hfy
    have hΓ₀ : Γ ∈ riemannRochSpace F₀ :=
      riemannRochSpace_mono (sub_le_self F₀ (errorDivisor_nonneg P e)) hΓmem
    have hΓfc : Γ * fc.1 ∈ riemannRochSpace (F₀ + 1 • G) := by
      rw [one_nsmul]; exact mul_mem_riemannRochSpace_add hΓ₀ fc.2
    have hΓfe : Γ * fe.1 ∈ riemannRochSpace (F₀ + 1 • G' - goppaEvalDivisor P) := by
      have hdiv : (F₀ - errorDivisor P e) + (G' - goppaEvalDivisor P + errorDivisor P e) =
          F₀ + 1 • G' - goppaEvalDivisor P := by rw [one_nsmul]; abel
      exact hdiv ▸ mul_mem_riemannRochSpace_add hΓmem hfe_mem
    have hg_le : g ∈ riemannRochSpace (F₀ + 1 • G) :=
      riemannRochSpace_mono
        (add_le_add (sub_le_self F₀ (WeilDivisor.ofPoint_nonneg (P i))) le_rfl) hg
    have hh_le : h ∈ riemannRochSpace (F₀ + 1 • G' - goppaEvalDivisor P) :=
      riemannRochSpace_mono (sub_le_sub_right
        (add_le_add (sub_le_self F₀ (WeilDivisor.ofPoint_nonneg (P i))) le_rfl) _) hh
    have hdisj := disjoint_riemannRochSpace_of_degree_lt hF hPinj hP hG hG' hGG' hdeg1
    have hdiff_mem : Γ * fe.1 - h ∈ riemannRochSpace (F₀ + 1 • G) ⊓
        riemannRochSpace (F₀ + 1 • G' - goppaEvalDivisor P) := by
      refine ⟨?_, sub_mem hΓfe hh_le⟩
      have hprod : Γ * fy.1 = Γ * fc.1 + Γ * fe.1 := by rw [hfy_split, mul_add]
      rw [show Γ * fe.1 - h = g - Γ * fc.1 by
        calc
          Γ * fe.1 - h = (Γ * fy.1 - Γ * fc.1) - h := by rw [hprod, add_sub_cancel_left]
          _ = (g + h - Γ * fc.1) - h := by rw [hgh]
          _ = g - Γ * fc.1 := by ring]
      exact sub_mem hg_le hΓfc
    rw [hdisj.eq_bot, Submodule.mem_bot, sub_eq_zero] at hdiff_mem
    have hΓfe_in : Γ * fe.1 ∈
        riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i) + 1 • G' - goppaEvalDivisor P) :=
      hdiff_mem ▸ hh
    have hΓne0 : Γ ≠ 0 := fun h0 ↦ hΓnot (h0 ▸ zero_mem _)
    have hord_Γ : (P i).ord Γ = -(F₀ - errorDivisor P e).coeff (P i) :=
      ord_eq_neg_coeff_of_not_mem_sub_ofPoint hΓmem hΓnot
    obtain ⟨hfene0, hord_fe, _⟩ := ord_and_valuation_eq_of_eval_ne_zero hP hG' hfe hei
    have hΓfene0 : Γ * fe.1 ≠ 0 := mul_ne_zero hΓne0 hfene0
    have hord_prod : (P i).ord (Γ * fe.1) = -F₀.coeff (P i) + 1 := by
      rw [(P i).ord_mul hΓne0 hfene0, hord_Γ, hord_fe, add_zero, WeilDivisor.coeff_sub,
        coeff_errorDivisor_apply hPinj e i]
      simp only [hei, ne_eq, not_false_eq_true, ↓reduceIte]
      ring
    have hval := mem_riemannRochSpace_iff.mp hΓfe_in (P i)
    rw [(P i).valuation_eq_exp_neg_ord hΓfene0, hord_prod, WithZero.exp_le_exp,
      WeilDivisor.coeff_sub, WeilDivisor.coeff_add, WeilDivisor.coeff_sub,
      WeilDivisor.coeff_nsmul, hG' i, mul_zero, add_zero, WeilDivisor.coeff_ofPoint_self,
      coeff_goppaEvalDivisor_apply hPinj i] at hval
    omega
  refine (Finset.card_le_card hT₁_sub_T₂).trans ?_
  by_cases hT₂ : T₂ = ∅
  · simp [hT₂]
  let Dtilde : Divisor k F := ∑ i ∈ T₂, WeilDivisor.ofPoint (P i)
  have hDtilde_nn : 0 ≤ Dtilde := Finset.sum_nonneg fun i _ ↦ WeilDivisor.ofPoint_nonneg (P i)
  have hRR_eq : riemannRochSpace (F₀ - errorDivisor P e) =
      riemannRochSpace (F₀ - errorDivisor P e - Dtilde) :=
    le_antisymm (fun x hx ↦ mem_riemannRochSpace_sub_sum_ofPoint hPinj hx fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2.2]; exact hx)
      (riemannRochSpace_mono (sub_le_self _ hDtilde_nn))
  have hdim_eq : (F₀ - errorDivisor P e).dim = (F₀ - errorDivisor P e - Dtilde).dim := by
    rw [Divisor.dim_def, Divisor.dim_def, hRR_eq]
  have hdim_pos : 0 < (F₀ - errorDivisor P e).dim := by
    by_contra h0
    have hdim0 : (F₀ - errorDivisor P e).dim = 0 := by omega
    rw [Divisor.dim_eq_zero_iff_riemannRochSpace_eq_bot hF] at hdim0
    exact hbot hdim0
  have hprop_ell := dim_sub_le_max_dim_sub_dim_add_one hF hex (A := F₀ - errorDivisor P e)
    hDtilde_nn
  rw [← hdim_eq] at hprop_ell
  have hDtilde_dim : Dtilde.dim ≤ 1 := by omega
  have hrr := degree_sub_genus_add_one_le_dim hF Dtilde
  have hDtilde_deg : Dtilde.degree = T₂.card := by rw [map_sum]; simp [Divisor.degree_ofPoint, hP]
  omega

/-- Specialization of `lem2` to `ℓ = 2`: at most `g` indices `i` with `e i ≠ 0` satisfy
`S₁(F₀ - P_i) ⊓ S₂(F₀) = S(F₀) ⊓ L(F₀ - P_i)`. -/
theorem card_error_filter_inter_locatorStepSpace_two_eq (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') {y c e : ι → k}
    (hc : c ∈ goppaEvalCode hP hG) (hy : y = c + e) {fy : riemannRochSpace G'}
    (hfy : goppaEvalLinearMap hP hG' fy = y) (hdeg1 : (F₀ + 1 • G).degree < Fintype.card ι)
    (hbot : riemannRochSpace (F₀ - errorDivisor P e) ≠ ⊥) :
    Nat.card {i : ι //
        e i ≠ 0 ∧
          locatorStepSpace P G G' fy.1 1 (F₀ - WeilDivisor.ofPoint (P i)) ⊓
              locatorStepSpace P G G' fy.1 2 F₀ =
            powerLocatorSpace P G G' fy.1 2 F₀ ⊓
              riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i))} ≤ genus k F := by
  have hIcc : Finset.Icc 2 2 = ({2} : Finset ℕ) := by decide
  simpa [hIcc] using card_error_filter_inter_locatorStepSpace_eq hF hex hPinj hP hG hG' hGG'
    hc hy hfy (ℓ := 2) hdeg1 hbot

private lemma powerLocatorSpace_eq_step_one_inf_tail {P : ι → Place k F} (G G' : Divisor k F)
    (fy : F) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (F₀ : Divisor k F) :
    powerLocatorSpace P G G' fy ℓ F₀ =
      locatorStepSpace P G G' fy 1 F₀ ⊓
        ⨅ m ∈ Finset.Icc 2 ℓ, locatorStepSpace P G G' fy m F₀ := by
  rw [powerLocatorSpace_eq_biInf_of_one_le P G G' fy hℓ F₀]
  have hIcc : Finset.Icc 1 ℓ = insert 1 (Finset.Icc 2 ℓ) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.iInf_insert]

/-- **Proposition `prop:chiave2`** (`ms.tex:658–673, 885–891`) for arbitrary `1 ≤ ℓ`: under
`L(F₀ - D_e) ≠ ⊥` and `deg F₀ ≤ d^* - g - 1`, either `S(F₀) = L(F₀ - D_e)` or there exists a
rational evaluation point `P i` such that `dim S(F₀ - P_i) + 2 ≤ dim S(F₀)`. -/
theorem powerLocatorSpace_eq_or_exists_finrank_drop (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') {y c e : ι → k}
    (hc : c ∈ goppaEvalCode hP hG) (hy : y = c + e) {fy : riemannRochSpace G'}
    (hfy : goppaEvalLinearMap hP hG' fy = y) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hbot : riemannRochSpace (F₀ - errorDivisor P e) ≠ ⊥)
    (hdegF₀ : F₀.degree ≤ designedDistance P G - (genus k F : ℤ) - 1) :
    Xor (powerLocatorSpace P G G' fy.1 ℓ F₀ = riemannRochSpace (F₀ - errorDivisor P e))
      (∃ i : ι,
        Module.finrank k (powerLocatorSpace P G G' fy.1 ℓ (F₀ - WeilDivisor.ofPoint (P i))) + 2 ≤
          Module.finrank k (powerLocatorSpace P G G' fy.1 ℓ F₀)) := by
  classical
  have hdeg1 : (F₀ + 1 • G).degree < Fintype.card ι := by
    rw [one_nsmul, map_add]
    rw [designedDistance_def] at hdegF₀
    omega
  rw [Xor]
  by_cases heq : powerLocatorSpace P G G' fy.1 ℓ F₀ = riemannRochSpace (F₀ - errorDivisor P e)
  · refine Or.inl ⟨heq, ?_⟩
    rintro ⟨i, hdrop⟩
    have hle := riemannRochSpace_sub_errorDivisor_le_powerLocatorSpace hPinj hP hG hG' hGG' hc hy
      hfy ℓ (F₀ - WeilDivisor.ofPoint (P i))
    have hfin1 : (F₀ - WeilDivisor.ofPoint (P i) - errorDivisor P e).dim ≤
        Module.finrank k (powerLocatorSpace P G G' fy.1 ℓ (F₀ - WeilDivisor.ofPoint (P i))) := by
      rw [Divisor.dim_def]
      have := finiteDimensional_powerLocatorSpace hF P G G' fy.1 ℓ (F₀ - WeilDivisor.ofPoint (P i))
      exact Submodule.finrank_mono hle
    have hsub_comm : F₀ - WeilDivisor.ofPoint (P i) - errorDivisor P e =
        (F₀ - errorDivisor P e) - WeilDivisor.ofPoint (P i) := sub_right_comm _ _ _
    have hdim_bd := (dim_sub_ofPoint_bounds hF (F₀ - errorDivisor P e) (hP i)).1
    rw [← hsub_comm] at hdim_bd
    have hfin2 : Module.finrank k (powerLocatorSpace P G G' fy.1 ℓ F₀) =
        (F₀ - errorDivisor P e).dim := by rw [heq, Divisor.dim_def]
    omega
  · refine Or.inr ⟨?_, heq⟩
    have hne : riemannRochSpace (F₀ - errorDivisor P e) ≠ powerLocatorSpace P G G' fy.1 ℓ F₀ :=
      fun h ↦ heq h.symm
    obtain ⟨_, hcard1⟩ := bridge_deg_nonneg_and_filter_card_le hF hPinj hP hG hG' hGG' hc hy
      hfy hℓ hne
    have hcard2 := card_error_filter_inter_locatorStepSpace_eq hF hex hPinj hP hG hG' hGG' hc hy
      hfy (ℓ := ℓ) hdeg1 hbot
    let E : Finset ι := Finset.univ.filter fun i ↦ e i ≠ 0
    let B₁ : Finset ι := Finset.univ.filter fun i ↦
      e i ≠ 0 ∧
        powerLocatorSpace P G G' fy.1 ℓ F₀ ≤ riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i))
    let B₂ : Finset ι := Finset.univ.filter fun i ↦
      e i ≠ 0 ∧
        locatorStepSpace P G G' fy.1 1 (F₀ - WeilDivisor.ofPoint (P i)) ⊓
            (⨅ m ∈ Finset.Icc 2 ℓ, locatorStepSpace P G G' fy.1 m F₀) =
          powerLocatorSpace P G G' fy.1 ℓ F₀ ⊓ riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i))
    have hE_deg : (errorDivisor P e).degree = E.card := by
      rw [degree_errorDivisor hP, ← support_card_eq_hammingNorm]
    have hlt_card : (B₁ ∪ B₂).card < E.card := by
      have hle_u := Finset.card_union_le B₁ B₂
      have h1 : (B₁.card : ℤ) ≤ (F₀ + errorDivisor P e).degree - designedDistance P G := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard1
        exact hcard1
      have h2 : (B₂.card : ℤ) ≤ genus k F := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard2
        exact_mod_cast hcard2
      rw [map_add, hE_deg] at h1
      omega
    have hsub_u : B₁ ∪ B₂ ⊆ E := Finset.union_subset
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩)
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hsub_u]; omega)
    rw [Finset.mem_sdiff, Finset.mem_union] at hi
    have hei : e i ≠ 0 := (Finset.mem_filter.mp hi.1).2
    have hnot1 : ¬ powerLocatorSpace P G G' fy.1 ℓ F₀ ≤
        riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i)) := fun h ↦
      hi.2 (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei, h⟩))
    have hnot2 :
        locatorStepSpace P G G' fy.1 1 (F₀ - WeilDivisor.ofPoint (P i)) ⊓
            (⨅ m ∈ Finset.Icc 2 ℓ, locatorStepSpace P G G' fy.1 m F₀) ≠
          powerLocatorSpace P G G' fy.1 ℓ F₀ ⊓
            riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i)) := fun h ↦
      hi.2 (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei, h⟩))
    let A := powerLocatorSpace P G G' fy.1 ℓ (F₀ - WeilDivisor.ofPoint (P i))
    let M := locatorStepSpace P G G' fy.1 1 (F₀ - WeilDivisor.ofPoint (P i)) ⊓
      (⨅ m ∈ Finset.Icc 2 ℓ, locatorStepSpace P G G' fy.1 m F₀)
    let C := powerLocatorSpace P G G' fy.1 ℓ F₀ ⊓
      riemannRochSpace (F₀ - WeilDivisor.ofPoint (P i))
    let D := powerLocatorSpace P G G' fy.1 ℓ F₀
    have hAM : A ≤ M := by
      rw [show A = locatorStepSpace P G G' fy.1 1 (F₀ - WeilDivisor.ofPoint (P i)) ⊓
          ⨅ m ∈ Finset.Icc 2 ℓ, locatorStepSpace P G G' fy.1 m (F₀ - WeilDivisor.ofPoint (P i))
        from powerLocatorSpace_eq_step_one_inf_tail G G' fy.1 hℓ _]
      exact inf_le_inf_left _
        (iInf₂_mono fun _ _ ↦ locatorStepSpace_mono (sub_le_self F₀ (WeilDivisor.ofPoint_nonneg _)))
    have hMC : M ≤ C := le_inf
      (by
        rw [powerLocatorSpace_eq_step_one_inf_tail G G' fy.1 hℓ F₀]
        exact inf_le_inf_right _
          (locatorStepSpace_mono (sub_le_self F₀ (WeilDivisor.ofPoint_nonneg _))))
      (inf_le_left.trans (locatorStepSpace_le_riemannRochSpace _ _ _ _ _ _))
    have := finiteDimensional_powerLocatorSpace hF P G G' fy.1 ℓ F₀
    have hC_fin : FiniteDimensional k C :=
      Module.Finite.of_injective (Submodule.inclusion inf_le_left)
        (Submodule.inclusion_injective inf_le_left)
    have hM_fin : FiniteDimensional k M :=
      Module.Finite.of_injective (Submodule.inclusion (hMC.trans inf_le_left))
        (Submodule.inclusion_injective (hMC.trans inf_le_left))
    have hfin1 : Module.finrank k A ≤ Module.finrank k M := Submodule.finrank_mono hAM
    have hfin2 : Module.finrank k M < Module.finrank k C :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hMC hnot2)
    have hfin3 : Module.finrank k C < Module.finrank k D :=
      Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne inf_le_left fun h ↦ hnot1 (by change D ≤ _; rw [← h]; exact inf_le_right))
    dsimp only [A, D] at hfin1 hfin3
    exact ⟨i, by omega⟩

/-- Specialization of `prop:chiave2` to `ℓ = 2` (`ms.tex:658–673`). -/
theorem powerLocatorSpace_two_eq_or_exists_finrank_drop (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') {y c e : ι → k}
    (hc : c ∈ goppaEvalCode hP hG) (hy : y = c + e) {fy : riemannRochSpace G'}
    (hfy : goppaEvalLinearMap hP hG' fy = y)
    (hbot : riemannRochSpace (F₀ - errorDivisor P e) ≠ ⊥)
    (hdegF₀ : F₀.degree ≤ designedDistance P G - (genus k F : ℤ) - 1) :
    Xor (powerLocatorSpace P G G' fy.1 2 F₀ = riemannRochSpace (F₀ - errorDivisor P e))
      (∃ i : ι,
        Module.finrank k (powerLocatorSpace P G G' fy.1 2 (F₀ - WeilDivisor.ofPoint (P i))) + 2 ≤
          Module.finrank k (powerLocatorSpace P G G' fy.1 2 F₀)) :=
  powerLocatorSpace_eq_or_exists_finrank_drop hF hex hPinj hP hG hG' hGG' hc hy hfy (by decide)
    hbot hdegF₀

end LocatorInclusionAndChiave

/-! ### Part 2: `appart` Criterion, Empirical 3-Drop, and Decoding Radius (`thm:dec_rad`) -/

section EmpiricalBehaviorAndDecodingRadius

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]

/-- **Remark `appart`** (`ms.tex:677–696`): for `Λ ∈ S₁(F₀ - P₀) ⊓ S₂(F₀)` with
`Λ * fy = g + h` (`g ∈ L(F₀ - P₀ + G)`, `h ∈ L(F₀ - P₀ + G' - D)`), we have `g * fe ∈ L(F₀ - P₀ +
2 • G' - D + D_e)` and `Λ ∈ S₂(F₀ - P₀) ↔ g * fe ∈ L(F₀ - P₀ + 2 • G) ⊔ L(F₀ - P₀ + 2 • G' - D)`. -/
theorem mem_locatorStepSpace_two_sub_ofPoint_iff {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F} (hG' : ∀ i, G'.coeff (P i) = 0)
    (hGG' : G ≤ G') {fc : riemannRochSpace G} {fe : riemannRochSpace G'} {e : ι → k}
    (hfe : goppaEvalLinearMap hP hG' fe = e) {fy : F} (hfy_eq : fy = fc.1 + fe.1)
    (P₀ : Place k F) {Λ g h : F}
    (hΛ : Λ ∈ locatorStepSpace P G G' fy 1 (F₀ - WeilDivisor.ofPoint P₀) ⊓
      locatorStepSpace P G G' fy 2 F₀)
    (hg : g ∈ riemannRochSpace (F₀ - WeilDivisor.ofPoint P₀ + G))
    (hh : h ∈ riemannRochSpace (F₀ - WeilDivisor.ofPoint P₀ + G' - goppaEvalDivisor P))
    (hΛ_split : Λ * fy = g + h) :
    g * fe.1 ∈ riemannRochSpace
        (F₀ - WeilDivisor.ofPoint P₀ + 2 • G' - goppaEvalDivisor P + errorDivisor P e) ∧
      (Λ ∈ locatorStepSpace P G G' fy 2 (F₀ - WeilDivisor.ofPoint P₀) ↔
        g * fe.1 ∈ riemannRochSpace (F₀ - WeilDivisor.ofPoint P₀ + 2 • G) ⊔
          riemannRochSpace (F₀ - WeilDivisor.ofPoint P₀ + 2 • G' - goppaEvalDivisor P)) := by
  have hfe_mem : fe.1 ∈ riemannRochSpace (G' - goppaEvalDivisor P + errorDivisor P e) :=
    mem_riemannRochSpace_sub_add_errorDivisor hPinj hP hG' hfe
  have hG'mem : g ∈ riemannRochSpace (F₀ - WeilDivisor.ofPoint P₀ + G') :=
    riemannRochSpace_mono (add_le_add_right hGG' _) hg
  have hg_fe : g * fe.1 ∈ riemannRochSpace
      (F₀ - WeilDivisor.ofPoint P₀ + 2 • G' - goppaEvalDivisor P + errorDivisor P e) := by
    have hdiv : (F₀ - WeilDivisor.ofPoint P₀ + G') +
          (G' - goppaEvalDivisor P + errorDivisor P e) =
        F₀ - WeilDivisor.ofPoint P₀ + 2 • G' - goppaEvalDivisor P + errorDivisor P e := by
      rw [two_nsmul]; abel
    exact hdiv ▸ mul_mem_riemannRochSpace_add hG'mem hfe_mem
  have hg_fc : g * fc.1 ∈ riemannRochSpace (F₀ - WeilDivisor.ofPoint P₀ + 2 • G) := by
    have hdiv : (F₀ - WeilDivisor.ofPoint P₀ + G) + G = F₀ - WeilDivisor.ofPoint P₀ + 2 • G := by
      rw [two_nsmul]; abel
    exact hdiv ▸ mul_mem_riemannRochSpace_add hg fc.2
  have hh_fc : h * fc.1 ∈
      riemannRochSpace (F₀ - WeilDivisor.ofPoint P₀ + 2 • G' - goppaEvalDivisor P) := by
    have hdiv : (F₀ - WeilDivisor.ofPoint P₀ + G' - goppaEvalDivisor P) + G' =
        F₀ - WeilDivisor.ofPoint P₀ + 2 • G' - goppaEvalDivisor P := by
      rw [two_nsmul]; abel
    exact hdiv ▸ mul_mem_riemannRochSpace_add hh (riemannRochSpace_mono hGG' fc.2)
  have hh_fe : h * fe.1 ∈
      riemannRochSpace (F₀ - WeilDivisor.ofPoint P₀ + 2 • G' - goppaEvalDivisor P) := by
    have hdiv : (F₀ - WeilDivisor.ofPoint P₀ + G' - goppaEvalDivisor P) + G' =
        F₀ - WeilDivisor.ofPoint P₀ + 2 • G' - goppaEvalDivisor P := by
      rw [two_nsmul]; abel
    exact hdiv ▸ mul_mem_riemannRochSpace_add hh fe.2
  have hsum3 : g * fc.1 + h * fc.1 + h * fe.1 ∈
      riemannRochSpace (F₀ - WeilDivisor.ofPoint P₀ + 2 • G) ⊔
        riemannRochSpace (F₀ - WeilDivisor.ofPoint P₀ + 2 • G' - goppaEvalDivisor P) :=
    add_mem (add_mem (Submodule.mem_sup_left hg_fc) (Submodule.mem_sup_right hh_fc))
      (Submodule.mem_sup_right hh_fe)
  have hprod : Λ * fy ^ 2 = (g * fc.1 + h * fc.1 + h * fe.1) + g * fe.1 := by
    calc
      Λ * fy ^ 2 = (Λ * fy) * fy := by ring
      _ = (g + h) * (fc.1 + fe.1) := by rw [hΛ_split, hfy_eq]
      _ = (g * fc.1 + h * fc.1 + h * fe.1) + g * fe.1 := by ring
  have hΛ₀ : Λ ∈ riemannRochSpace (F₀ - WeilDivisor.ofPoint P₀) :=
    (mem_locatorStepSpace_iff.mp hΛ.1).1
  refine ⟨hg_fe, ?_⟩
  rw [mem_locatorStepSpace_iff, and_iff_right hΛ₀, hprod, Submodule.add_mem_iff_right _ hsum3]

/-- Equivalence of `S₁(F₀ - P₀) ⊓ S₂(F₀ - P₀) = S₁(F₀ - P₀) ⊓ S₂(F₀)` with the `g * fe`
splitting criterion across all `Λ ∈ S₁(F₀ - P₀) ⊓ S₂(F₀)` (`ms.tex:694–695`). -/
theorem inter_locatorStepSpace_two_sub_ofPoint_eq_iff {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F}
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G') {fc : riemannRochSpace G}
    {fe : riemannRochSpace G'} {e : ι → k} (hfe : goppaEvalLinearMap hP hG' fe = e)
    {fy : F} (hfy_eq : fy = fc.1 + fe.1) (P₀ : Place k F) :
    locatorStepSpace P G G' fy 1 (F₀ - WeilDivisor.ofPoint P₀) ⊓
        locatorStepSpace P G G' fy 2 (F₀ - WeilDivisor.ofPoint P₀) =
      locatorStepSpace P G G' fy 1 (F₀ - WeilDivisor.ofPoint P₀) ⊓
        locatorStepSpace P G G' fy 2 F₀ ↔
      ∀ (Λ g h : F),
        Λ ∈ locatorStepSpace P G G' fy 1 (F₀ - WeilDivisor.ofPoint P₀) ⊓
          locatorStepSpace P G G' fy 2 F₀ →
        g ∈ riemannRochSpace (F₀ - WeilDivisor.ofPoint P₀ + G) →
        h ∈ riemannRochSpace (F₀ - WeilDivisor.ofPoint P₀ + G' - goppaEvalDivisor P) →
        Λ * fy = g + h →
        g * fe.1 ∈ riemannRochSpace (F₀ - WeilDivisor.ofPoint P₀ + 2 • G) ⊔
          riemannRochSpace (F₀ - WeilDivisor.ofPoint P₀ + 2 • G' - goppaEvalDivisor P) := by
  refine ⟨fun heq Λ g h hΛ hg hh hsplit ↦ ?_, fun hall ↦ ?_⟩
  · have hmem : Λ ∈ locatorStepSpace P G G' fy 1 (F₀ - WeilDivisor.ofPoint P₀) ⊓
        locatorStepSpace P G G' fy 2 (F₀ - WeilDivisor.ofPoint P₀) := by rwa [heq]
    exact (mem_locatorStepSpace_two_sub_ofPoint_iff hPinj hP hG' hGG' hfe hfy_eq P₀ hΛ hg hh
      hsplit).2.mp hmem.2
  · refine le_antisymm
      (inf_le_inf_left _ (locatorStepSpace_mono (sub_le_self _ (WeilDivisor.ofPoint_nonneg P₀))))
      fun Λ hΛ ↦ ⟨hΛ.1, ?_⟩
    have hS1 := (mem_locatorStepSpace_iff.mp hΛ.1).2
    obtain ⟨g, hg, h, hh, hsplit⟩ := Submodule.mem_sup.mp (by simpa [one_nsmul] using hS1)
    exact (mem_locatorStepSpace_two_sub_ofPoint_iff hPinj hP hG' hGG' hfe hfy_eq P₀ hΛ hg hh
      hsplit.symm).2.mpr (hall Λ g h hΛ hg hh hsplit.symm)

/-- **Empirical 3-drop** (`ms.tex:716–722`): when the three natural inclusions for `S(F₀ - P₀)` are
strict, `dim S(F₀ - P₀) + 3 ≤ dim S(F₀)`. -/
theorem finrank_powerLocatorSpace_two_add_three_le_of_strict (hF : IsFunctionField k F)
    {P : ι → Place k F} {F₀ G G' : Divisor k F} {fy : F} (P₀ : Place k F)
    (h1 : locatorStepSpace P G G' fy 1 (F₀ - WeilDivisor.ofPoint P₀) ⊓
        locatorStepSpace P G G' fy 2 (F₀ - WeilDivisor.ofPoint P₀) <
      locatorStepSpace P G G' fy 1 (F₀ - WeilDivisor.ofPoint P₀) ⊓
        locatorStepSpace P G G' fy 2 F₀)
    (h2 : locatorStepSpace P G G' fy 1 (F₀ - WeilDivisor.ofPoint P₀) ⊓
        locatorStepSpace P G G' fy 2 F₀ <
      powerLocatorSpace P G G' fy 2 F₀ ⊓ riemannRochSpace (F₀ - WeilDivisor.ofPoint P₀))
    (h3 : powerLocatorSpace P G G' fy 2 F₀ ⊓ riemannRochSpace (F₀ - WeilDivisor.ofPoint P₀) <
      powerLocatorSpace P G G' fy 2 F₀) :
    Module.finrank k (powerLocatorSpace P G G' fy 2 (F₀ - WeilDivisor.ofPoint P₀)) + 3 ≤
      Module.finrank k (powerLocatorSpace P G G' fy 2 F₀) := by
  have := finiteDimensional_powerLocatorSpace hF P G G' fy 2 F₀
  have hCD : powerLocatorSpace P G G' fy 2 F₀ ⊓ riemannRochSpace (F₀ - WeilDivisor.ofPoint P₀) ≤
      powerLocatorSpace P G G' fy 2 F₀ := inf_le_left
  have hC_fin : FiniteDimensional k
      ↥(powerLocatorSpace P G G' fy 2 F₀ ⊓ riemannRochSpace (F₀ - WeilDivisor.ofPoint P₀)) :=
    Module.Finite.of_injective (Submodule.inclusion hCD) (Submodule.inclusion_injective hCD)
  have hM_fin : FiniteDimensional k
      ↥(locatorStepSpace P G G' fy 1 (F₀ - WeilDivisor.ofPoint P₀) ⊓
          locatorStepSpace P G G' fy 2 F₀) :=
    Module.Finite.of_injective (Submodule.inclusion (h2.le.trans hCD))
      (Submodule.inclusion_injective (h2.le.trans hCD))
  have hf1 := Submodule.finrank_lt_finrank_of_lt h1
  have hf2 := Submodule.finrank_lt_finrank_of_lt h2
  have hf3 := Submodule.finrank_lt_finrank_of_lt h3
  rw [powerLocatorSpace_two (F₀ := F₀ - WeilDivisor.ofPoint P₀)]
  omega

/-- Under `dim S(F₀ - P₀) + 3 ≤ dim S(F₀)`, the dimension gap satisfies
`Δ(F₀ - P₀) + 2 ≤ Δ(F₀)` (`ms.tex:753–754`). -/
theorem locatorGap_sub_ofPoint_add_two_le (hF : IsFunctionField k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {F₀ G G' : Divisor k F}
    (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    {y c e : ι → k} (hc : c ∈ goppaEvalCode hP hG) (hy : y = c + e)
    {fy : riemannRochSpace G'} (hfy : goppaEvalLinearMap hP hG' fy = y) (P₀ : Place k F)
    (hP₀ : P₀.degree = 1) {ℓ : ℕ}
    (hdrop : Module.finrank k (powerLocatorSpace P G G' fy.1 ℓ (F₀ - WeilDivisor.ofPoint P₀)) + 3 ≤
      Module.finrank k (powerLocatorSpace P G G' fy.1 ℓ F₀)) :
    locatorGap P G G' fy.1 e ℓ (F₀ - WeilDivisor.ofPoint P₀) + 2 ≤
      locatorGap P G G' fy.1 e ℓ F₀ := by
  have := finiteDimensional_powerLocatorSpace hF P G G' fy.1 ℓ F₀
  have := finiteDimensional_powerLocatorSpace hF P G G' fy.1 ℓ (F₀ - WeilDivisor.ofPoint P₀)
  have hdim1 : (F₀ - errorDivisor P e).dim ≤
      Module.finrank k (powerLocatorSpace P G G' fy.1 ℓ F₀) := by
    rw [Divisor.dim_def]
    exact Submodule.finrank_mono
      (riemannRochSpace_sub_errorDivisor_le_powerLocatorSpace hPinj hP hG hG' hGG' hc hy hfy ℓ F₀)
  have hdim2 : (F₀ - WeilDivisor.ofPoint P₀ - errorDivisor P e).dim ≤
      Module.finrank k (powerLocatorSpace P G G' fy.1 ℓ (F₀ - WeilDivisor.ofPoint P₀)) := by
    rw [Divisor.dim_def]
    exact Submodule.finrank_mono
      (riemannRochSpace_sub_errorDivisor_le_powerLocatorSpace hPinj hP hG hG' hGG' hc hy hfy ℓ
        (F₀ - WeilDivisor.ofPoint P₀))
  have hbd := (dim_sub_ofPoint_bounds hF (F₀ - errorDivisor P e) hP₀).1
  rw [← sub_right_comm F₀ (WeilDivisor.ofPoint P₀) (errorDivisor P e)] at hbd
  rw [locatorGap_def, locatorGap_def]
  omega

/-- Error recovery from any nonzero `Λ ∈ L(F_m - D_e)` (`ms.tex:350–360, 710`):
`(projErrorSummand hZ ⟨Λ * fy, ...⟩ : F) / Λ = fe` and `ev_P(fy - fe) = c`. -/
theorem recoverErrorSection_of_mem_sub_errorDivisor {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {Fm G G' : Divisor k F}
    (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0) {fc : riemannRochSpace G}
    {fe : riemannRochSpace G'} {c e : ι → k} (hfc : goppaEvalLinearMap hP hG fc = c)
    (hfe : goppaEvalLinearMap hP hG' fe = e) {fy : riemannRochSpace G'}
    (hfy_eq : fy.1 = fc.1 + fe.1) {Z : Submodule k F}
    (hZ : IsAmbientSplitting P Fm G G' 1 Z) {Λ : F}
    (hΛ : Λ ∈ riemannRochSpace (Fm - errorDivisor P e)) (hΛ0 : Λ ≠ 0) :
    let hprod : Λ * fy.1 ∈ riemannRochSpace (Fm + 1 • G') := by
      rw [one_nsmul]
      exact mul_mem_riemannRochSpace_add
        (riemannRochSpace_mono (sub_le_self Fm (errorDivisor_nonneg P e)) hΛ) fy.2
    (projErrorSummand hZ ⟨Λ * fy.1, hprod⟩ : F) / Λ = fe.1 ∧
      goppaEvalLinearMap hP hG' (fy - fe) = c := by
  have hfe_mem := mem_riemannRochSpace_sub_add_errorDivisor hPinj hP hG' hfe
  have hΛ₀ := riemannRochSpace_mono (sub_le_self Fm (errorDivisor_nonneg P e)) hΛ
  have hprod : Λ * fy.1 ∈ riemannRochSpace (Fm + 1 • G') := by
    rw [one_nsmul]; exact mul_mem_riemannRochSpace_add hΛ₀ fy.2
  have hΛfc : Λ * fc.1 ∈ riemannRochSpace (Fm + 1 • G) := by
    rw [one_nsmul]; exact mul_mem_riemannRochSpace_add hΛ₀ fc.2
  have hΛfe : Λ * fe.1 ∈ riemannRochSpace (Fm + 1 • G' - goppaEvalDivisor P) := by
    have hdiv : (Fm - errorDivisor P e) + (G' - goppaEvalDivisor P + errorDivisor P e) =
        Fm + 1 • G' - goppaEvalDivisor P := by rw [one_nsmul]; abel
    exact hdiv ▸ mul_mem_riemannRochSpace_add hΛ hfe_mem
  have hproj := projErrorSummand_eq_of_add hZ hprod hΛfc hΛfe (by rw [hfy_eq, mul_add])
  refine ⟨by rw [hproj, mul_div_cancel_left₀ _ hΛ0], ?_⟩
  ext i
  rw [map_sub, Pi.sub_apply, goppaEvalLinearMap_apply, goppaEvalLinearMap_apply]
  have hval : fy.1 - fe.1 = fc.1 := by rw [hfy_eq]; ring
  have hfc_eq : (⟨fy.1, mem_integers_of_mem_riemannRochSpace (hG' i) fy.2⟩ : (P i).integers) -
      ⟨fe.1, mem_integers_of_mem_riemannRochSpace (hG' i) fe.2⟩ =
      ⟨fc.1, mem_integers_of_mem_riemannRochSpace (hG i) fc.2⟩ :=
    Subtype.ext hval
  rw [← map_sub, hfc_eq, ← goppaEvalLinearMap_apply hP hG fc i, hfc]

omit [Fintype ι] in
private lemma degree_list_sum_ofPoint (P : ι → Place k F) (hP : ∀ i, (P i).degree = 1)
    (s : List ι) :
    Divisor.degree (s.map fun i ↦ WeilDivisor.ofPoint (P i)).sum = s.length := by
  induction s with
  | nil => simp
  | cons i s ih =>
    simp only [List.map_cons, List.sum_cons, map_add, ih, List.length_cons, Nat.cast_succ]
    rw [Divisor.degree_ofPoint, hP]
    ring

/-- **Theorem `thm:dec_rad` (a) — termination in `≤ g` steps** (`ms.tex:738–758`): under
`deg F₀ = t + 2g`, `t ≤ d^* - 3g - 1`, `Δ₀ ≤ 2g`, and the empirical 3-drop property, the
adaptation terminates in `m ≤ g` steps with `S(F_m) = L(F_m - D_e)` and `L(F_m - D_e) ≠ ⊥`,
recovering `fe` and `fc`. -/
theorem powerDecodingTwo_termination_of_empirical_drop [DecidableEq k] (hF : IsFunctionField k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {F₀ G G' : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0)
    (hGG' : G ≤ G') {fc : riemannRochSpace G} {fe : riemannRochSpace G'} {y c e : ι → k}
    (hfc : goppaEvalLinearMap hP hG fc = c) (hfe : goppaEvalLinearMap hP hG' fe = e)
    (hy : y = c + e) {fy : riemannRochSpace G'} (hfy_eq : fy.1 = fc.1 + fe.1)
    {t : ℕ} (he : hammingNorm e = t) (hF₀deg : F₀.degree = (t : ℤ) + 2 * (genus k F : ℤ))
    (ht : (t : ℤ) ≤ designedDistance P G - 3 * (genus k F : ℤ) - 1)
    (hgap : locatorGap P G G' fy.1 e 2 F₀ ≤ 2 * genus k F)
    (hemp : ∀ F' : Divisor k F,
      (∃ s : List ι, s.length < genus k F ∧
        F' = F₀ - (s.map fun i ↦ WeilDivisor.ofPoint (P i)).sum) →
      powerLocatorSpace P G G' fy.1 2 F' ≠ riemannRochSpace (F' - errorDivisor P e) →
      ∃ i : ι,
        Module.finrank k (powerLocatorSpace P G G' fy.1 2 (F' - WeilDivisor.ofPoint (P i))) + 3 ≤
          Module.finrank k (powerLocatorSpace P G G' fy.1 2 F')) :
    ∃ (s : List ι), s.length ≤ genus k F ∧
      let Fm := F₀ - (s.map fun i ↦ WeilDivisor.ofPoint (P i)).sum
      powerLocatorSpace P G G' fy.1 2 Fm = riemannRochSpace (Fm - errorDivisor P e) ∧
      riemannRochSpace (Fm - errorDivisor P e) ≠ ⊥ ∧
      ∃ (Z : Submodule k F) (hZ : IsAmbientSplitting P Fm G G' 1 Z) (Λ : F),
        Λ ∈ powerLocatorSpace P G G' fy.1 2 Fm ∧ Λ ≠ 0 ∧
        (∃ hprod : Λ * fy.1 ∈ riemannRochSpace (Fm + 1 • G'),
          (projErrorSummand hZ ⟨Λ * fy.1, hprod⟩ : F) / Λ = fe.1) ∧
        goppaEvalLinearMap hP hG' (fy - fe) = c := by
  classical
  have hc : c ∈ goppaEvalCode hP hG := mem_goppaEvalCode_iff.mpr ⟨fc, hfc⟩
  have hfy : goppaEvalLinearMap hP hG' fy = y := by
    ext i
    rw [goppaEvalLinearMap_apply]
    have hfy_val : (⟨fy.1, mem_integers_of_mem_riemannRochSpace (hG' i) fy.2⟩ : (P i).integers) =
        ⟨fc.1, mem_integers_of_mem_riemannRochSpace (hG i) fc.2⟩ +
          ⟨fe.1, mem_integers_of_mem_riemannRochSpace (hG' i) fe.2⟩ := Subtype.ext hfy_eq
    rw [hfy_val, map_add, ← goppaEvalLinearMap_apply hP hG fc i,
      ← goppaEvalLinearMap_apply hP hG' fe i, hfc, hfe, hy, Pi.add_apply]
  have hstep : ∀ m : ℕ, m ≤ genus k F →
      ∃ s : List ι, s.length ≤ m ∧
        let Fm := F₀ - (s.map fun i ↦ WeilDivisor.ofPoint (P i)).sum
        (powerLocatorSpace P G G' fy.1 2 Fm = riemannRochSpace (Fm - errorDivisor P e) ∨
          (s.length = m ∧
            locatorGap P G G' fy.1 e 2 Fm + 2 * m ≤ locatorGap P G G' fy.1 e 2 F₀)) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨[], rfl.le, Or.inr ⟨rfl, by simp⟩⟩
    | succ m ih =>
      intro hm1
      obtain ⟨s, hslen, ih_prop⟩ := ih (Nat.le_of_succ_le hm1)
      rcases ih_prop with heq | ⟨rfl, hgap_m⟩
      · exact ⟨s, hslen.trans (Nat.le_succ m), Or.inl heq⟩
      · by_cases heq : powerLocatorSpace P G G' fy.1 2
            (F₀ - (s.map fun i ↦ WeilDivisor.ofPoint (P i)).sum) =
            riemannRochSpace
              (F₀ - (s.map fun i ↦ WeilDivisor.ofPoint (P i)).sum - errorDivisor P e)
        · exact ⟨s, Nat.le_succ _, Or.inl heq⟩
        · obtain ⟨i, hdrop⟩ := hemp _ ⟨s, by omega, rfl⟩ heq
          refine ⟨i :: s, le_rfl, Or.inr ⟨by simp, ?_⟩⟩
          have hsub_eq : F₀ - ((i :: s).map fun j ↦ WeilDivisor.ofPoint (P j)).sum =
              (F₀ - (s.map fun j ↦ WeilDivisor.ofPoint (P j)).sum) - WeilDivisor.ofPoint (P i) := by
            simp only [List.map_cons, List.sum_cons]; abel
          rw [hsub_eq]
          have hgap1 := locatorGap_sub_ofPoint_add_two_le hF hPinj hP hG hG' hGG' hc hy hfy
            (P i) (hP i) hdrop
          omega
  obtain ⟨s, hslen, hfin⟩ := hstep (genus k F) le_rfl
  let Fm := F₀ - (s.map fun i ↦ WeilDivisor.ofPoint (P i)).sum
  have hS_eq : powerLocatorSpace P G G' fy.1 2 Fm = riemannRochSpace (Fm - errorDivisor P e) := by
    rcases hfin with heq | ⟨hslen_eq, hgap_g⟩
    · exact heq
    · have hgap0 : locatorGap P G G' fy.1 e 2 Fm = 0 := by
        dsimp only [Fm] at *
        omega
      exact (locatorGap_eq_zero_iff hF (riemannRochSpace_sub_errorDivisor_le_powerLocatorSpace
        hPinj hP hG hG' hGG' hc hy hfy 2 Fm)).mp hgap0
  have hsum_deg := degree_list_sum_ofPoint P hP s
  have hdim_pos : 1 ≤ (Fm - errorDivisor P e).dim := by
    have hrr := degree_sub_genus_add_one_le_dim hF (Fm - errorDivisor P e)
    rw [map_sub, map_sub, hF₀deg, hsum_deg, degree_errorDivisor hP, he] at hrr
    omega
  have hbot : riemannRochSpace (Fm - errorDivisor P e) ≠ ⊥ :=
    (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF _).mp hdim_pos
  have hsum_nn : 0 ≤ (s.map fun i ↦ WeilDivisor.ofPoint (P i)).sum :=
    List.sum_nonneg fun x hx ↦ by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      exact WeilDivisor.ofPoint_nonneg (P j)
  have hdeg_Fm : (Fm + 1 • G).degree < Fintype.card ι := by
    have hle_deg : Fm.degree ≤ F₀.degree := Divisor.degree_le_of_le (sub_le_self F₀ hsum_nn)
    rw [one_nsmul, map_add]
    rw [designedDistance_def] at ht
    omega
  obtain ⟨Z, hZ⟩ := exists_ambientSplitting hF hPinj hP hG hG' hGG' hdeg_Fm
  obtain ⟨Λ, hΛmem, hΛ0⟩ := (Submodule.ne_bot_iff _).mp hbot
  obtain ⟨hrec, hfc_eq⟩ := recoverErrorSection_of_mem_sub_errorDivisor hPinj hP hG hG' hfc hfe
    hfy_eq hZ hΛmem hΛ0
  exact ⟨s, hslen, hS_eq, hbot, Z, hZ, Λ, hS_eq ▸ hΛmem, hΛ0, ⟨_, hrec⟩, hfc_eq⟩

/-- **Theorem `thm:dec_rad` (b) — necessary decoding-radius bound** (`ms.tex:738–777`): when
`deg F₀ = t + 2g`, `deg(F₀ + 2G) < n`, `g - 1 ≤ deg G`, `ℓ(W + D - G') = 0`, and `Δ₀ ≤ 2g`, we
have `3t ≤ 2n - 3 deg G - 2`. -/
theorem powerDecodingTwo_decoding_radius_bound [DecidableEq k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {W F₀ G G' : Divisor k F}
    (hW : W.IsRiemannRochDivisor (genus k F)) (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    (hdimG' : (W + goppaEvalDivisor P - G').dim = 0) {fy : riemannRochSpace G'}
    {e : ι → k} {t : ℕ} (he : hammingNorm e = t)
    (hF₀deg : F₀.degree = (t : ℤ) + 2 * (genus k F : ℤ))
    (hdeg2 : (F₀ + 2 • G).degree < Fintype.card ι)
    (hGdeg : (genus k F : ℤ) - 1 ≤ G.degree)
    (hgap : locatorGap P G G' fy.1 e 2 F₀ ≤ 2 * genus k F) :
    3 * (t : ℤ) ≤ 2 * (Fintype.card ι : ℤ) - 3 * G.degree - 2 := by
  classical
  by_cases ht0 : t = 0
  · rw [ht0] at hF₀deg ⊢
    rw [map_add, map_nsmul, nsmul_eq_mul, hF₀deg] at hdeg2
    have hn0 : (0 : ℤ) ≤ Fintype.card ι := Nat.cast_nonneg _
    by_cases hGnn : 0 ≤ G.degree
    · omega
    · have hg0 : genus k F = 0 := by omega
      rw [hg0] at hGdeg hdeg2
      omega
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
    have htn : t ≤ Fintype.card ι := by
      rw [← he, ← support_card_eq_hammingNorm]
      exact Finset.card_filter_le Finset.univ _
    have hn1 : 1 ≤ Fintype.card ι := by omega
    have hdeg1 : (F₀ + 1 • G).degree < Fintype.card ι := by
      rw [one_nsmul, map_add]
      rw [map_add, map_nsmul, nsmul_eq_mul] at hdeg2
      by_cases hGnn : 0 ≤ G.degree
      · omega
      · have hg0 : genus k F = 0 := by omega
        rw [hF₀deg, hg0]
        omega
    obtain ⟨Z₁, hZ₁⟩ := exists_ambientSplitting hF hPinj hP hG hG' hGG' hdeg1
    obtain ⟨Z₂, hZ₂⟩ := exists_ambientSplitting hF hPinj hP hG hG' hGG' hdeg2
    let Z : ℕ → Submodule k F := fun m ↦ if m = 1 then Z₁ else Z₂
    have hZ : ∀ m ∈ Finset.Icc 1 2, IsAmbientSplitting P F₀ G G' m (Z m) := fun m hm ↦ by
      rw [Finset.mem_Icc] at hm
      rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl <;> simpa [Z]
    have hmain := finrank_le_finrank_powerLocatorSpace_add_sum hF fy.2 hZ
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [hIcc, Finset.sum_pair (by decide)] at hmain
    have hZ1 : Module.finrank k (Z 1) = Module.finrank k Z₁ := by simp [Z]
    have hZ2 : Module.finrank k (Z 2) = Module.finrank k Z₂ := by simp [Z]
    rw [hZ1, hZ2] at hmain
    obtain ⟨hdimZ₁, hdimZ₂⟩ := ambientSplitting_finrank_one_and_two hF hex hPinj hP hW hG'
      hdimG' ht1 hn1 (by omega) hGdeg hZ₁ hZ₂
    have hF₀_rr : (F₀.dim : ℤ) = (t : ℤ) + (genus k F : ℤ) + 1 := by
      have hrr := dim_eq_degree_sub_genus_add_one hF hex (G := F₀) (by omega)
      omega
    have hF₀e_rr : ((F₀ - errorDivisor P e).dim : ℤ) = (genus k F : ℤ) + 1 := by
      have hdeg_e : (errorDivisor P e).degree = t := by rw [degree_errorDivisor hP, he]
      have hrr := dim_eq_degree_sub_genus_add_one hF hex (G := F₀ - errorDivisor P e)
        (by rw [map_sub, hF₀deg, hdeg_e]; omega)
      rw [map_sub, hF₀deg, hdeg_e] at hrr
      omega
    have hS_le : (Module.finrank k (powerLocatorSpace P G G' fy.1 2 F₀) : ℤ) ≤
        ((F₀ - errorDivisor P e).dim : ℤ) + 2 * (genus k F : ℤ) := by
      rw [locatorGap_def] at hgap; omega
    have hmain_z : (F₀.dim : ℤ) ≤
        (Module.finrank k (powerLocatorSpace P G G' fy.1 2 F₀) : ℤ) +
          (Module.finrank k Z₁ : ℤ) + (Module.finrank k Z₂ : ℤ) := by
      rw [← add_assoc] at hmain
      exact_mod_cast hmain
    rw [hF₀_rr, hdimZ₁, hdimZ₂, map_sub, map_sub, map_sub, map_sub, map_nsmul, nsmul_eq_mul,
      degree_goppaEvalDivisor hP, hF₀deg] at hmain_z
    omega

/-- Contrapositive of `powerDecodingTwo_decoding_radius_bound` (`ms.tex:755–777, 1010–1011`):
when `t` exceeds `(2n - 3 deg G - 2) / 3`, the initial gap `Δ₀` satisfies `Δ₀ > 2g`. -/
theorem locatorGap_two_gt_of_decoding_radius_lt [DecidableEq k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {W F₀ G G' : Divisor k F}
    (hW : W.IsRiemannRochDivisor (genus k F)) (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    (hdimG' : (W + goppaEvalDivisor P - G').dim = 0) {fy : riemannRochSpace G'}
    {e : ι → k} {t : ℕ} (he : hammingNorm e = t)
    (hF₀deg : F₀.degree = (t : ℤ) + 2 * (genus k F : ℤ))
    (hdeg2 : (F₀ + 2 • G).degree < Fintype.card ι)
    (hGdeg : (genus k F : ℤ) - 1 ≤ G.degree)
    (hexceed : 2 * (Fintype.card ι : ℤ) - 3 * G.degree - 2 < 3 * (t : ℤ)) :
    2 * genus k F < locatorGap P G G' fy.1 e 2 F₀ := by
  by_contra hle
  push Not at hle
  have hrad := powerDecodingTwo_decoding_radius_bound hF hex hPinj hP hW hG hG' hGG' hdimG' he
    hF₀deg hdeg2 hGdeg hle
  omega

/-- **Combined Theorem `thm:dec_rad` (`ms.tex:738–777`)**: for `ℓ = 2` and `deg F₀ = t + 2g`:
1. If `t ≤ d^* - 3g - 1`, `Δ₀ ≤ 2g`, and `S(F)` verifies the empirical 3-drop property, the
   algorithm terminates in `≤ g` steps with `S(F_m) = L(F_m - D_e) ≠ ⊥` and recovers `fe, fc`.
2. Under `deg(F₀ + 2G) < n`, `g - 1 ≤ deg G`, and `(W + D - G').dim = 0`, `Δ₀ ≤ 2g` entails
   `3t ≤ 2n - 3 deg G - 2` (equivalently, `2n - 3 deg G - 2 < 3t` entails `Δ₀ > 2g`). -/
theorem powerDecodingTwo_theorem [DecidableEq k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {W F₀ G G' : Divisor k F}
    (hW : W.IsRiemannRochDivisor (genus k F)) (hG : ∀ i, G.coeff (P i) = 0)
    (hG' : ∀ i, G'.coeff (P i) = 0) (hGG' : G ≤ G')
    (hdimG' : (W + goppaEvalDivisor P - G').dim = 0) {fc : riemannRochSpace G}
    {fe : riemannRochSpace G'} {y c e : ι → k} (hfc : goppaEvalLinearMap hP hG fc = c)
    (hfe : goppaEvalLinearMap hP hG' fe = e) (hy : y = c + e) {fy : riemannRochSpace G'}
    (hfy_eq : fy.1 = fc.1 + fe.1) {t : ℕ} (he : hammingNorm e = t)
    (hF₀deg : F₀.degree = (t : ℤ) + 2 * (genus k F : ℤ))
    (hGdeg : (genus k F : ℤ) - 1 ≤ G.degree) :
    ((t : ℤ) ≤ designedDistance P G - 3 * (genus k F : ℤ) - 1 →
      locatorGap P G G' fy.1 e 2 F₀ ≤ 2 * genus k F →
      (∀ F' : Divisor k F,
        (∃ s : List ι, s.length < genus k F ∧
          F' = F₀ - (s.map fun i ↦ WeilDivisor.ofPoint (P i)).sum) →
        powerLocatorSpace P G G' fy.1 2 F' ≠ riemannRochSpace (F' - errorDivisor P e) →
        ∃ i : ι,
          Module.finrank k (powerLocatorSpace P G G' fy.1 2 (F' - WeilDivisor.ofPoint (P i))) +
              3 ≤
            Module.finrank k (powerLocatorSpace P G G' fy.1 2 F')) →
      ∃ (s : List ι), s.length ≤ genus k F ∧
        let Fm := F₀ - (s.map fun i ↦ WeilDivisor.ofPoint (P i)).sum
        powerLocatorSpace P G G' fy.1 2 Fm = riemannRochSpace (Fm - errorDivisor P e) ∧
        riemannRochSpace (Fm - errorDivisor P e) ≠ ⊥ ∧
        ∃ (Z : Submodule k F) (hZ : IsAmbientSplitting P Fm G G' 1 Z) (Λ : F),
          Λ ∈ powerLocatorSpace P G G' fy.1 2 Fm ∧ Λ ≠ 0 ∧
          (∃ hprod : Λ * fy.1 ∈ riemannRochSpace (Fm + 1 • G'),
            (projErrorSummand hZ ⟨Λ * fy.1, hprod⟩ : F) / Λ = fe.1) ∧
          goppaEvalLinearMap hP hG' (fy - fe) = c) ∧
    ((F₀ + 2 • G).degree < Fintype.card ι →
      (locatorGap P G G' fy.1 e 2 F₀ ≤ 2 * genus k F →
        3 * (t : ℤ) ≤ 2 * (Fintype.card ι : ℤ) - 3 * G.degree - 2) ∧
      (2 * (Fintype.card ι : ℤ) - 3 * G.degree - 2 < 3 * (t : ℤ) →
        2 * genus k F < locatorGap P G G' fy.1 e 2 F₀)) := by
  refine ⟨fun ht hgap hemp ↦ powerDecodingTwo_termination_of_empirical_drop hF hPinj hP hG hG' hGG'
      hfc hfe hy hfy_eq he hF₀deg ht hgap hemp,
    fun hdeg2 ↦ ⟨fun hgap ↦ powerDecodingTwo_decoding_radius_bound hF hex hPinj hP hW hG hG' hGG'
        hdimG' he hF₀deg hdeg2 hGdeg hgap,
      fun hexceed ↦ locatorGap_two_gt_of_decoding_radius_lt hF hex hPinj hP hW hG hG' hGG' hdimG'
        he hF₀deg hdeg2 hGdeg hexceed⟩⟩

end EmpiricalBehaviorAndDecodingRadius

end Papers.arxiv_2103_11188
