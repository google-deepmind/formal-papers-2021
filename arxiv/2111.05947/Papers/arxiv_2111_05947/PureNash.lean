module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Photios A. Stavrou, Serkan Sarıtaş, Mikael
   Skoglund, "Privacy signaling games with binary alphabets", arXiv:2111.05947 (v2),
   https://arxiv.org/abs/2111.05947. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05947.PlateauGeometry

/-!
# Pure-Strategy Nash Equilibrium Non-Existence in Case (C2)

Formalizes the non-existence of pure-strategy Nash equilibria in the cross-prior regime
$\min\{a+d, b+c\} < \min\{a+b, c+d\}$ (`IsStrictMinCrossPrior P`) with positive privacy weight
$\rho > 0$ for the binary privacy signaling game of Stavrou, Sarıtaş, and Skoglund
(`arXiv:2111.05947v2`), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_05947.not_isPurePrivacyNashEquilibrium_case2`: no pure-strategy Nash
  equilibrium exists when `IsStrictMinCrossPrior P` and `0 < ρ`.
- `Papers.arxiv_2111_05947.not_pure_isSymmetricPrivacyNashEquilibrium_case2`: no pure-strategy
  profile satisfies `IsSymmetricPrivacyNashEquilibrium` when `IsStrictMinCrossPrior P` and
  `0 < ρ`.
- `Papers.arxiv_2111_05947.not_pure_isPrivacyNashEquilibrium_case2`: no pure-strategy profile
  with a pure symmetric encoder satisfies `IsPrivacyNashEquilibrium` when `IsStrictMinCrossPrior P`
  and `0 < ρ`.

## Source correspondence

- `ecc2022_ps_arxivVersion.tex` (`arXiv:2111.05947v2`), Section III (``, lines
  354–358) and Appendix E (``, lines 653–683).

## Formalization Notes

Section III (``) states that no Nash equilibrium exists in Case (C2), whereas the
proof in Appendix E (``) establishes non-existence of *pure-strategy* Nash
equilibria (`IsPurePrivacyNashEquilibrium`, or pure-strategy profiles satisfying
`IsSymmetricPrivacyNashEquilibrium` or `IsPrivacyNashEquilibrium`). Over the full stochastic
strategy space, a mixed Nash equilibrium always exists; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open InformationTheory Set

namespace Papers.arxiv_2111_05947

private lemma mkSymmetricEncoder_eq_of_encProb {γe : DiscreteChannel (Bool × Bool) Bool}
    (hsym : IsSymmetricEncoder γe) {κ₁ κ₂ : ℝ}
    {h₁ : κ₁ ∈ Icc (0 : ℝ) 1} {h₂ : κ₂ ∈ Icc (0 : ℝ) 1}
    (hκ₁ : encProb00 γe = κ₁) (hκ₂ : encProb01 γe = κ₂) :
    γe = mkSymmetricEncoder κ₁ κ₂ h₁ h₂ := by
  rw [eq_mkSymmetricEncoder_of_isSymmetricEncoder hsym]
  congr 1

private lemma symmMutualInfoFun_antiDiag_one_one_eq_zero_zero (P : PMF (Bool × Bool))
    {γdy : DiscreteChannel Bool Bool} (hanti : IsPureAntiDiagDecoder γdy) :
    symmMutualInfoFun P (decProb0 γdy) (decProb1 γdy) 1 1 =
      symmMutualInfoFun P (decProb0 γdy) (decProb1 γdy) 0 0 := by
  rw [symmMutualInfoFun_def, symmMutualInfoFun_def]
  dsimp only
  rcases (isPureAntiDiagDecoder_iff γdy).1 hanti with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]
    have hp1 : prior00 P * (0 * 1 + 1 * (1 - 1)) + prior10 P * (0 * (1 - 1) + 1 * 1) =
        publicZeroProb P - (prior00 P * (0 * 0 + 1 * (1 - 0)) +
          prior10 P * (0 * (1 - 0) + 1 * 0)) := by
      rw [publicZeroProb_def]; ring
    have hp2 : prior01 P * (0 * 1 + 1 * (1 - 1)) + prior11 P * (0 * (1 - 1) + 1 * 1) =
        1 - publicZeroProb P - (prior01 P * (0 * 0 + 1 * (1 - 0)) +
          prior11 P * (0 * (1 - 0) + 1 * 0)) := by
      rw [one_sub_publicZeroProb]; ring
    rw [hp1, hp2]
    set x := prior00 P * (0 * 0 + 1 * (1 - 0)) + prior10 P * (0 * (1 - 0) + 1 * 0)
    set y := prior01 P * (0 * 0 + 1 * (1 - 0)) + prior11 P * (0 * (1 - 0) + 1 * 0)
    rw [show (publicZeroProb P - x) + (1 - publicZeroProb P - y) = 1 - (x + y) by ring,
      binEntropyBits_symm (x + y), sub_sub_cancel, sub_sub_cancel]
    ring
  · rw [h0, h1]
    have hp1 : prior00 P * (1 * 1 + 0 * (1 - 1)) + prior10 P * (1 * (1 - 1) + 0 * 1) =
        publicZeroProb P - (prior00 P * (1 * 0 + 0 * (1 - 0)) +
          prior10 P * (1 * (1 - 0) + 0 * 0)) := by
      rw [publicZeroProb_def]; ring
    have hp2 : prior01 P * (1 * 1 + 0 * (1 - 1)) + prior11 P * (1 * (1 - 1) + 0 * 1) =
        1 - publicZeroProb P - (prior01 P * (1 * 0 + 0 * (1 - 0)) +
          prior11 P * (1 * (1 - 0) + 0 * 0)) := by
      rw [one_sub_publicZeroProb]; ring
    rw [hp1, hp2]
    set x := prior00 P * (1 * 0 + 0 * (1 - 0)) + prior10 P * (1 * (1 - 0) + 0 * 0)
    set y := prior01 P * (1 * 0 + 0 * (1 - 0)) + prior11 P * (1 * (1 - 0) + 0 * 0)
    rw [show (publicZeroProb P - x) + (1 - publicZeroProb P - y) = 1 - (x + y) by ring,
      binEntropyBits_symm (x + y), sub_sub_cancel, sub_sub_cancel]
    ring

private def perspBinEntropy (x y : ℝ) : ℝ := (x + y) * binEntropyBits (x / (x + y))

private lemma perspBinEntropy_smul {t x y : ℝ} (ht : 0 ≤ t) :
    perspBinEntropy (t * x) (t * y) = t * perspBinEntropy x y := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [perspBinEntropy]
  · simp only [perspBinEntropy]
    rw [show (t * x) / (t * x + t * y) = x / (x + y) by field_simp]
    ring

private lemma perspBinEntropy_add_ge {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    perspBinEntropy x₁ x₂ + perspBinEntropy y₁ y₂ ≤ perspBinEntropy (x₁ + y₁) (x₂ + y₂) := by
  rcases eq_or_lt_of_le (add_nonneg hx₁ hx₂) with hx0 | hx_pos
  · have h1 : x₁ = 0 := by linarith
    have h2 : x₂ = 0 := by linarith
    simp [perspBinEntropy, h1, h2]
  rcases eq_or_lt_of_le (add_nonneg hy₁ hy₂) with hy0 | hy_pos
  · have h1 : y₁ = 0 := by linarith
    have h2 : y₂ = 0 := by linarith
    simp [perspBinEntropy, h1, h2]
  have hxy_pos : 0 < (x₁ + x₂) + (y₁ + y₂) := add_pos hx_pos hy_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hconc := Real.strictConcave_binEntropy.concaveOn.2
    (⟨div_nonneg hx₁ hx_pos.le, div_le_one_of_le₀ (le_add_of_nonneg_right hx₂) hx_pos.le⟩ :
      x₁ / (x₁ + x₂) ∈ Icc 0 1)
    (⟨div_nonneg hy₁ hy_pos.le, div_le_one_of_le₀ (le_add_of_nonneg_right hy₂) hy_pos.le⟩ :
      y₁ / (y₁ + y₂) ∈ Icc 0 1)
    (div_nonneg hx_pos.le hxy_pos.le) (div_nonneg hy_pos.le hxy_pos.le)
    (by field_simp)
  simp only [smul_eq_mul] at hconc
  have hpt : (x₁ + x₂) / ((x₁ + x₂) + (y₁ + y₂)) * (x₁ / (x₁ + x₂)) +
      (y₁ + y₂) / ((x₁ + x₂) + (y₁ + y₂)) * (y₁ / (y₁ + y₂)) =
      (x₁ + y₁) / ((x₁ + x₂) + (y₁ + y₂)) := by
    field_simp
  rw [hpt] at hconc
  have hmul := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hconc hlog2.le) hxy_pos.le
  simp only [perspBinEntropy, binEntropyBits_def]
  rw [show (x₁ + y₁) + (x₂ + y₂) = (x₁ + x₂) + (y₁ + y₂) by ring]
  calc (x₁ + x₂) * (Real.binEntropy (x₁ / (x₁ + x₂)) / Real.log 2) +
        (y₁ + y₂) * (Real.binEntropy (y₁ / (y₁ + y₂)) / Real.log 2)
      = ((x₁ + x₂) + (y₁ + y₂)) *
          (((x₁ + x₂) / ((x₁ + x₂) + (y₁ + y₂)) * Real.binEntropy (x₁ / (x₁ + x₂)) +
            (y₁ + y₂) / ((x₁ + x₂) + (y₁ + y₂)) * Real.binEntropy (y₁ / (y₁ + y₂))) /
            Real.log 2) := by
          field_simp
    _ ≤ ((x₁ + x₂) + (y₁ + y₂)) *
          (Real.binEntropy ((x₁ + y₁) / ((x₁ + x₂) + (y₁ + y₂))) / Real.log 2) := hmul

private lemma perspBinEntropy_add_lt {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂)
    (hx_pos : 0 < x₁ + x₂) (hy_pos : 0 < y₁ + y₂) (hne : x₁ * y₂ ≠ x₂ * y₁) :
    perspBinEntropy x₁ x₂ + perspBinEntropy y₁ y₂ < perspBinEntropy (x₁ + y₁) (x₂ + y₂) := by
  have hxy_pos : 0 < (x₁ + x₂) + (y₁ + y₂) := add_pos hx_pos hy_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv_ne : x₁ / (x₁ + x₂) ≠ y₁ / (y₁ + y₂) := by
    intro heq
    rw [div_eq_div_iff hx_pos.ne' hy_pos.ne'] at heq
    exact hne (by linarith)
  have hconc := Real.strictConcave_binEntropy.2
    (⟨div_nonneg hx₁ hx_pos.le, div_le_one_of_le₀ (le_add_of_nonneg_right hx₂) hx_pos.le⟩ :
      x₁ / (x₁ + x₂) ∈ Icc 0 1)
    (⟨div_nonneg hy₁ hy_pos.le, div_le_one_of_le₀ (le_add_of_nonneg_right hy₂) hy_pos.le⟩ :
      y₁ / (y₁ + y₂) ∈ Icc 0 1)
    hdiv_ne (div_pos hx_pos hxy_pos) (div_pos hy_pos hxy_pos) (by field_simp)
  simp only [smul_eq_mul] at hconc
  have hpt : (x₁ + x₂) / ((x₁ + x₂) + (y₁ + y₂)) * (x₁ / (x₁ + x₂)) +
      (y₁ + y₂) / ((x₁ + x₂) + (y₁ + y₂)) * (y₁ / (y₁ + y₂)) =
      (x₁ + y₁) / ((x₁ + x₂) + (y₁ + y₂)) := by
    field_simp
  rw [hpt] at hconc
  have hmul := mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hconc hlog2) hxy_pos
  simp only [perspBinEntropy, binEntropyBits_def]
  rw [show (x₁ + y₁) + (x₂ + y₂) = (x₁ + x₂) + (y₁ + y₂) by ring]
  calc (x₁ + x₂) * (Real.binEntropy (x₁ / (x₁ + x₂)) / Real.log 2) +
        (y₁ + y₂) * (Real.binEntropy (y₁ / (y₁ + y₂)) / Real.log 2)
      = ((x₁ + x₂) + (y₁ + y₂)) *
          (((x₁ + x₂) / ((x₁ + x₂) + (y₁ + y₂)) * Real.binEntropy (x₁ / (x₁ + x₂)) +
            (y₁ + y₂) / ((x₁ + x₂) + (y₁ + y₂)) * Real.binEntropy (y₁ / (y₁ + y₂))) /
            Real.log 2) := by
          field_simp
    _ < ((x₁ + x₂) + (y₁ + y₂)) *
          (Real.binEntropy ((x₁ + y₁) / ((x₁ + x₂) + (y₁ + y₂))) / Real.log 2) := hmul

private lemma perspBinEntropy_comb_eq_imp {u₁ u₂ v₁ v₂ δ₁ δ₂ : ℝ}
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (hu_pos : 0 < u₁ + u₂) (hv_pos : 0 < v₁ + v₂) (hne : u₁ * v₂ ≠ u₂ * v₁)
    (hδ₁ : δ₁ ∈ Icc (0 : ℝ) 1) (hδ₂ : δ₂ ∈ Icc (0 : ℝ) 1)
    (heq : perspBinEntropy (δ₁ * u₁ + δ₂ * v₁) (δ₁ * u₂ + δ₂ * v₂) +
      perspBinEntropy ((1 - δ₁) * u₁ + (1 - δ₂) * v₁) ((1 - δ₁) * u₂ + (1 - δ₂) * v₂) =
      perspBinEntropy u₁ u₂ + perspBinEntropy v₁ v₂) :
    (δ₁ = 0 ∧ δ₂ = 1) ∨ (δ₁ = 1 ∧ δ₂ = 0) := by
  have hge1 : δ₁ * perspBinEntropy u₁ u₂ + δ₂ * perspBinEntropy v₁ v₂ ≤
      perspBinEntropy (δ₁ * u₁ + δ₂ * v₁) (δ₁ * u₂ + δ₂ * v₂) := by
    rw [← perspBinEntropy_smul hδ₁.1, ← perspBinEntropy_smul hδ₂.1]
    exact perspBinEntropy_add_ge (mul_nonneg hδ₁.1 hu₁) (mul_nonneg hδ₁.1 hu₂)
      (mul_nonneg hδ₂.1 hv₁) (mul_nonneg hδ₂.1 hv₂)
  have hge2 : (1 - δ₁) * perspBinEntropy u₁ u₂ + (1 - δ₂) * perspBinEntropy v₁ v₂ ≤
      perspBinEntropy ((1 - δ₁) * u₁ + (1 - δ₂) * v₁) ((1 - δ₁) * u₂ + (1 - δ₂) * v₂) := by
    rw [← perspBinEntropy_smul (sub_nonneg.2 hδ₁.2), ← perspBinEntropy_smul (sub_nonneg.2 hδ₂.2)]
    exact perspBinEntropy_add_ge (mul_nonneg (sub_nonneg.2 hδ₁.2) hu₁)
      (mul_nonneg (sub_nonneg.2 hδ₁.2) hu₂) (mul_nonneg (sub_nonneg.2 hδ₂.2) hv₁)
      (mul_nonneg (sub_nonneg.2 hδ₂.2) hv₂)
  have hnot_pos : ¬ (0 < δ₁ ∧ 0 < δ₂) := by
    rintro ⟨h1, h2⟩
    have hlt : δ₁ * perspBinEntropy u₁ u₂ + δ₂ * perspBinEntropy v₁ v₂ <
        perspBinEntropy (δ₁ * u₁ + δ₂ * v₁) (δ₁ * u₂ + δ₂ * v₂) := by
      rw [← perspBinEntropy_smul h1.le, ← perspBinEntropy_smul h2.le]
      refine perspBinEntropy_add_lt (mul_nonneg h1.le hu₁) (mul_nonneg h1.le hu₂)
        (mul_nonneg h2.le hv₁) (mul_nonneg h2.le hv₂)
        (by rw [← mul_add]; exact mul_pos h1 hu_pos)
        (by rw [← mul_add]; exact mul_pos h2 hv_pos) ?_
      intro hmul
      apply hne
      have h12 : δ₁ * δ₂ ≠ 0 := (mul_pos h1 h2).ne'
      calc u₁ * v₂ = ((δ₁ * u₁) * (δ₂ * v₂)) / (δ₁ * δ₂) := by field_simp
        _ = ((δ₁ * u₂) * (δ₂ * v₁)) / (δ₁ * δ₂) := by rw [hmul]
        _ = u₂ * v₁ := by field_simp
    linarith
  have hnot_sub : ¬ (0 < 1 - δ₁ ∧ 0 < 1 - δ₂) := by
    rintro ⟨h1, h2⟩
    have hlt : (1 - δ₁) * perspBinEntropy u₁ u₂ + (1 - δ₂) * perspBinEntropy v₁ v₂ <
        perspBinEntropy ((1 - δ₁) * u₁ + (1 - δ₂) * v₁) ((1 - δ₁) * u₂ + (1 - δ₂) * v₂) := by
      rw [← perspBinEntropy_smul h1.le, ← perspBinEntropy_smul h2.le]
      refine perspBinEntropy_add_lt (mul_nonneg h1.le hu₁) (mul_nonneg h1.le hu₂)
        (mul_nonneg h2.le hv₁) (mul_nonneg h2.le hv₂)
        (by rw [← mul_add]; exact mul_pos h1 hu_pos)
        (by rw [← mul_add]; exact mul_pos h2 hv_pos) ?_
      intro hmul
      apply hne
      have h12 : (1 - δ₁) * (1 - δ₂) ≠ 0 := (mul_pos h1 h2).ne'
      calc u₁ * v₂ = (((1 - δ₁) * u₁) * ((1 - δ₂) * v₂)) / ((1 - δ₁) * (1 - δ₂)) := by
            field_simp
        _ = (((1 - δ₁) * u₂) * ((1 - δ₂) * v₁)) / ((1 - δ₁) * (1 - δ₂)) := by rw [hmul]
        _ = u₂ * v₁ := by field_simp
    linarith
  rcases eq_or_lt_of_le hδ₁.1 with h1 | h1 <;> rcases eq_or_lt_of_le hδ₂.1 with h2 | h2
  · exact False.elim (hnot_sub ⟨by linarith, by linarith⟩)
  · refine Or.inl ⟨h1.symm, ?_⟩
    by_contra! hne1
    exact hnot_sub ⟨by linarith, sub_pos.2 (lt_of_le_of_ne hδ₂.2 hne1)⟩
  · refine Or.inr ⟨?_, h2.symm⟩
    by_contra! hne1
    exact hnot_sub ⟨sub_pos.2 (lt_of_le_of_ne hδ₁.2 hne1), by linarith⟩
  · exact False.elim (hnot_pos ⟨h1, h2⟩)

private lemma min_mul_one_sub {u v : ℝ} (huv : u + v = 1) :
    min u v * (1 - min u v) = u * v := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, show 1 - u = v by linarith]
  · rw [min_eq_right h, show 1 - v = u by linarith, mul_comm]

private lemma prior_det_ne_zero_of_isStrictMinCrossPrior {P : PMF (Bool × Bool)}
    (hcross : IsStrictMinCrossPrior P) :
    prior00 P * prior11 P ≠ prior01 P * prior10 P := by
  intro hdet
  rw [isStrictMinCrossPrior_iff] at hcross
  let a := prior00 P
  let b := prior01 P
  let c := prior10 P
  let d := prior11 P
  have ha : 0 ≤ a := prior00_nonneg P
  have hb : 0 ≤ b := prior01_nonneg P
  have hc : 0 ≤ c := prior10_nonneg P
  have hd : 0 ≤ d := prior11_nonneg P
  have hsum : a + b + c + d = 1 := prior_sum_eq_one P
  change a * d = b * c at hdet
  have hprod_le : (a + b) * (c + d) ≤ (a + d) * (b + c) := by
    have hdiff : (a + d) * (b + c) - (a + b) * (c + d) = (a - c) * (b - d) := by ring
    have hnonneg : 0 ≤ (a - c) * (b - d) := by
      rcases eq_or_lt_of_le hd with hd0 | hd_pos
      · rw [← hd0, mul_zero] at hdet
        have hbc0 : b * c = 0 := hdet.symm
        nlinarith [mul_nonneg ha hb]
      · have hmul : d * ((a - c) * (b - d)) = c * (b - d) ^ 2 := by
          calc d * ((a - c) * (b - d)) = (a * d - c * d) * (b - d) := by ring
            _ = (b * c - c * d) * (b - d) := by rw [hdet]
            _ = c * (b - d) ^ 2 := by ring
        have hpos_prod : 0 ≤ d * ((a - c) * (b - d)) := by
          rw [hmul]; exact mul_nonneg hc (sq_nonneg _)
        exact nonneg_of_mul_nonneg_right hpos_prod hd_pos
    linarith
  let mx := min (agreeProb P) (disagreeProb P)
  let my := min (privateZeroProb P) (privateOneProb P)
  have hmx_prod : mx * (1 - mx) = (a + d) * (b + c) := by
    dsimp [mx]; rw [agreeProb_def, disagreeProb_def]
    exact min_mul_one_sub (by linarith)
  have hmy_prod : my * (1 - my) = (a + b) * (c + d) := by
    dsimp [my]; rw [privateZeroProb_def, privateOneProb_def]
    exact min_mul_one_sub (by linarith)
  have hmy_half : my ≤ 1 / 2 := by
    dsimp [my]
    linarith [min_le_left (privateZeroProb P) (privateOneProb P),
      min_le_right (privateZeroProb P) (privateOneProb P),
      privateZeroProb_add_privateOneProb P]
  have hlt_prod : mx * (1 - mx) < my * (1 - my) := by
    have h1 : 0 < my - mx := sub_pos.2 hcross
    have h2 : 0 < 1 - mx - my := by linarith
    have hid : my * (1 - my) - mx * (1 - mx) = (my - mx) * (1 - mx - my) := by ring
    nlinarith [mul_pos h1 h2]
  linarith

private lemma binEntropyBits_sub_symmMutualInfo_eq_persp (P : PMF (Bool × Bool))
    (δ₁ δ₂ κ₁ κ₂ : ℝ) :
    let t₁ := δ₁ * κ₁ + δ₂ * (1 - κ₁)
    let t₂ := δ₁ * κ₂ + δ₂ * (1 - κ₂)
    let t₃ := δ₁ * (1 - κ₂) + δ₂ * κ₂
    let t₄ := δ₁ * (1 - κ₁) + δ₂ * κ₁
    let q₁ := publicZeroProb P
    let p₁ := prior00 P * t₁ + prior10 P * t₃
    let p₂ := prior01 P * t₂ + prior11 P * t₄
    0 ≤ p₁ → p₁ ≤ q₁ → 0 ≤ p₂ → p₂ ≤ 1 - q₁ →
    binEntropyBits q₁ - symmMutualInfoFun P δ₁ δ₂ κ₁ κ₂ =
      perspBinEntropy p₁ p₂ + perspBinEntropy (q₁ - p₁) (1 - q₁ - p₂) := by
  intro t₁ t₂ t₃ t₄ q₁ p₁ p₂ hp₁0 hp₁q hp₂0 hp₂q
  rw [perspBinEntropy, perspBinEntropy,
    add_mul_binEntropyBits_div hp₁0 hp₂0,
    add_mul_binEntropyBits_div (sub_nonneg.2 hp₁q) (sub_nonneg.2 hp₂q),
    show (q₁ - p₁) + (1 - q₁ - p₂) = 1 - (p₁ + p₂) by ring]
  simp only [symmMutualInfoFun_def, binEntropyBits_eq_logb]
  ring

private lemma isPureAntiDiagDecoder_of_const_encoder_bestResponse (P : PMF (Bool × Bool))
    (hcross : IsStrictMinCrossPrior P) (b : ℝ) (hb_mem : b ∈ Icc (0 : ℝ) 1)
    (hb01 : b = 0 ∨ b = 1) {γdx γdy : DiscreteChannel Bool Bool}
    (h_dec : ∀ γdx' γdy' : DiscreteChannel Bool Bool,
      decoderObj P (mkSymmetricEncoder b b hb_mem hb_mem) γdx' γdy' ≤
        decoderObj P (mkSymmetricEncoder b b hb_mem hb_mem) γdx γdy) :
    IsPureAntiDiagDecoder γdy := by
  have hsym := isSymmetricEncoder_mkSymmetricEncoder b b hb_mem hb_mem
  have hbr := payoffs_of_isFollowerBestResponse P hsym h_dec
  have hmi := hbr.1
  rw [eq_mkDecoder γdy, mutualInfoY_mkSymmetricEncoder,
    encProb00_mkSymmetricEncoder, encProb01_mkSymmetricEncoder] at hmi
  set δ₁ := decProb0 γdy
  set δ₂ := decProb1 γdy
  have hδ₁ := decProb0_mem_Icc γdy
  have hδ₂ := decProb1_mem_Icc γdy
  have hdet := prior_det_ne_zero_of_isStrictMinCrossPrior hcross
  have ha := prior00_nonneg P
  have hb_nn := prior01_nonneg P
  have hc := prior10_nonneg P
  have hd := prior11_nonneg P
  have hcross' := (isStrictMinCrossPrior_iff P).1 hcross
  have hm_pos : 0 < min (privateZeroProb P) (privateOneProb P) :=
    lt_of_le_of_lt (le_min (by rw [agreeProb_def]; exact add_nonneg ha hd)
      (by rw [disagreeProb_def]; exact add_nonneg hb_nn hc)) hcross'
  have hab_pos : 0 < prior00 P + prior01 P := by
    rw [← privateZeroProb_def]; exact lt_of_lt_of_le hm_pos (min_le_left _ _)
  have hcd_pos : 0 < prior10 P + prior11 P := by
    rw [← privateOneProb_def]; exact lt_of_lt_of_le hm_pos (min_le_right _ _)
  have hq1_def := publicZeroProb_def P
  have hq2_def := one_sub_publicZeroProb P
  rw [isPureAntiDiagDecoder_iff]
  change (δ₁ = 0 ∧ δ₂ = 1) ∨ (δ₁ = 1 ∧ δ₂ = 0)
  rcases hb01 with rfl | rfl
  · have hL := binEntropyBits_sub_symmMutualInfo_eq_persp P δ₁ δ₂ 0 0
      (by nlinarith [hδ₁.1, hδ₂.1])
      (by rw [hq1_def]; nlinarith [hδ₁.2, hδ₂.2])
      (by nlinarith [hδ₁.1, hδ₂.1])
      (by rw [hq2_def]; nlinarith [hδ₁.2, hδ₂.2])
    have hR := binEntropyBits_sub_symmMutualInfo_eq_persp P 1 0 0 0
      (by nlinarith)
      (by rw [hq1_def]; linarith)
      (by nlinarith)
      (by rw [hq2_def]; linarith)
    have hp1_eq : prior00 P * (δ₁ * 0 + δ₂ * (1 - 0)) + prior10 P * (δ₁ * (1 - 0) + δ₂ * 0) =
        δ₁ * prior10 P + δ₂ * prior00 P := by ring
    have hp2_eq : prior01 P * (δ₁ * 0 + δ₂ * (1 - 0)) + prior11 P * (δ₁ * (1 - 0) + δ₂ * 0) =
        δ₁ * prior11 P + δ₂ * prior01 P := by ring
    have hq1_eq : publicZeroProb P - (δ₁ * prior10 P + δ₂ * prior00 P) =
        (1 - δ₁) * prior10 P + (1 - δ₂) * prior00 P := by rw [hq1_def]; ring
    have hq2_eq : 1 - publicZeroProb P - (δ₁ * prior11 P + δ₂ * prior01 P) =
        (1 - δ₁) * prior11 P + (1 - δ₂) * prior01 P := by rw [hq2_def]; ring
    have hr1 : prior00 P * (1 * 0 + 0 * (1 - 0)) + prior10 P * (1 * (1 - 0) + 0 * 0) =
        prior10 P := by ring
    have hr2 : prior01 P * (1 * 0 + 0 * (1 - 0)) + prior11 P * (1 * (1 - 0) + 0 * 0) =
        prior11 P := by ring
    have hrq1 : publicZeroProb P - prior10 P = prior00 P := by rw [hq1_def]; ring
    have hrq2 : 1 - publicZeroProb P - prior11 P = prior01 P := by rw [hq2_def]; ring
    rw [hp1_eq, hp2_eq, hq1_eq, hq2_eq] at hL
    rw [hr1, hr2, hrq1, hrq2] at hR
    exact perspBinEntropy_comb_eq_imp hc hd ha hb_nn hcd_pos hab_pos
      (fun h ↦ hdet (by linarith)) hδ₁ hδ₂ (by linarith)
  · have hL := binEntropyBits_sub_symmMutualInfo_eq_persp P δ₁ δ₂ 1 1
      (by nlinarith [hδ₁.1, hδ₂.1])
      (by rw [hq1_def]; nlinarith [hδ₁.2, hδ₂.2])
      (by nlinarith [hδ₁.1, hδ₂.1])
      (by rw [hq2_def]; nlinarith [hδ₁.2, hδ₂.2])
    have hR := binEntropyBits_sub_symmMutualInfo_eq_persp P 1 0 1 1
      (by nlinarith)
      (by rw [hq1_def]; linarith)
      (by nlinarith)
      (by rw [hq2_def]; linarith)
    have hp1_eq : prior00 P * (δ₁ * 1 + δ₂ * (1 - 1)) + prior10 P * (δ₁ * (1 - 1) + δ₂ * 1) =
        δ₁ * prior00 P + δ₂ * prior10 P := by ring
    have hp2_eq : prior01 P * (δ₁ * 1 + δ₂ * (1 - 1)) + prior11 P * (δ₁ * (1 - 1) + δ₂ * 1) =
        δ₁ * prior01 P + δ₂ * prior11 P := by ring
    have hq1_eq : publicZeroProb P - (δ₁ * prior00 P + δ₂ * prior10 P) =
        (1 - δ₁) * prior00 P + (1 - δ₂) * prior10 P := by rw [hq1_def]; ring
    have hq2_eq : 1 - publicZeroProb P - (δ₁ * prior01 P + δ₂ * prior11 P) =
        (1 - δ₁) * prior01 P + (1 - δ₂) * prior11 P := by rw [hq2_def]; ring
    have hr1 : prior00 P * (1 * 1 + 0 * (1 - 1)) + prior10 P * (1 * (1 - 1) + 0 * 1) =
        prior00 P := by ring
    have hr2 : prior01 P * (1 * 1 + 0 * (1 - 1)) + prior11 P * (1 * (1 - 1) + 0 * 1) =
        prior01 P := by ring
    have hrq1 : publicZeroProb P - prior00 P = prior10 P := by rw [hq1_def]; ring
    have hrq2 : 1 - publicZeroProb P - prior01 P = prior11 P := by rw [hq2_def]; ring
    rw [hp1_eq, hp2_eq, hq1_eq, hq2_eq] at hL
    rw [hr1, hr2, hrq1, hrq2] at hR
    exact perspBinEntropy_comb_eq_imp ha hb_nn hc hd hab_pos hcd_pos hdet hδ₁ hδ₂ (by linarith)

private lemma isPureAntiDiagDecoder_of_symmMutualInfo_one_zero (P : PMF (Bool × Bool))
    (hcross : IsStrictMinCrossPrior P) (γdy : DiscreteChannel Bool Bool)
    (hmi : symmMutualInfoFun P (decProb0 γdy) (decProb1 γdy) 1 0 =
      binEntropyBits (publicZeroProb P)) :
    IsPureAntiDiagDecoder γdy := by
  set δ₁ := decProb0 γdy
  set δ₂ := decProb1 γdy
  have hδ₁ := decProb0_mem_Icc γdy
  have hδ₂ := decProb1_mem_Icc γdy
  have hq_pos := publicZeroProb_pos_of_isStrictMinCrossPrior hcross
  have hq_lt1 := publicZeroProb_lt_one_of_isStrictMinCrossPrior hcross
  have hraw := two_min_add_le_binEntropyBits_sub_symmMutualInfo P δ₁ δ₂ 1 0
  have hp₁ : prior00 P * (δ₁ * 1 + δ₂ * (1 - 1)) + prior10 P * (δ₁ * (1 - 0) + δ₂ * 0) =
      publicZeroProb P * δ₁ := by
    rw [publicZeroProb_def]; ring
  have hp₂ : prior01 P * (δ₁ * 0 + δ₂ * (1 - 0)) + prior11 P * (δ₁ * (1 - 1) + δ₂ * 1) =
      (1 - publicZeroProb P) * δ₂ := by
    rw [one_sub_publicZeroProb]; ring
  dsimp only at hraw
  rw [hp₁, hp₂, hmi, sub_self] at hraw
  have h0_1 : 0 ≤ publicZeroProb P * δ₁ := mul_nonneg hq_pos.le hδ₁.1
  have h1_1 : publicZeroProb P * δ₁ ≤ publicZeroProb P := mul_le_of_le_one_right hq_pos.le hδ₁.2
  have h0_2 : 0 ≤ (1 - publicZeroProb P) * δ₂ := mul_nonneg (sub_pos.2 hq_lt1).le hδ₂.1
  have h1_2 : (1 - publicZeroProb P) * δ₂ ≤ 1 - publicZeroProb P :=
    mul_le_of_le_one_right (sub_pos.2 hq_lt1).le hδ₂.2
  have hmin_sum := hraw h0_1 h1_1 h0_2 h1_2
  have hm1_nn : 0 ≤ min (publicZeroProb P * δ₁) ((1 - publicZeroProb P) * δ₂) :=
    le_min h0_1 h0_2
  have hm2_nn : 0 ≤ min (publicZeroProb P - publicZeroProb P * δ₁)
      (1 - publicZeroProb P - (1 - publicZeroProb P) * δ₂) :=
    le_min (sub_nonneg.2 h1_1) (sub_nonneg.2 h1_2)
  have hm1_eq : min (publicZeroProb P * δ₁) ((1 - publicZeroProb P) * δ₂) = 0 := by linarith
  have hm2_eq : min (publicZeroProb P - publicZeroProb P * δ₁)
      (1 - publicZeroProb P - (1 - publicZeroProb P) * δ₂) = 0 := by linarith
  rw [isPureAntiDiagDecoder_iff]
  change (δ₁ = 0 ∧ δ₂ = 1) ∨ (δ₁ = 1 ∧ δ₂ = 0)
  rcases min_choice (publicZeroProb P * δ₁) ((1 - publicZeroProb P) * δ₂) with h1 | h2 <;>
    rcases min_choice (publicZeroProb P - publicZeroProb P * δ₁)
      (1 - publicZeroProb P - (1 - publicZeroProb P) * δ₂) with h3 | h4
  · rw [h1] at hm1_eq
    rw [h3] at hm2_eq
    have hδ₁0 : δ₁ = 0 := (mul_eq_zero.1 hm1_eq).resolve_left hq_pos.ne'
    rw [hδ₁0, mul_zero, sub_zero] at hm2_eq
    exact False.elim (hq_pos.ne' hm2_eq)
  · rw [h1] at hm1_eq
    rw [h4] at hm2_eq
    exact Or.inl ⟨(mul_eq_zero.1 hm1_eq).resolve_left hq_pos.ne', by nlinarith [sub_pos.2 hq_lt1]⟩
  · rw [h2] at hm1_eq
    rw [h3] at hm2_eq
    exact Or.inr ⟨by nlinarith [hq_pos], (mul_eq_zero.1 hm1_eq).resolve_left (sub_pos.2 hq_lt1).ne'⟩
  · rw [h2] at hm1_eq
    rw [h4] at hm2_eq
    have hδ₂0 : δ₂ = 0 := (mul_eq_zero.1 hm1_eq).resolve_left (sub_pos.2 hq_lt1).ne'
    rw [hδ₂0, mul_zero, sub_zero] at hm2_eq
    exact False.elim ((sub_pos.2 hq_lt1).ne' hm2_eq)

private lemma mutualInfoY_eq_binEntropy_of_antiDiag (P : PMF (Bool × Bool))
    {κ₁ κ₂ : ℝ} (hκ₁ : κ₁ ∈ Icc (0 : ℝ) 1) (hκ₂ : κ₂ ∈ Icc (0 : ℝ) 1)
    (henc : (κ₁ = 0 ∧ κ₂ = 1) ∨ (κ₁ = 1 ∧ κ₂ = 0))
    {γdy : DiscreteChannel Bool Bool} (hanti : IsPureAntiDiagDecoder γdy) :
    mutualInfoY P (mkSymmetricEncoder κ₁ κ₂ hκ₁ hκ₂) γdy =
      binEntropyBits (publicZeroProb P) := by
  rw [eq_mkDecoder γdy, mutualInfoY_mkSymmetricEncoder]
  rcases (isPureAntiDiagDecoder_iff γdy).1 hanti with ⟨d0, d1⟩ | ⟨d0, d1⟩
  · rw [d0, d1, symmMutualInfoFun_zero_one_eq_one_zero]
    rcases henc with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · rw [e0, e1, symmMutualInfoFun_one_zero_zero_one]
    · rw [e0, e1, symmMutualInfoFun_one_zero_one_zero]
  · rw [d0, d1]
    rcases henc with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · rw [e0, e1, symmMutualInfoFun_one_zero_zero_one]
    · rw [e0, e1, symmMutualInfoFun_one_zero_one_zero]

private lemma const_encoder_not_nash_aux (P : PMF (Bool × Bool)) {ρ : ℝ}
    (hcross : IsStrictMinCrossPrior P) (hρ : 0 < ρ)
    (b : ℝ) (hb_mem : b ∈ Icc (0 : ℝ) 1) (hb01 : b = 0 ∨ b = 1)
    {γdx γdy : DiscreteChannel Bool Bool}
    (h_enc_00 : encoderObj P ρ (mkSymmetricEncoder 0 0 zero_mem_Icc zero_mem_Icc) γdx γdy ≤
      encoderObj P ρ (mkSymmetricEncoder b b hb_mem hb_mem) γdx γdy)
    (h_enc_11 : encoderObj P ρ (mkSymmetricEncoder 1 1 one_mem_Icc one_mem_Icc) γdx γdy ≤
      encoderObj P ρ (mkSymmetricEncoder b b hb_mem hb_mem) γdx γdy)
    (h_dec : ∀ γdx' γdy' : DiscreteChannel Bool Bool,
      decoderObj P (mkSymmetricEncoder b b hb_mem hb_mem) γdx' γdy' ≤
        decoderObj P (mkSymmetricEncoder b b hb_mem hb_mem) γdx γdy) : False := by
  have hanti := isPureAntiDiagDecoder_of_const_encoder_bestResponse P hcross b hb_mem hb01 h_dec
  have hbr := payoffs_of_isFollowerBestResponse P
    (isSymmetricEncoder_mkSymmetricEncoder b b hb_mem hb_mem) h_dec
  have hbr_ham : hammingLossX P (mkSymmetricEncoder b b hb_mem hb_mem) γdx =
      symmMinHamming P b b := by
    simpa only [encProb00_mkSymmetricEncoder, encProb01_mkSymmetricEncoder] using hbr.2
  rw [isStrictMinCrossPrior_iff] at hcross
  have hu0 : 0 ≤ agreeProb P := by
    rw [agreeProb_def]; exact add_nonneg (prior00_nonneg P) (prior11_nonneg P)
  have hv0 : 0 ≤ disagreeProb P := by
    rw [disagreeProb_def]; exact add_nonneg (prior01_nonneg P) (prior10_nonneg P)
  have hm_pos : 0 < min (privateZeroProb P) (privateOneProb P) :=
    lt_of_le_of_lt (le_min hu0 hv0) hcross
  have hp0_pos : 0 < privateZeroProb P := lt_of_lt_of_le hm_pos (min_le_left _ _)
  have hp1_pos : 0 < privateOneProb P := lt_of_lt_of_le hm_pos (min_le_right _ _)
  have hε₁ := decProb0_mem_Icc γdx
  have hε₂ := decProb1_mem_Icc γdx
  have h01_sum := privateZeroProb_add_privateOneProb P
  have huv_sum := agreeProb_add_disagreeProb P
  have hmi_eq := symmMutualInfoFun_antiDiag_one_one_eq_zero_zero P hanti
  rcases hb01 with rfl | rfl
  · have hham0 : hammingLossX P (mkSymmetricEncoder 0 0 hb_mem hb_mem) γdx = 0 := by
      rw [hbr_ham, symmMinHamming_zero_zero]
    have hham_expr : hammingLossX P (mkSymmetricEncoder 0 0 hb_mem hb_mem) γdx =
        (1 - decProb1 γdx) * privateZeroProb P + decProb0 γdx * privateOneProb P := by
      conv_lhs =>
        rw [eq_mkDecoder γdx, hammingLossX_mkSymmetricEncoder, symmHammingFun_def]
      simp only [zero_mul, add_zero, sub_zero]
      ring
    have ht1_nn : 0 ≤ (1 - decProb1 γdx) * privateZeroProb P :=
      mul_nonneg (sub_nonneg.2 hε₂.2) hp0_pos.le
    have ht2_nn : 0 ≤ decProb0 γdx * privateOneProb P :=
      mul_nonneg hε₁.1 hp1_pos.le
    have hε₁0 : decProb0 γdx = 0 :=
      (mul_eq_zero.1 (by linarith)).resolve_right hp1_pos.ne'
    have hε₂1 : decProb1 γdx = 1 := by
      have h2 : decProb0 γdx * privateOneProb P = 0 := by rw [hε₁0, zero_mul]
      have h0 : (1 - decProb1 γdx) * privateZeroProb P = 0 := by linarith
      exact (sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hp0_pos.ne')).symm
    rw [eq_mkDecoder γdx, eq_mkDecoder γdy,
      encoderObj_mkSymmetricEncoder, encoderObj_mkSymmetricEncoder] at h_enc_11
    simp only [symmEncoderObjFun_def] at h_enc_11
    have hh00 : symmHammingFun P (decProb0 γdx) (decProb1 γdx) 0 0 = 0 := by
      rw [symmHammingFun_def]; simp [hε₁0, hε₂1]
    have hh11 : symmHammingFun P (decProb0 γdx) (decProb1 γdx) 1 1 = 1 := by
      rw [symmHammingFun_def]
      simp only [hε₁0, hε₂1, one_mul, huv_sum, zero_mul, add_zero]
      linarith
    rw [hh00, hh11, hmi_eq] at h_enc_11
    linarith
  · have hham0 : hammingLossX P (mkSymmetricEncoder 1 1 hb_mem hb_mem) γdx = 0 := by
      rw [hbr_ham, symmMinHamming_one_one]
    have hham_expr : hammingLossX P (mkSymmetricEncoder 1 1 hb_mem hb_mem) γdx =
        (1 - decProb0 γdx) * privateZeroProb P + decProb1 γdx * privateOneProb P := by
      conv_lhs =>
        rw [eq_mkDecoder γdx, hammingLossX_mkSymmetricEncoder, symmHammingFun_def]
      dsimp only
      have hag : agreeProb P = 1 - disagreeProb P := by linarith
      have hp1 : privateOneProb P = 1 - privateZeroProb P := by linarith
      rw [hag, hp1]
      ring
    have ht1_nn : 0 ≤ (1 - decProb0 γdx) * privateZeroProb P :=
      mul_nonneg (sub_nonneg.2 hε₁.2) hp0_pos.le
    have ht2_nn : 0 ≤ decProb1 γdx * privateOneProb P :=
      mul_nonneg hε₂.1 hp1_pos.le
    have hε₂0 : decProb1 γdx = 0 :=
      (mul_eq_zero.1 (by linarith)).resolve_right hp1_pos.ne'
    have hε₁1 : decProb0 γdx = 1 := by
      have h2 : decProb1 γdx * privateOneProb P = 0 := by rw [hε₂0, zero_mul]
      have h0 : (1 - decProb0 γdx) * privateZeroProb P = 0 := by linarith
      exact (sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hp0_pos.ne')).symm
    rw [eq_mkDecoder γdx, eq_mkDecoder γdy,
      encoderObj_mkSymmetricEncoder, encoderObj_mkSymmetricEncoder] at h_enc_00
    simp only [symmEncoderObjFun_def] at h_enc_00
    have hh11 : symmHammingFun P (decProb0 γdx) (decProb1 γdx) 1 1 = 0 := by
      rw [symmHammingFun_def]
      simp only [hε₁1, hε₂0, one_mul, huv_sum, zero_mul, add_zero]
      linarith
    have hh00 : symmHammingFun P (decProb0 γdx) (decProb1 γdx) 0 0 = 1 := by
      rw [symmHammingFun_def]
      simp only [hε₁1, hε₂0, zero_mul, add_zero, one_mul]
      linarith
    rw [hh11, hh00, hmi_eq] at h_enc_00
    linarith

private lemma symmMutualInfoFun_kappa_zero_one (P : PMF (Bool × Bool)) (δ₁ δ₂ : ℝ) :
    symmMutualInfoFun P δ₁ δ₂ 0 1 = symmMutualInfoFun P δ₂ δ₁ 1 0 := by
  rw [symmMutualInfoFun_def, symmMutualInfoFun_def]
  simp only [mul_zero, sub_zero, zero_add, mul_one, sub_self, add_zero]

private lemma antidiag_encoder_not_nash_aux (P : PMF (Bool × Bool)) {ρ : ℝ}
    (hcross : IsStrictMinCrossPrior P) (hρ : 0 < ρ)
    (κ₁ κ₂ : ℝ) (hκ₁ : κ₁ ∈ Icc (0 : ℝ) 1) (hκ₂ : κ₂ ∈ Icc (0 : ℝ) 1)
    (henc : (κ₁ = 0 ∧ κ₂ = 1) ∨ (κ₁ = 1 ∧ κ₂ = 0))
    {γdx γdy : DiscreteChannel Bool Bool}
    (h_enc_alt : encoderObj P ρ (mkSymmetricEncoder (1 - κ₁) (1 - κ₂)
        ⟨sub_nonneg.2 hκ₁.2, sub_le_self 1 hκ₁.1⟩
        ⟨sub_nonneg.2 hκ₂.2, sub_le_self 1 hκ₂.1⟩) γdx γdy ≤
      encoderObj P ρ (mkSymmetricEncoder κ₁ κ₂ hκ₁ hκ₂) γdx γdy)
    (h_dec : ∀ γdx' γdy' : DiscreteChannel Bool Bool,
      decoderObj P (mkSymmetricEncoder κ₁ κ₂ hκ₁ hκ₂) γdx' γdy' ≤
        decoderObj P (mkSymmetricEncoder κ₁ κ₂ hκ₁ hκ₂) γdx γdy) : False := by
  have hcross' := hcross
  rw [isStrictMinCrossPrior_iff] at hcross'
  set γe := mkSymmetricEncoder κ₁ κ₂ hκ₁ hκ₂
  have hsym := isSymmetricEncoder_mkSymmetricEncoder κ₁ κ₂ hκ₁ hκ₂
  have hbr := payoffs_of_isFollowerBestResponse P hsym h_dec
  have hflip1 : 1 - κ₁ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hκ₁.2, sub_le_self 1 hκ₁.1⟩
  have hflip2 : 1 - κ₂ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hκ₂.2, sub_le_self 1 hκ₂.1⟩
  have henc_flip : (1 - κ₁ = 0 ∧ 1 - κ₂ = 1) ∨ (1 - κ₁ = 1 ∧ 1 - κ₂ = 0) := by
    rcases henc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have h1 := hbr.1
  rw [eq_mkDecoder γdy, mutualInfoY_mkSymmetricEncoder,
    encProb00_mkSymmetricEncoder, encProb01_mkSymmetricEncoder] at h1
  have hanti : IsPureAntiDiagDecoder γdy := by
    rcases henc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [symmMutualInfoFun_one_zero_zero_one, symmMutualInfoFun_kappa_zero_one] at h1
      have hanti_swap := isPureAntiDiagDecoder_of_symmMutualInfo_one_zero P hcross
        (mkDecoder (decProb1 γdy) (decProb0 γdy) (decProb1_mem_Icc γdy) (decProb0_mem_Icc γdy))
        (by simpa only [decProb0_mkDecoder, decProb1_mkDecoder] using h1)
      rw [isPureAntiDiagDecoder_iff, decProb0_mkDecoder, decProb1_mkDecoder] at hanti_swap
      rw [isPureAntiDiagDecoder_iff]
      tauto
    · rw [symmMutualInfoFun_one_zero_one_zero] at h1
      exact isPureAntiDiagDecoder_of_symmMutualInfo_one_zero P hcross γdy h1
  have hmi_e := mutualInfoY_eq_binEntropy_of_antiDiag P hκ₁ hκ₂ henc hanti
  have hmi_alt := mutualInfoY_eq_binEntropy_of_antiDiag P hflip1 hflip2 henc_flip hanti
  have huv := agreeProb_add_disagreeProb P
  have h01 := privateZeroProb_add_privateOneProb P
  have hth_sum := symmTheta_flip P κ₁ κ₂
  have hmin_th : min (symmTheta P κ₁ κ₂) (1 - symmTheta P κ₁ κ₂) =
      min (agreeProb P) (disagreeProb P) := by
    rcases henc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [symmTheta_zero_one, show 1 - disagreeProb P = agreeProb P by linarith,
        min_comm (disagreeProb P) (agreeProb P)]
    · rw [symmTheta_one_zero, show 1 - agreeProb P = disagreeProb P by linarith]
  have hlt_th : min (symmTheta P κ₁ κ₂) (1 - symmTheta P κ₁ κ₂) <
      max (symmTheta P κ₁ κ₂) (1 - symmTheta P κ₁ κ₂) := by
    have hm_half : min (privateZeroProb P) (privateOneProb P) ≤ 1 / 2 := by
      linarith [min_le_left (privateZeroProb P) (privateOneProb P),
        min_le_right (privateZeroProb P) (privateOneProb P)]
    have hlt_half : min (symmTheta P κ₁ κ₂) (1 - symmTheta P κ₁ κ₂) < 1 / 2 := by linarith
    rcases le_total (symmTheta P κ₁ κ₂) (1 - symmTheta P κ₁ κ₂) with h | h
    · rw [min_eq_left h] at hlt_half
      rw [min_eq_left h, max_eq_right h]
      linarith
    · rw [min_eq_right h] at hlt_half
      rw [min_eq_right h, max_eq_left h]
      linarith
  have hham_e : hammingLossX P γe γdx = min (symmTheta P κ₁ κ₂) (1 - symmTheta P κ₁ κ₂) := by
    rw [hbr.2, symmMinHamming_def, encProb00_mkSymmetricEncoder, encProb01_mkSymmetricEncoder,
      hmin_th, min_comm (min _ _), min_eq_left hcross'.le]
  have hε₁ := decProb0_mem_Icc γdx
  have hε₂ := decProb1_mem_Icc γdx
  have hham_alt : hammingLossX P (mkSymmetricEncoder (1 - κ₁) (1 - κ₂) hflip1 hflip2) γdx =
      max (symmTheta P κ₁ κ₂) (1 - symmTheta P κ₁ κ₂) := by
    have hham_e' := hham_e
    rw [eq_mkDecoder γdx, hammingLossX_mkSymmetricEncoder] at hham_e' ⊢
    rcases le_total (symmTheta P κ₁ κ₂) (1 - symmTheta P κ₁ κ₂) with h | h
    · rw [min_eq_left h] at hham_e' hmin_th
      rw [max_eq_right h]
      have hp0_gt : 0 < privateZeroProb P - symmTheta P κ₁ κ₂ := by
        linarith [min_le_left (privateZeroProb P) (privateOneProb P)]
      have hp1_gt : 0 < privateOneProb P - symmTheta P κ₁ κ₂ := by
        linarith [min_le_right (privateZeroProb P) (privateOneProb P)]
      have hdiff : symmHammingFun P (decProb0 γdx) (decProb1 γdx) κ₁ κ₂ - symmTheta P κ₁ κ₂ =
          (1 - decProb1 γdx) * (privateZeroProb P - symmTheta P κ₁ κ₂) +
            decProb0 γdx * (privateOneProb P - symmTheta P κ₁ κ₂) := by
        rw [symmHammingFun_def, ← symmTheta_def]
        ring
      have ht1_nn : 0 ≤ (1 - decProb1 γdx) * (privateZeroProb P - symmTheta P κ₁ κ₂) :=
        mul_nonneg (sub_nonneg.2 hε₂.2) hp0_gt.le
      have ht2_nn : 0 ≤ decProb0 γdx * (privateOneProb P - symmTheta P κ₁ κ₂) :=
        mul_nonneg hε₁.1 hp1_gt.le
      have hε₁0 : decProb0 γdx = 0 :=
        (mul_eq_zero.1 (by linarith)).resolve_right hp1_gt.ne'
      have hε₂1 : decProb1 γdx = 1 := by
        have h2 : decProb0 γdx * (privateOneProb P - symmTheta P κ₁ κ₂) = 0 := by
          rw [hε₁0, zero_mul]
        have h0 : (1 - decProb1 γdx) * (privateZeroProb P - symmTheta P κ₁ κ₂) = 0 := by
          linarith
        exact (sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hp0_gt.ne')).symm
      rw [hε₁0, hε₂1, symmHammingFun_zero_one, hth_sum]
    · rw [min_eq_right h] at hham_e' hmin_th
      rw [max_eq_left h]
      have hp0_gt : 0 < symmTheta P κ₁ κ₂ - privateZeroProb P := by
        linarith [min_le_right (privateZeroProb P) (privateOneProb P)]
      have hp1_gt : 0 < symmTheta P κ₁ κ₂ - privateOneProb P := by
        linarith [min_le_left (privateZeroProb P) (privateOneProb P)]
      have hdiff : symmHammingFun P (decProb0 γdx) (decProb1 γdx) κ₁ κ₂ -
            (1 - symmTheta P κ₁ κ₂) =
          (1 - decProb0 γdx) * (symmTheta P κ₁ κ₂ - privateOneProb P) +
            decProb1 γdx * (symmTheta P κ₁ κ₂ - privateZeroProb P) := by
        have hp1_eq : privateOneProb P = 1 - privateZeroProb P := by linarith
        rw [symmHammingFun_def, ← symmTheta_def, hp1_eq]
        ring
      have ht1_nn : 0 ≤ (1 - decProb0 γdx) * (symmTheta P κ₁ κ₂ - privateOneProb P) :=
        mul_nonneg (sub_nonneg.2 hε₁.2) hp1_gt.le
      have ht2_nn : 0 ≤ decProb1 γdx * (symmTheta P κ₁ κ₂ - privateZeroProb P) :=
        mul_nonneg hε₂.1 hp0_gt.le
      have hsum0 : (1 - decProb0 γdx) * (symmTheta P κ₁ κ₂ - privateOneProb P) +
          decProb1 γdx * (symmTheta P κ₁ κ₂ - privateZeroProb P) = 0 := by
        linarith
      have hε₂0 : decProb1 γdx = 0 :=
        (mul_eq_zero.1 (by linarith)).resolve_right hp0_gt.ne'
      have hε₁1 : decProb0 γdx = 1 := by
        have h2 : decProb1 γdx * (symmTheta P κ₁ κ₂ - privateZeroProb P) = 0 := by
          rw [hε₂0, zero_mul]
        have h0 : (1 - decProb0 γdx) * (symmTheta P κ₁ κ₂ - privateOneProb P) = 0 := by
          linarith
        exact (sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hp1_gt.ne')).symm
      rw [hε₁1, hε₂0, symmHammingFun_one_zero, hth_sum, sub_sub_cancel]
  rw [encoderObj_def, encoderObj_def, hmi_e, hmi_alt, hham_e, hham_alt] at h_enc_alt
  nlinarith

private lemma pure_symmetric_encoder_not_equilibrium_aux (P : PMF (Bool × Bool)) {ρ : ℝ}
    (hcross : IsStrictMinCrossPrior P) (hρ : 0 < ρ)
    {γe : DiscreteChannel (Bool × Bool) Bool} (hpure : IsPureSymmetricEncoder γe)
    {γdx γdy : DiscreteChannel Bool Bool}
    (h_enc_00 : encoderObj P ρ (mkSymmetricEncoder 0 0 zero_mem_Icc zero_mem_Icc) γdx γdy ≤
      encoderObj P ρ γe γdx γdy)
    (h_enc_01 : encoderObj P ρ (mkSymmetricEncoder 0 1 zero_mem_Icc one_mem_Icc) γdx γdy ≤
      encoderObj P ρ γe γdx γdy)
    (h_enc_10 : encoderObj P ρ (mkSymmetricEncoder 1 0 one_mem_Icc zero_mem_Icc) γdx γdy ≤
      encoderObj P ρ γe γdx γdy)
    (h_enc_11 : encoderObj P ρ (mkSymmetricEncoder 1 1 one_mem_Icc one_mem_Icc) γdx γdy ≤
      encoderObj P ρ γe γdx γdy)
    (h_dec : ∀ γdx' γdy' : DiscreteChannel Bool Bool,
      decoderObj P γe γdx' γdy' ≤ decoderObj P γe γdx γdy) : False := by
  rw [isPureSymmetricEncoder_iff] at hpure
  rcases hpure with ⟨hsym, hκ₁_pure, hκ₂_pure⟩
  rcases hκ₁_pure with hκ₁0 | hκ₁1 <;> rcases hκ₂_pure with hκ₂0 | hκ₂1
  · have heq := mkSymmetricEncoder_eq_of_encProb hsym (h₁ := zero_mem_Icc) (h₂ := zero_mem_Icc)
      hκ₁0 hκ₂0
    rw [heq] at h_enc_00 h_enc_11 h_dec
    exact const_encoder_not_nash_aux P hcross hρ 0 zero_mem_Icc (Or.inl rfl)
      h_enc_00 h_enc_11 h_dec
  · have heq := mkSymmetricEncoder_eq_of_encProb hsym (h₁ := zero_mem_Icc) (h₂ := one_mem_Icc)
      hκ₁0 hκ₂1
    rw [heq] at h_enc_10 h_dec
    have hmeq : mkSymmetricEncoder (1 - 0) (1 - 1)
        ⟨sub_nonneg.2 (by norm_num), sub_le_self 1 (by norm_num)⟩
        ⟨sub_nonneg.2 (by norm_num), sub_le_self 1 (by norm_num)⟩ =
        mkSymmetricEncoder 1 0 one_mem_Icc zero_mem_Icc := by
      congr 1 <;> norm_num
    exact antidiag_encoder_not_nash_aux P hcross hρ 0 1 zero_mem_Icc one_mem_Icc
      (Or.inl ⟨rfl, rfl⟩) (hmeq ▸ h_enc_10) h_dec
  · have heq := mkSymmetricEncoder_eq_of_encProb hsym (h₁ := one_mem_Icc) (h₂ := zero_mem_Icc)
      hκ₁1 hκ₂0
    rw [heq] at h_enc_01 h_dec
    have hmeq : mkSymmetricEncoder (1 - 1) (1 - 0)
        ⟨sub_nonneg.2 (by norm_num), sub_le_self 1 (by norm_num)⟩
        ⟨sub_nonneg.2 (by norm_num), sub_le_self 1 (by norm_num)⟩ =
        mkSymmetricEncoder 0 1 zero_mem_Icc one_mem_Icc := by
      congr 1 <;> norm_num
    exact antidiag_encoder_not_nash_aux P hcross hρ 1 0 one_mem_Icc zero_mem_Icc
      (Or.inr ⟨rfl, rfl⟩) (hmeq ▸ h_enc_01) h_dec
  · have heq := mkSymmetricEncoder_eq_of_encProb hsym (h₁ := one_mem_Icc) (h₂ := one_mem_Icc)
      hκ₁1 hκ₂1
    rw [heq] at h_enc_00 h_enc_11 h_dec
    exact const_encoder_not_nash_aux P hcross hρ 1 one_mem_Icc (Or.inr rfl)
      h_enc_00 h_enc_11 h_dec

/-- When the cross-diagonal prior minimum is strictly smaller than the private marginal minimum
($\min\{a+d, b+c\} < \min\{a+b, c+d\}$, `IsStrictMinCrossPrior P`) and the privacy weight satisfies
$\rho > 0$, no pure-strategy Nash equilibrium exists. -/
theorem not_isPurePrivacyNashEquilibrium_case2 (P : PMF (Bool × Bool)) {ρ : ℝ}
    (hcross : IsStrictMinCrossPrior P) (hρ : 0 < ρ) :
    ¬ ∃ (γe : DiscreteChannel (Bool × Bool) Bool) (γdx γdy : DiscreteChannel Bool Bool),
      IsPurePrivacyNashEquilibrium P ρ γe γdx γdy := by
  rintro ⟨γe, γdx, γdy, hne⟩
  rw [isPurePrivacyNashEquilibrium_iff] at hne
  rcases hne with ⟨hpure_e, _, _, he_opt, hd_opt⟩
  have hsym_e : IsSymmetricEncoder γe := ((isPureSymmetricEncoder_iff γe).1 hpure_e).1
  have hpure_mk : ∀ κ₁' κ₂' (h1 : κ₁' ∈ Icc (0 : ℝ) 1) (h2 : κ₂' ∈ Icc (0 : ℝ) 1),
      (κ₁' = 0 ∨ κ₁' = 1) → (κ₂' = 0 ∨ κ₂' = 1) →
      IsPureSymmetricEncoder (mkSymmetricEncoder κ₁' κ₂' h1 h2) := fun κ₁' κ₂' h1 h2 hk1 hk2 ↦ by
    simp [isPureSymmetricEncoder_iff, hk1, hk2]
  have hd_all : ∀ γdx' γdy' : DiscreteChannel Bool Bool,
      decoderObj P γe γdx' γdy' ≤ decoderObj P γe γdx γdy := by
    intro γdx' γdy'
    have hmax_mi := convexOn_Icc_prod_le_extreme
      (convexOn_symmMutualInfoFun_delta P (encProb00_mem_Icc γe) (encProb01_mem_Icc γe))
      (decProb0_mem_Icc γdy') (decProb1_mem_Icc γdy')
    have h0_le : 0 ≤ symmMutualInfoFun P 1 0 (encProb00 γe) (encProb01 γe) :=
      symmMutualInfoFun_one_zero_nonneg P (encProb00_mem_Icc γe) (encProb01_mem_Icc γe)
    rw [symmMutualInfoFun_zero_zero, symmMutualInfoFun_one_one,
      symmMutualInfoFun_zero_one_eq_one_zero] at hmax_mi
    have hmi_le_10 : mutualInfoY P γe γdy' ≤
        mutualInfoY P γe (mkDecoder 1 0 one_mem_Icc zero_mem_Icc) := by
      rw [eq_mkSymmetricEncoder_of_isSymmetricEncoder hsym_e, eq_mkDecoder γdy',
        mutualInfoY_mkSymmetricEncoder, mutualInfoY_mkSymmetricEncoder]
      rcases le_max_iff.mp hmax_mi with hL | hR
      · rcases le_max_iff.mp hL with h00 | h01
        · exact h00.trans h0_le
        · exact h01
      · rcases le_max_iff.mp hR with h10 | h11
        · exact h10
        · exact h11.trans h0_le
    have hham_le : hammingLossX P γe (optDecoderX P (encProb00 γe) (encProb01 γe)) ≤
        hammingLossX P γe γdx' := by
      have h := hammingLossX_optDecoderX_le P (encProb00_mem_Icc γe) (encProb01_mem_Icc γe) γdx'
      rwa [← eq_mkSymmetricEncoder_of_isSymmetricEncoder hsym_e] at h
    have hpure_dx0 : IsPureDecoder (optDecoderX P (encProb00 γe) (encProb01 γe)) :=
      isPureDecoder_optDecoderX P _ _
    have hpure_dy0 : IsPureDecoder (mkDecoder 1 0 one_mem_Icc zero_mem_Icc) := by
      simp [isPureDecoder_iff]
    have hbr_pure := hd_opt (optDecoderX P (encProb00 γe) (encProb01 γe))
      (mkDecoder 1 0 one_mem_Icc zero_mem_Icc) hpure_dx0 hpure_dy0
    rw [decoderObj_def, decoderObj_def] at hbr_pure ⊢
    linarith
  exact pure_symmetric_encoder_not_equilibrium_aux P hcross hρ hpure_e
    (he_opt _ (hpure_mk 0 0 zero_mem_Icc zero_mem_Icc (Or.inl rfl) (Or.inl rfl)))
    (he_opt _ (hpure_mk 0 1 zero_mem_Icc one_mem_Icc (Or.inl rfl) (Or.inr rfl)))
    (he_opt _ (hpure_mk 1 0 one_mem_Icc zero_mem_Icc (Or.inr rfl) (Or.inl rfl)))
    (he_opt _ (hpure_mk 1 1 one_mem_Icc one_mem_Icc (Or.inr rfl) (Or.inr rfl)))
    hd_all

/-- When the cross-diagonal prior minimum is strictly smaller than the private marginal minimum
(`IsStrictMinCrossPrior P`) and $\rho > 0$, no deterministic symmetric encoder and deterministic
decoders can form a symmetric Nash equilibrium against all stochastic deviations. -/
theorem not_pure_isSymmetricPrivacyNashEquilibrium_case2 (P : PMF (Bool × Bool)) {ρ : ℝ}
    (hcross : IsStrictMinCrossPrior P) (hρ : 0 < ρ) :
    ¬ ∃ (γe : DiscreteChannel (Bool × Bool) Bool) (γdx γdy : DiscreteChannel Bool Bool),
      IsPureSymmetricEncoder γe ∧ IsPureDecoder γdx ∧ IsPureDecoder γdy ∧
        IsSymmetricPrivacyNashEquilibrium P ρ γe γdx γdy := by
  rintro ⟨γe, γdx, γdy, hpure_e, hpure_dx, hpure_dy, hne⟩
  rw [isSymmetricPrivacyNashEquilibrium_iff] at hne
  refine not_isPurePrivacyNashEquilibrium_case2 P hcross hρ ⟨γe, γdx, γdy, ?_⟩
  rw [isPurePrivacyNashEquilibrium_iff]
  exact ⟨hpure_e, hpure_dx, hpure_dy,
    fun γe' hp' ↦ hne.2.1 γe' ((isPureSymmetricEncoder_iff γe').1 hp').1,
    fun γdx' γdy' _ _ ↦ hne.2.2 γdx' γdy'⟩

/-- When the cross-diagonal prior minimum is strictly smaller than the private marginal minimum
(`IsStrictMinCrossPrior P`) and $\rho > 0$, no deterministic symmetric encoder and deterministic
decoders can form an unconstrained Nash equilibrium against all stochastic deviations. -/
theorem not_pure_isPrivacyNashEquilibrium_case2 (P : PMF (Bool × Bool)) {ρ : ℝ}
    (hcross : IsStrictMinCrossPrior P) (hρ : 0 < ρ) :
    ¬ ∃ (γe : DiscreteChannel (Bool × Bool) Bool) (γdx γdy : DiscreteChannel Bool Bool),
      IsPureSymmetricEncoder γe ∧ IsPureDecoder γdx ∧ IsPureDecoder γdy ∧
        IsPrivacyNashEquilibrium P ρ γe γdx γdy := by
  rintro ⟨γe, γdx, γdy, hpure_e, hpure_dx, hpure_dy, hne⟩
  have hsym_e : IsSymmetricEncoder γe := ((isPureSymmetricEncoder_iff γe).1 hpure_e).1
  exact not_pure_isSymmetricPrivacyNashEquilibrium_case2 P hcross hρ
    ⟨γe, γdx, γdy, hpure_e, hpure_dx, hpure_dy, hne.isSymmetric hsym_e⟩

end Papers.arxiv_2111_05947
