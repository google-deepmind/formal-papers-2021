module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Sypherd, Richard Nock, Lalitha
   Sankar, "Being Properly Improper", arXiv:2106.09920 (v2), https://arxiv.org/abs/2106.09920.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_09920.Defs
public import Papers.arxiv_2106_09920.CPELosses
public import Papers.arxiv_2106_09920.AlphaLoss

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Clipped Pseudo-Inverse Links for General CPE Losses and `α`-Loss

Formalizes `f_ℓ`, `f̃⁻¹` (`lemINVERTLP`), source-note counterexamples, `α`-loss CIL
(`lemPILalphaloss`, `eq:tildefupdate`), and `remDer` (`arXiv:2106.09920v2`) under standard Lean
axioms.
-/

public section
namespace Papers.arxiv_2106_09920
open Set Filter
open scoped Topology

/-! ### Section 1: General clipped link and clipped inverse link (`lemINVERTLP`) -/

/-- Normalization factor `a_ℓ⁻ = ℓ₁(0) / (ℓ₁(0) - ℓ₁(1 / 2))` for the left clipped branch. -/
noncomputable def clippedScalePos (ℓ₁ : ℝ → ℝ) : ℝ := ℓ₁ 0 / (ℓ₁ 0 - ℓ₁ (1 / 2))
lemma clippedScalePos_def (ℓ₁ : ℝ → ℝ) : clippedScalePos ℓ₁ = ℓ₁ 0 / (ℓ₁ 0 - ℓ₁ (1 / 2)) := by rfl
/-- Normalization factor `a_ℓ⁺ = ℓ₂(1) / (ℓ₂(1) - ℓ₂(1 / 2))` for the right clipped branch. -/
noncomputable def clippedScaleNeg (ℓ₂ : ℝ → ℝ) : ℝ := ℓ₂ 1 / (ℓ₂ 1 - ℓ₂ (1 / 2))
lemma clippedScaleNeg_def (ℓ₂ : ℝ → ℝ) : clippedScaleNeg ℓ₂ = ℓ₂ 1 / (ℓ₂ 1 - ℓ₂ (1 / 2)) := by rfl
/-- Left branch `f_ℓ⁻(u) = a_ℓ⁻ · (ℓ₁(1 / 2) - ℓ₁(t(u)))` of the clipped link. -/
noncomputable def clippedLinkNeg (ℓ₁ t : ℝ → ℝ) (u : ℝ) : ℝ :=
  clippedScalePos ℓ₁ * (ℓ₁ (1 / 2) - ℓ₁ (t u))
lemma clippedLinkNeg_def (ℓ₁ t : ℝ → ℝ) (u : ℝ) : clippedLinkNeg ℓ₁ t u = clippedScalePos ℓ₁ *
    (ℓ₁ (1 / 2) - ℓ₁ (t u)) := by rfl
/-- Right branch `f_ℓ⁺(u) = a_ℓ⁺ · (ℓ₂(t(u)) - ℓ₂(1 / 2))` of the clipped link. -/
noncomputable def clippedLinkPos (ℓ₂ t : ℝ → ℝ) (u : ℝ) : ℝ :=
  clippedScaleNeg ℓ₂ * (ℓ₂ (t u) - ℓ₂ (1 / 2))
lemma clippedLinkPos_def (ℓ₂ t : ℝ → ℝ) (u : ℝ) : clippedLinkPos ℓ₂ t u = clippedScaleNeg ℓ₂ *
    (ℓ₂ (t u) - ℓ₂ (1 / 2)) := by rfl
/-- General clipped link `f_ℓ(u)` (`main.tex:1679–1680`). -/
noncomputable def clippedLink (ℓ₁ ℓ₂ t : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u ≤ 1 / 2 then clippedLinkNeg ℓ₁ t u else clippedLinkPos ℓ₂ t u
lemma clippedLink_def (ℓ₁ ℓ₂ t : ℝ → ℝ) (u : ℝ) : clippedLink ℓ₁ ℓ₂ t u =
    if u ≤ 1 / 2 then clippedLinkNeg ℓ₁ t u else clippedLinkPos ℓ₂ t u := by rfl
lemma clippedLink_of_le (ℓ₁ ℓ₂ t : ℝ → ℝ) {u : ℝ} (hu : u ≤ 1 / 2) :
    clippedLink ℓ₁ ℓ₂ t u = clippedLinkNeg ℓ₁ t u := by exact ite_eq_left_iff.mpr (absurd hu)
lemma clippedLink_of_gt (ℓ₁ ℓ₂ t : ℝ → ℝ) {u : ℝ} (hu : 1 / 2 < u) : clippedLink ℓ₁ ℓ₂ t
    u = clippedLinkPos ℓ₂ t u := by exact ite_eq_right_iff.mpr fun h ↦ absurd hu h.not_gt
/-- General clipped inverse link (CIL) `f̃⁻¹(z)` (`main.tex:1702`, Lemma `lemINVERTLP`). -/
noncomputable def clippedInvLink (ℓ₁ ℓ₂ ℓ₁Inv ℓ₂Inv tInv : ℝ → ℝ) (z : ℝ) : ℝ := if z < -ℓ₁ 0
  then 0 else if z < 0 then tInv (ℓ₁Inv (((ℓ₁ (1 / 2) - ℓ₁ 0) / ℓ₁ 0) * z + ℓ₁ (1 / 2))) else
  if z < ℓ₂ 1 then tInv (ℓ₂Inv (((ℓ₂ 1 - ℓ₂ (1 / 2)) / ℓ₂ 1) * z + ℓ₂ (1 / 2))) else 1
lemma clippedInvLink_def (ℓ₁ ℓ₂ ℓ₁Inv ℓ₂Inv tInv : ℝ → ℝ) (z : ℝ) : clippedInvLink ℓ₁ ℓ₂ ℓ₁Inv
    ℓ₂Inv tInv z = if z < -ℓ₁ 0 then 0 else if z < 0 then tInv (ℓ₁Inv (((ℓ₁ (1 / 2) - ℓ₁ 0) /
    ℓ₁ 0) * z + ℓ₁ (1 / 2))) else if z < ℓ₂ 1 then tInv (ℓ₂Inv (((ℓ₂ 1 - ℓ₂ (1 / 2)) / ℓ₂ 1) *
    z + ℓ₂ (1 / 2))) else 1 := by rfl
private lemma clL {f g t : ℝ → ℝ} {u} (h : u ≤ 1 / 2) : clippedLink f g t u = clippedScalePos f
    * (f (1 / 2) - f (t u)) := by rw [clippedLink_of_le _ _ _ h, clippedLinkNeg_def]
private lemma clR {f g t : ℝ → ℝ} {u} (h : 1 / 2 < u) : clippedLink f g t u = clippedScaleNeg g
    * (g (t u) - g (1 / 2)) := by rw [clippedLink_of_gt _ _ _ h, clippedLinkPos_def]
private lemma cLt {f g a b k z} (h : z < -f 0) : clippedInvLink f g a b k z = 0 := by
  rw [clippedInvLink_def, ite_eq_left_iff.mpr (absurd h)]
private lemma cN {f g a b k z} (h1 : -f 0 ≤ z) (h2 : z < 0) : clippedInvLink f g a b k z = k (a
    (((f (1 / 2) - f 0) / f 0) * z + f (1 / 2))) := by rw [clippedInvLink]; split_ifs <;> linarith
private lemma cP {f g a b k z} (h0 : 0 < f 0) (h1 : 0 ≤ z) (h2 : z < g 1) : clippedInvLink f g
    a b k z = k (b (((g 1 - g (1 / 2)) / g 1) * z + g (1 / 2))) := by
  rw [clippedInvLink_def]; split_ifs <;> linarith
private lemma cG {f g a b k z} (h0 : 0 < f 0) (h1 : 0 ≤ g 1) (h : g 1 ≤ z) :
    clippedInvLink f g a b k z = 1 := by rw [clippedInvLink_def]; split_ifs <;> linarith
/-- Under **(S)**, extreme zeroes, and boundary properness, `clippedLink` matches
`-(ℓ₁(t(u)) - ℓ₂(t(u)))` at `u ∈ {0, 1 / 2, 1}` (`main.tex:1702`). -/
theorem clippedLink_eq_neg_bayesRiskDeriv_values {ℓ₁ ℓ₂ t : ℝ → ℝ} (hS : (CPELoss.ofReal ℓ₁
    ℓ₂).IsSymmetric) (ht0 : t 0 = 0) (ht_half : t (1 / 2) = 1 / 2) (ht1 : t 1 = 1) (h1 : ℓ₁ 1 = 0)
    (h2 : ℓ₂ 0 = 0) (h_ne₁ : ℓ₁ 0 ≠ ℓ₁ (1 / 2)) (h_ne₂ : ℓ₂ 1 ≠ ℓ₂ (1 / 2)) : ∀ u ∈ ({0, 1 / 2, 1}
    : Set ℝ), clippedLink ℓ₁ ℓ₂ t u = -(ℓ₁ (t u) - ℓ₂ (t u)) := by
  rw [CPELoss.isSymmetric_iff] at hS
  rintro u (rfl | rfl | rfl)
  · rw [clL (by norm_num), clippedScalePos_def, ht0, h2]; field_simp [sub_ne_zero.2 h_ne₁]; ring
  · rw [clL le_rfl, ht_half]
    have hs := hS (1 / 2) (by norm_num)
    simp only [CPELoss.ofReal_lossPos, CPELoss.ofReal_lossNeg, EReal.coe_eq_coe_iff] at hs
    norm_num at hs ⊢; linarith
  · rw [clR (by norm_num), clippedScaleNeg_def, ht1, h1]; field_simp [sub_ne_zero.2 h_ne₂]; ring
private lemma cbnd {f₁ f₂ : ℝ → ℝ} (h1 : f₁ 1 = 0) (h2 : f₂ 0 = 0) (ha : StrictAntiOn f₁
    (Icc 0 1)) (hm : StrictMonoOn f₂ (Icc 0 1)) : (f₁ (1 / 2) < f₁ 0 ∧ 0 < f₁ 0) ∧ (f₂ (1 / 2) <
    f₂ 1 ∧ 0 < f₂ 1) := ⟨⟨ha (by norm_num) (by norm_num) (by norm_num), lt_of_eq_of_lt h1.symm
  (ha (by norm_num) (by norm_num) one_pos)⟩, ⟨hm (by norm_num) (by norm_num) (by norm_num),
  lt_of_eq_of_lt h2.symm (hm (by norm_num) (by norm_num) one_pos)⟩⟩
private lemma affM {a b z : ℝ} (ha : 0 < a) (hab : b < a) : (z ∈ Ioo 0 a → ((a - b) / a) * z + b
    ∈ Ioo b a) ∧ (z ∈ Icc 0 a → ((a - b) / a) * z + b ∈ Icc b a) :=
  have := div_pos (sub_pos.mpr hab) ha; have := div_mul_cancel₀ (a - b) ha.ne'
  ⟨fun ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
private lemma affN {a b z : ℝ} (ha : 0 < a) (hab : b < a) : (z ∈ Ioo (-a) 0 → ((b - a) / a) * z
    + b ∈ Ioo b a) ∧ (z ∈ Icc (-a) 0 → ((b - a) / a) * z + b ∈ Icc b a) :=
  have e : ((b - a) / a) * z + b = ((a - b) / a) * (-z) + b := by ring
  ⟨fun h ↦ e ▸ (affM ha hab).1 ⟨neg_pos.mpr h.2, neg_lt.mpr h.1⟩, fun h ↦ e ▸ (affM ha hab).2
    ⟨neg_nonneg.mpr h.2, neg_le.mpr h.1⟩⟩
private lemma affI {a b y : ℝ} (ha : a ≠ 0) (hab : b ≠ a) : ((b - a) / a) * (a / (a - b) *
    (b - y)) + b = y ∧ ((a - b) / a) * (a / (a - b) * (y - b)) + b = y := by
  constructor <;> (field_simp [ha, sub_ne_zero.mpr hab.symm]; ring)
private lemma affA {a b : ℝ} (ha : a ≠ 0) : ((b - a) / a) * (-a) + b = a ∧ ((a - b) / a) * a +
    b = a := by constructor <;> (field_simp [ha]; ring)
private lemma rInv {f g : ℝ → ℝ} {a b c d} (hc : ContinuousOn f (Icc a b)) (hg : ∀ x ∈ Icc a b,
    g (f x) = x) (hiv : Icc c d ⊆ f '' Icc a b) : (∀ y ∈ Icc c d, g y ∈ Icc a b ∧ f (g y) = y) ∧
    ContinuousOn g (Icc c d) :=
  let hr y (hy : y ∈ Icc c d) := let ⟨x, hx, h⟩ := hiv hy; ⟨h ▸ (hg x hx).symm ▸ hx, h ▸
    congrArg f (hg x hx)⟩
  ⟨hr, continuousOn_iff_isClosed.mpr fun C hC ↦ ⟨f '' (Icc a b ∩ C), ((isCompact_Icc.inter_right
    hC).image_of_continuousOn (hc.mono inter_subset_left)).isClosed, by
      ext; simp only [mem_inter_iff, mem_preimage, mem_image]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨_, ⟨(hr _ h2).1, h1⟩, (hr _ h2).2⟩, h2⟩, fun ⟨⟨_, ⟨hx, h⟩, e⟩, h2⟩
        ↦ ⟨e ▸ (hg _ hx).symm ▸ h, h2⟩⟩⟩⟩
private lemma cont4 {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (h1 : ContinuousOn f
    (Iic a)) (h2 : ContinuousOn f (Icc a b)) (h3 : ContinuousOn f (Icc b c)) (h4 : ContinuousOn f
    (Ici c)) : Continuous f := continuousOn_univ.mp <| Iic_union_Ici (a := b) ▸
  (Iic_union_Icc_eq_Iic hab ▸ h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc).union_of_isClosed
  (Icc_union_Ici_eq_Ici hbc ▸ h3.union_of_isClosed h4 isClosed_Icc isClosed_Ici) isClosed_Iic
  isClosed_Ici
private lemma invAt {t j : ℝ → ℝ} {a} (ha : t a = a) (hj : j (t a) = a) : j a = a := by
  rwa [ha] at hj
/-- Left inversion on `[0, 1]`: `clippedInvLink` inverts `clippedLink` on `[0, 1]`. -/
theorem clippedInvLink_leftInverse_clippedLink {ℓ₁ ℓ₂ ℓ₁Inv ℓ₂Inv t tInv : ℝ → ℝ}
    (hℓ₁_1 : ℓ₁ 1 = 0) (hℓ₂_0 : ℓ₂ 0 = 0) (hℓ₁_anti : StrictAntiOn ℓ₁ (Icc 0 1)) (hℓ₂_mono :
    StrictMonoOn ℓ₂ (Icc 0 1)) (ht_mono : StrictMonoOn t (Icc 0 1)) (ht0 : t 0 = 0) (ht_half : t
    (1 / 2) = 1 / 2) (ht1 : t 1 = 1) (hℓ₁Inv : ∀ x ∈ Icc (0 : ℝ) 1, ℓ₁Inv (ℓ₁ x) = x) (hℓ₂Inv : ∀
    x ∈ Icc (0 : ℝ) 1, ℓ₂Inv (ℓ₂ x) = x) (htInv : ∀ u ∈ Icc (0 : ℝ) 1, tInv (t u) = u) : ∀ u ∈
    Icc (0 : ℝ) 1, clippedInvLink ℓ₁ ℓ₂ ℓ₁Inv ℓ₂Inv tInv (clippedLink ℓ₁ ℓ₂ t u) = u := by
  obtain ⟨⟨hh0, h0p⟩, ⟨hh1, h1p⟩⟩ := cbnd hℓ₁_1 hℓ₂_0 hℓ₁_anti hℓ₂_mono; intro u hu
  have htu : t u ∈ Icc 0 1 := ⟨ht0 ▸ ht_mono.monotoneOn (by norm_num) hu hu.1, ht1 ▸
    ht_mono.monotoneOn hu (by norm_num) hu.2⟩
  rcases lt_trichotomy u (1 / 2) with hlt | rfl | hgt
  · have hd := sub_pos.mpr hh0; have := hℓ₁_anti.antitoneOn (by norm_num) htu htu.1
    have := hℓ₁_anti htu (by norm_num) (ht_half ▸ ht_mono hu (by norm_num) hlt)
    rw [clL hlt.le, clippedScalePos_def, cN ((div_mul_eq_mul_div (ℓ₁ 0) (ℓ₁ 0 - ℓ₁ (1 / 2))
      (ℓ₁ (1 / 2) - ℓ₁ (t u))).symm ▸ (le_div_iff₀ hd).mpr (by nlinarith))
      (mul_neg_of_pos_of_neg (div_pos h0p hd) (by linarith)), (affI h0p.ne'
      hh0.ne).1, hℓ₁Inv _ htu, htInv u hu]
  · rw [clL le_rfl, ht_half, sub_self, mul_zero, cP h0p le_rfl h1p, mul_zero, zero_add, hℓ₂Inv _
      (by norm_num), invAt ht_half (htInv _ (by norm_num))]
  · rcases hu.2.eq_or_lt with rfl | hlt
    · rw [clR (by norm_num), clippedScaleNeg_def, ht1, div_mul_cancel₀ _ (sub_pos.mpr hh1).ne',
        cG h0p h1p.le le_rfl]
    · have hd := sub_pos.mpr hh1; have := hℓ₂_mono htu (by norm_num) (ht1 ▸ ht_mono hu
        (by norm_num) hlt); have := hℓ₂_mono (by norm_num) htu (ht_half ▸ ht_mono (by norm_num) hu
        hgt); rw [clR hgt, clippedScaleNeg_def, cP h0p (mul_nonneg (div_pos h1p hd).le (by
        linarith)) ((div_mul_eq_mul_div (ℓ₂ 1) (ℓ₂ 1 - ℓ₂ (1 / 2))
        (ℓ₂ (t u) - ℓ₂ (1 / 2))).symm ▸ (div_lt_iff₀ hd).mpr (by nlinarith)), (affI
        h1p.ne' hh1.ne).2, hℓ₂Inv _ htu, htInv u hu]
private lemma mIoo {f g : ℝ → ℝ} {a b w} (hm : StrictMonoOn f (Icc 0 1)) (ha : a ∈ Icc 0 1) (hb :
    b ∈ Icc 0 1) (hr : g w ∈ Icc 0 1 ∧ f (g w) = w) (hw : w ∈ Ioo (f a) (f b)) : g w ∈ Ioo a b :=
  ⟨(hm.lt_iff_lt ha hr.1).mp (hr.2.symm ▸ hw.1), (hm.lt_iff_lt hr.1 hb).mp (hr.2.symm ▸ hw.2)⟩
private lemma cbra {ℓ₁ ℓ₂ i₁ i₂ t j : ℝ → ℝ} (hh0 : ℓ₁ (1 / 2) < ℓ₁ 0) (h0p : 0 < ℓ₁ 0) (hh1 :
    ℓ₂ (1 / 2) < ℓ₂ 1) (h1p : 0 < ℓ₂ 1) (ha : StrictAntiOn ℓ₁ (Icc 0 1)) (hm : StrictMonoOn ℓ₂
    (Icc 0 1)) (htm : StrictMonoOn t (Icc 0 1)) (ht0 : t 0 = 0) (hth : t (1 / 2) = 1 / 2) (ht1 :
    t 1 = 1) (hr1 : ∀ y ∈ Icc (ℓ₁ (1 / 2)) (ℓ₁ 0), i₁ y ∈ Icc 0 1 ∧ ℓ₁ (i₁ y) = y) (hr2 : ∀ y ∈
    Icc (ℓ₂ (1 / 2)) (ℓ₂ 1), i₂ y ∈ Icc 0 1 ∧ ℓ₂ (i₂ y) = y) (hrt : ∀ w ∈ Icc 0 1, j w ∈ Icc 0 1
    ∧ t (j w) = w) : let g := clippedInvLink ℓ₁ ℓ₂ i₁ i₂ j; (∀ z ∈ Ioo (-ℓ₁ 0) 0, g z ∈ Ioo 0 (1 /
    2) ∧ t (g z) ∈ Ioo 0 (1 / 2) ∧ ℓ₁ (t (g z)) = ((ℓ₁ (1 / 2) - ℓ₁ 0) / ℓ₁ 0) * z + ℓ₁ (1 / 2)) ∧
    (∀ z ∈ Ioo 0 (ℓ₂ 1), g z ∈ Ioo (1 / 2) 1 ∧ t (g z) ∈ Ioo (1 / 2) 1 ∧ ℓ₂ (t (g z)) = ((ℓ₂ 1 -
    ℓ₂ (1 / 2)) / ℓ₂ 1) * z + ℓ₂ (1 / 2)) :=
  ⟨fun _ hz ↦ let hy := (affN h0p hh0).1 hz; let ⟨hw, hℓ⟩ := hr1 _ (Ioo_subset_Icc_self hy)
    let ho : i₁ _ ∈ Ioo 0 (1 / 2) := ⟨(ha.lt_iff_gt hw (by norm_num)).mp (hℓ.symm ▸ hy.2),
      (ha.lt_iff_gt (by norm_num) hw).mp (hℓ.symm ▸ hy.1)⟩
    let ⟨hu, ht⟩ := hrt _ ⟨ho.1.le, ho.2.le.trans (by norm_num)⟩; cN hz.1.le hz.2 ▸ ⟨mIoo htm
      (by norm_num) (by norm_num) ⟨hu, ht⟩ (by rwa [ht0, hth]), ht.symm ▸ ho, ht.symm ▸ hℓ⟩,
  fun _ hz ↦ let hy := (affM h1p hh1).1 hz; let ⟨hw, hℓ⟩ := hr2 _ (Ioo_subset_Icc_self hy)
    let ho := mIoo hm (by norm_num) (by norm_num) ⟨hw, hℓ⟩ hy
    let ⟨hu, ht⟩ := hrt _ ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans ho.1.le, ho.2.le⟩; cP h0p
      hz.1.le hz.2 ▸ ⟨mIoo htm (by norm_num) (by norm_num) ⟨hu, ht⟩ (by rwa [hth, ht1]),
      ht.symm ▸ ho, ht.symm ▸ hℓ⟩⟩
/-- Right inversion on `[-ℓ₁ 0, ℓ₂ 1]`: `clippedLink` inverts `clippedInvLink`. -/
theorem clippedLink_leftInverse_clippedInvLink {ℓ₁ ℓ₂ ℓ₁Inv ℓ₂Inv t tInv : ℝ → ℝ}
    (hℓ₁_1 : ℓ₁ 1 = 0) (hℓ₂_0 : ℓ₂ 0 = 0) (hℓ₁_anti : StrictAntiOn ℓ₁ (Icc 0 1)) (hℓ₂_mono :
    StrictMonoOn ℓ₂ (Icc 0 1)) (ht_mono : StrictMonoOn t (Icc 0 1)) (ht0 : t 0 = 0) (ht_half : t
    (1 / 2) = 1 / 2) (ht1 : t 1 = 1) (hℓ₁_right : ∀ y ∈ Icc (ℓ₁ (1 / 2)) (ℓ₁ 0), ℓ₁Inv y ∈ Icc 0 1
    ∧ ℓ₁ (ℓ₁Inv y) = y) (hℓ₂_right : ∀ y ∈ Icc (ℓ₂ (1 / 2)) (ℓ₂ 1), ℓ₂Inv y ∈ Icc 0 1 ∧ ℓ₂
    (ℓ₂Inv y) = y) (ht_right : ∀ w ∈ Icc (0 : ℝ) 1, tInv w ∈ Icc 0 1 ∧ t (tInv w) = w) : ∀ z ∈ Icc
    (-ℓ₁ 0) (ℓ₂ 1), clippedLink ℓ₁ ℓ₂ t (clippedInvLink ℓ₁ ℓ₂ ℓ₁Inv ℓ₂Inv tInv z) = z := by
  obtain ⟨⟨hh0, h0p⟩, ⟨hh1, h1p⟩⟩ := cbnd hℓ₁_1 hℓ₂_0 hℓ₁_anti hℓ₂_mono; obtain ⟨hbl, hbr⟩ := cbra
    hh0 h0p hh1 h1p hℓ₁_anti hℓ₂_mono ht_mono ht0 ht_half ht1 hℓ₁_right hℓ₂_right ht_right
  intro z hz; rcases hz.1.eq_or_lt with rfl | hz1
  · have h1 := hℓ₁_right (ℓ₁ 0) ⟨hh0.le, le_rfl⟩; have h2 := ht_right 0 (by norm_num)
    rw [cN le_rfl (neg_neg_of_pos h0p), (affA h0p.ne').1, hℓ₁_anti.injOn h1.1 (by norm_num) h1.2,
      ht_mono.injOn h2.1 (by norm_num) (h2.2.trans ht0.symm), clL (by norm_num), ht0,
      clippedScalePos_def]; field_simp [hh0.ne]; ring
  rcases lt_trichotomy z 0 with hzn | rfl | hzp
  · obtain ⟨huo, _, hℓ⟩ := hbl z ⟨hz1, hzn⟩; rw [clL huo.2.le, hℓ, clippedScalePos_def]
    field_simp [h0p.ne', hh0.ne]; ring
  · have h2 := hℓ₂_right (ℓ₂ (1 / 2)) ⟨le_rfl, hh1.le⟩; have h3 := ht_right (1 / 2) (by norm_num)
    rw [cP h0p le_rfl h1p, mul_zero, zero_add, hℓ₂_mono.injOn h2.1 (by norm_num) h2.2,
      ht_mono.injOn h3.1 (by norm_num) (h3.2.trans ht_half.symm), clL le_rfl, ht_half, sub_self,
      mul_zero]
  · rcases hz.2.eq_or_lt with rfl | hz2
    · rw [cG h0p h1p.le le_rfl, clR (by norm_num), clippedScaleNeg_def, ht1]; field_simp [hh1.ne']
    · obtain ⟨huo, _, hℓ⟩ := hbr z ⟨hzp, hz2⟩
      rw [clR huo.1, hℓ, clippedScaleNeg_def]; field_simp [h1p.ne', hh1.ne']; ring
private lemma cri {ℓ₁ ℓ₂ i₁ i₂ t j : ℝ → ℝ} (hc₁ : ContinuousOn ℓ₁ (Icc 0 1)) (hc₂ :
    ContinuousOn ℓ₂ (Icc 0 1)) (hct : ContinuousOn t (Icc 0 1)) (ht0 : t 0 = 0) (ht1 : t 1 = 1)
    (hi₁ : ∀ x ∈ Icc 0 1, i₁ (ℓ₁ x) = x) (hi₂ : ∀ x ∈ Icc 0 1, i₂ (ℓ₂ x) = x) (hit : ∀ u ∈ Icc 0
    1, j (t u) = u) : ((∀ y ∈ Icc (ℓ₁ (1 / 2)) (ℓ₁ 0), i₁ y ∈ Icc 0 1 ∧ ℓ₁ (i₁ y) = y) ∧
    ContinuousOn i₁ (Icc (ℓ₁ (1 / 2)) (ℓ₁ 0))) ∧ ((∀ y ∈ Icc (ℓ₂ (1 / 2)) (ℓ₂ 1), i₂ y ∈ Icc 0 1
    ∧ ℓ₂ (i₂ y) = y) ∧ ContinuousOn i₂ (Icc (ℓ₂ (1 / 2)) (ℓ₂ 1))) ∧ ((∀ w ∈ Icc 0 1, j w ∈ Icc 0
    1 ∧ t (j w) = w) ∧ ContinuousOn j (Icc 0 1)) :=
  let s₁ := Icc_subset_Icc_right (by norm_num : (1 / 2 : ℝ) ≤ 1)
  let s₂ := Icc_subset_Icc_left (by norm_num : (0 : ℝ) ≤ 1 / 2)
  ⟨rInv hc₁ hi₁ ((intermediate_value_Icc' (by norm_num) (hc₁.mono s₁)).trans (image_mono s₁)),
    rInv hc₂ hi₂ ((intermediate_value_Icc (by norm_num) (hc₂.mono s₂)).trans (image_mono s₂)),
    by simpa [ht0, ht1] using rInv hct hit (intermediate_value_Icc zero_le_one hct)⟩
/-- Continuity of `clippedInvLink` on `ℝ` (`main.tex:1702`, Lemma `lemINVERTLP`). -/
theorem continuous_clippedInvLink {ℓ₁ ℓ₂ ℓ₁Inv ℓ₂Inv t tInv : ℝ → ℝ} (hℓ₁_1 : ℓ₁ 1 = 0)
    (hℓ₂_0 : ℓ₂ 0 = 0) (hℓ₁_cont : ContinuousOn ℓ₁ (Icc 0 1)) (hℓ₂_cont : ContinuousOn ℓ₂ (Icc 0
    1)) (ht_cont : ContinuousOn t (Icc 0 1)) (hℓ₁_anti : StrictAntiOn ℓ₁ (Icc 0 1)) (hℓ₂_mono :
    StrictMonoOn ℓ₂ (Icc 0 1)) (ht0 : t 0 = 0) (ht1 : t 1 = 1) (hℓ₁Inv : ∀ x ∈ Icc (0 : ℝ) 1,
    ℓ₁Inv (ℓ₁ x) = x) (hℓ₂Inv : ∀ x ∈ Icc (0 : ℝ) 1, ℓ₂Inv (ℓ₂ x) = x) (htInv : ∀ u ∈ Icc (0 : ℝ)
    1, tInv (t u) = u) : Continuous (clippedInvLink ℓ₁ ℓ₂ ℓ₁Inv ℓ₂Inv tInv) :=
  let ⟨⟨hh0, h0p⟩, ⟨hh1, h1p⟩⟩ := cbnd hℓ₁_1 hℓ₂_0 hℓ₁_anti hℓ₂_mono
  let ⟨hi₁, hi₂, hit⟩ := cri hℓ₁_cont hℓ₂_cont ht_cont ht0 ht1 hℓ₁Inv hℓ₂Inv htInv
  cont4 (neg_lt_zero.mpr h0p).le h1p.le (continuousOn_const.congr fun z hz ↦ hz.eq_or_lt.elim
    (fun h ↦ by rw [h, cN le_rfl (neg_neg_of_pos h0p), (affA h0p.ne').1, hℓ₁Inv 0 (by norm_num),
      invAt ht0 (htInv 0 (by norm_num))]) cLt) ((hit.2.comp (hi₁.2.comp (by fun_prop) fun _ hz ↦
    (affN h0p hh0).2 hz) fun _ hz ↦ (hi₁.1 _ ((affN h0p hh0).2 hz)).1).congr fun _ hz ↦
    hz.2.eq_or_lt.elim (fun h ↦ by dsimp; rw [h, cP h0p le_rfl h1p, mul_zero, zero_add, mul_zero,
      zero_add, hℓ₁Inv _ (by norm_num), hℓ₂Inv _ (by norm_num)]) (cN hz.1)) ((hit.2.comp (hi₂.2.comp
    (by fun_prop) fun _ hz ↦ (affM h1p hh1).2 hz) fun _ hz ↦ (hi₂.1 _ ((affM h1p hh1).2 hz)).1
    ).congr fun _ hz ↦ hz.2.eq_or_lt.elim (fun h ↦ by dsimp; rw [h, cG h0p h1p.le le_rfl,
      (affA h1p.ne').2, hℓ₂Inv 1 (by norm_num), invAt ht1 (htInv 1 (by norm_num))]) (cP h0p hz.1))
    (continuousOn_const.congr fun _ ↦ cG h0p h1p.le)
private lemma dwC {f : ℝ → ℝ} {s sp} {z c} (hs : s ∈ 𝓝 z) (hf : ∀ w ∈ s, f w = c) :
    DifferentiableWithinAt ℝ f sp z :=
  ((differentiableAt_const c).congr_of_eventuallyEq (.mono hs hf)).differentiableWithinAt
private lemma doHD {f : ℝ → ℝ} {x} (hd : DifferentiableOn ℝ f (Ioo 0 1)) (hx : x ∈ Ioo 0 1) :
    HasDerivAt f (deriv f x) x := (hd x hx |>.differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt
private lemma dwB {f t g : ℝ → ℝ} {a b p q z k c : ℝ} {sp} (hz : z ∈ Ioo a b) (hp : 0 ≤ p)
    (hq : q ≤ 1) (hgc : ContinuousAt g z) (hf : DifferentiableOn ℝ f (Ioo 0 1)) (ht :
    DifferentiableOn ℝ t (Ioo 0 1)) (hk : k ≠ 0) (hd1 : ∀ x ∈ Ioo 0 1, deriv f x ≠ 0) (hd2 : ∀ u
    ∈ Ioo p q, deriv t u ≠ 0) (hb : ∀ y ∈ Ioo a b, g y ∈ Ioo p q ∧ t (g y) ∈ Ioo p q ∧ f (t (g
    y)) = k * y + c) : DifferentiableWithinAt ℝ g sp z :=
  let ⟨hu, hm, _⟩ := hb z hz; let s := Ioo_subset_Ioo hp hq
  ((((doHD hf (s hm)).comp _ (doHD ht (s hu))).sub_const c |>.const_mul k⁻¹).of_local_left_inverse
    hgc (mul_ne_zero (inv_ne_zero hk) (mul_ne_zero (hd1 _ (s hm)) (hd2 _ hu))) (Eventually.mono
    (Ioo_mem_nhds hz.1 hz.2) fun y hy ↦ (by
      dsimp; rw [(hb y hy).2.2, add_sub_cancel_right, inv_mul_cancel_left₀ hk]))
    ).differentiableAt.differentiableWithinAt
/-- Under **(D)** with non-vanishing derivatives on `(0, 1) \ {1 / 2}`, `clippedInvLink` is
differentiable on `({-ℓ₁ 0, 0, ℓ₂ 1} : Set ℝ)ᶜ` (`main.tex:1702`, Lemma `lemINVERTLP`). -/
theorem differentiableOn_clippedInvLink_compl_three {ℓ₁ ℓ₂ ℓ₁Inv ℓ₂Inv t tInv : ℝ → ℝ}
    (hℓ₁_1 : ℓ₁ 1 = 0) (hℓ₂_0 : ℓ₂ 0 = 0) (hℓ₁_cont : ContinuousOn ℓ₁ (Icc 0 1)) (hℓ₂_cont :
    ContinuousOn ℓ₂ (Icc 0 1)) (ht_cont : ContinuousOn t (Icc 0 1)) (hℓ₁_anti : StrictAntiOn ℓ₁
    (Icc 0 1)) (hℓ₂_mono : StrictMonoOn ℓ₂ (Icc 0 1)) (ht_mono : StrictMonoOn t (Icc 0 1))
    (ht0 : t 0 = 0) (ht_half : t (1 / 2) = 1 / 2) (ht1 : t 1 = 1) (hℓ₁_diff : DifferentiableOn ℝ
    ℓ₁ (Ioo 0 1)) (hℓ₂_diff : DifferentiableOn ℝ ℓ₂ (Ioo 0 1)) (ht_diff : DifferentiableOn ℝ t
    (Ioo 0 1)) (hℓ₁_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, deriv ℓ₁ u ≠ 0) (hℓ₂_deriv : ∀ u ∈ Ioo (0 : ℝ)
    1, deriv ℓ₂ u ≠ 0) (ht_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, u ≠ 1 / 2 → deriv t u ≠ 0) (hℓ₁Inv : ∀ x
    ∈ Icc (0 : ℝ) 1, ℓ₁Inv (ℓ₁ x) = x) (hℓ₂Inv : ∀ x ∈ Icc (0 : ℝ) 1, ℓ₂Inv (ℓ₂ x) = x) (htInv :
    ∀ u ∈ Icc (0 : ℝ) 1, tInv (t u) = u) : DifferentiableOn ℝ (clippedInvLink ℓ₁ ℓ₂ ℓ₁Inv ℓ₂Inv
    tInv) ({-ℓ₁ 0, 0, ℓ₂ 1} : Set ℝ)ᶜ := by
  obtain ⟨⟨hh0, h0p⟩, ⟨hh1, h1p⟩⟩ := cbnd hℓ₁_1 hℓ₂_0 hℓ₁_anti hℓ₂_mono
  have c := cri hℓ₁_cont hℓ₂_cont ht_cont ht0 ht1 hℓ₁Inv hℓ₂Inv htInv
  obtain ⟨hbl, hbr⟩ := cbra hh0 h0p hh1 h1p hℓ₁_anti hℓ₂_mono ht_mono ht0 ht_half ht1 c.1.1
    c.2.1.1 c.2.2.1; have hc : Continuous (clippedInvLink ℓ₁ ℓ₂ ℓ₁Inv ℓ₂Inv tInv) := by
    apply continuous_clippedInvLink <;> assumption
  intro z hz; simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
  exact (lt_or_gt_of_ne hz.1).elim (fun hz1 ↦ dwC (Iio_mem_nhds hz1) fun _ ↦ cLt) fun hz1 ↦
    (lt_or_gt_of_ne hz.2.1).elim (fun hz2 ↦ dwB ⟨hz1, hz2⟩ le_rfl (by norm_num) hc.continuousAt
      hℓ₁_diff ht_diff (div_ne_zero (sub_ne_zero.2 hh0.ne) h0p.ne') hℓ₁_deriv (fun u hu ↦
      ht_deriv u (Ioo_subset_Ioo_right (by norm_num) hu) hu.2.ne) hbl) fun hz2 ↦
    (lt_or_gt_of_ne hz.2.2).elim (fun hz3 ↦ dwB ⟨hz2, hz3⟩ (by norm_num) le_rfl hc.continuousAt
      hℓ₂_diff ht_diff (div_ne_zero (sub_ne_zero.2 hh1.ne') h1p.ne') hℓ₂_deriv (fun u hu ↦
      ht_deriv u (Ioo_subset_Ioo_left (by norm_num) hu) hu.1.ne') hbr) fun hz3 ↦
    dwC (Ioi_mem_nhds hz3) fun _ h ↦ cG h0p h1p.le h.le
private lemma hd_if {g₁ g₂ : ℝ → ℝ} {x₀ d} (hg : g₁ x₀ = g₂ x₀) (hd₁ : HasDerivAt g₁ d x₀)
    (hd₂ : HasDerivAt g₂ d x₀) : HasDerivAt (fun x ↦ if x ≤ x₀ then g₁ x else g₂ x) d x₀ :=
  hasDerivAt_iff_tendsto_slope_left_right.mpr ⟨(hasDerivAt_iff_tendsto_slope_left_right.mp
    hd₁).1.congr' (Eventually.mono self_mem_nhdsWithin fun _ h ↦ by simp [slope_def_field, h.le]),
    (hasDerivAt_iff_tendsto_slope_left_right.mp hd₂).2.congr' (Eventually.mono self_mem_nhdsWithin
      fun _ h ↦ by simp [slope_def_field, not_le.mpr h, hg])⟩
/-- Under **(S)** and **(D)**, `clippedLink ℓ₁ ℓ₂ t` has matching branch derivatives at
`1 / 2`. -/
theorem hasDerivAt_clippedLink_half_of_symmetric {ℓ₁ ℓ₂ t : ℝ → ℝ} (hS : (CPELoss.ofReal ℓ₁
    ℓ₂).IsSymmetric) (ht_half : t (1 / 2) = 1 / 2) (hℓ₁_diff : DifferentiableOn ℝ ℓ₁ (Ioo 0 1))
    (hℓ₂_diff : DifferentiableOn ℝ ℓ₂ (Ioo 0 1)) (ht_diff : DifferentiableAt ℝ t (1 / 2)) :
    deriv (clippedLinkNeg ℓ₁ t) (1 / 2) = deriv (clippedLinkPos ℓ₂ t) (1 / 2) ∧ HasDerivAt
    (clippedLink ℓ₁ ℓ₂ t) (-clippedScalePos ℓ₁ * deriv ℓ₁ (1 / 2) * deriv t (1 / 2)) (1 / 2) := by
  simp only [CPELoss.isSymmetric_iff, CPELoss.ofReal_lossPos, CPELoss.ofReal_lossNeg,
    EReal.coe_eq_coe_iff] at hS; have hh : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hsc : clippedScalePos ℓ₁ = clippedScaleNeg ℓ₂ := by
    rw [clippedScalePos_def, clippedScaleNeg_def, hS 0 (by norm_num), hS (1 / 2) (by norm_num)]
    norm_num
  have hd₁ := doHD hℓ₁_diff hh; have hd₂ := doHD hℓ₂_diff hh
  have hds : deriv ℓ₁ (1 / 2) = -deriv ℓ₂ (1 / 2) := by
    linarith [hd₁.unique ((hd₂.comp_of_eq (1 / 2) ((hasDerivAt_id (1 / 2)).const_sub 1) (by
      norm_num)).congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds hh.1 hh.2) fun u hu ↦ hS u
      (Ioo_subset_Icc_self hu)))]
  set d := -clippedScalePos ℓ₁ * deriv ℓ₁ (1 / 2) * deriv t (1 / 2)
  have hdn := (((hd₁.comp_of_eq (1 / 2) ht_diff.hasDerivAt ht_half.symm).const_sub
    (ℓ₁ (1 / 2))).const_mul (clippedScalePos ℓ₁)).congr_deriv (show _ = d by dsimp [d]; ring)
  have hdp := (((hd₂.comp_of_eq (1 / 2) ht_diff.hasDerivAt ht_half.symm).sub_const
    (ℓ₂ (1 / 2))).const_mul (clippedScaleNeg ℓ₂)).congr_deriv (show _ = d by
      dsimp [d]; rw [← hsc, hds]; ring)
  exact ⟨hdn.deriv.trans hdp.deriv.symm, hd_if (by
    rw [clippedLinkNeg_def, clippedLinkPos_def, ht_half]; simp) hdn hdp⟩
/-- Under **(S)**, **(D)**, and `deriv ℓ₁ (1 / 2) ≠ 0 ∧ deriv t (1 / 2) ≠ 0`, `clippedInvLink` is
differentiable at `z = 0` (`main.tex:1702`, Lemma `lemINVERTLP` repaired). -/
theorem differentiableAt_clippedInvLink_zero {ℓ₁ ℓ₂ ℓ₁Inv ℓ₂Inv t tInv : ℝ → ℝ} (hS :
    (CPELoss.ofReal ℓ₁ ℓ₂).IsSymmetric) (hℓ₁_1 : ℓ₁ 1 = 0) (hℓ₂_0 : ℓ₂ 0 = 0) (hℓ₁_cont :
    ContinuousOn ℓ₁ (Icc 0 1)) (hℓ₂_cont : ContinuousOn ℓ₂ (Icc 0 1)) (ht_cont : ContinuousOn t
    (Icc 0 1)) (hℓ₁_anti : StrictAntiOn ℓ₁ (Icc 0 1)) (hℓ₂_mono : StrictMonoOn ℓ₂ (Icc 0 1))
    (ht_mono : StrictMonoOn t (Icc 0 1)) (ht0 : t 0 = 0) (ht_half : t (1 / 2) = 1 / 2) (ht1 :
    t 1 = 1) (hℓ₁_diff : DifferentiableOn ℝ ℓ₁ (Ioo 0 1)) (hℓ₂_diff : DifferentiableOn ℝ ℓ₂ (Ioo
    0 1)) (ht_diff : DifferentiableAt ℝ t (1 / 2)) (hℓ₁_nz : deriv ℓ₁ (1 / 2) ≠ 0) (ht_nz : deriv
    t (1 / 2) ≠ 0) (hℓ₁Inv : ∀ x ∈ Icc (0 : ℝ) 1, ℓ₁Inv (ℓ₁ x) = x) (hℓ₂Inv : ∀ x ∈ Icc (0 : ℝ)
    1, ℓ₂Inv (ℓ₂ x) = x) (htInv : ∀ u ∈ Icc (0 : ℝ) 1, tInv (t u) = u) : DifferentiableAt ℝ
    (clippedInvLink ℓ₁ ℓ₂ ℓ₁Inv ℓ₂Inv tInv) 0 := by
  obtain ⟨⟨hh0, h0p⟩, ⟨_, h1p⟩⟩ := cbnd hℓ₁_1 hℓ₂_0 hℓ₁_anti hℓ₂_mono
  have c := cri hℓ₁_cont hℓ₂_cont ht_cont ht0 ht1 hℓ₁Inv hℓ₂Inv htInv
  exact (show HasDerivAt _ _ (clippedInvLink ℓ₁ ℓ₂ ℓ₁Inv ℓ₂Inv tInv 0) by
    rw [cP h0p le_rfl h1p, mul_zero, zero_add, hℓ₂Inv _ (by norm_num),
      invAt ht_half (htInv _ (by norm_num))]
    exact (hasDerivAt_clippedLink_half_of_symmetric hS ht_half hℓ₁_diff hℓ₂_diff ht_diff).2
  ).of_local_left_inverse (show Continuous (clippedInvLink ℓ₁ ℓ₂ ℓ₁Inv ℓ₂Inv tInv) by
    apply continuous_clippedInvLink <;> assumption).continuousAt (mul_ne_zero (mul_ne_zero
    (neg_ne_zero.mpr (clippedScalePos_def ℓ₁ ▸ div_ne_zero h0p.ne' (sub_ne_zero.2 hh0.ne')))
    hℓ₁_nz) ht_nz) (Eventually.mono (Ioo_mem_nhds (neg_neg_of_pos h0p) h1p) fun _ hy ↦
    clippedLink_leftInverse_clippedInvLink hℓ₁_1 hℓ₂_0 hℓ₁_anti hℓ₂_mono ht_mono ht0 ht_half ht1
    c.1.1 c.2.1.1 c.2.2.1 _ (Ioo_subset_Icc_self hy)) |>.differentiableAt
/-- Under **(S)**, **(D)**, and non-vanishing derivatives throughout `(0, 1)`, `clippedInvLink`
is differentiable on `({-ℓ₁ 0, ℓ₂ 1} : Set ℝ)ᶜ`. -/
theorem differentiableOn_clippedInvLink_compl_two {ℓ₁ ℓ₂ ℓ₁Inv ℓ₂Inv t tInv : ℝ → ℝ} (hS :
    (CPELoss.ofReal ℓ₁ ℓ₂).IsSymmetric) (hℓ₁_1 : ℓ₁ 1 = 0) (hℓ₂_0 : ℓ₂ 0 = 0) (hℓ₁_cont :
    ContinuousOn ℓ₁ (Icc 0 1)) (hℓ₂_cont : ContinuousOn ℓ₂ (Icc 0 1)) (ht_cont : ContinuousOn t
    (Icc 0 1)) (hℓ₁_anti : StrictAntiOn ℓ₁ (Icc 0 1)) (hℓ₂_mono : StrictMonoOn ℓ₂ (Icc 0 1))
    (ht_mono : StrictMonoOn t (Icc 0 1)) (ht0 : t 0 = 0) (ht_half : t (1 / 2) = 1 / 2) (ht1 :
    t 1 = 1) (hℓ₁_diff : DifferentiableOn ℝ ℓ₁ (Ioo 0 1)) (hℓ₂_diff : DifferentiableOn ℝ ℓ₂ (Ioo
    0 1)) (ht_diff : DifferentiableOn ℝ t (Ioo 0 1)) (hℓ₁_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, deriv ℓ₁ u
    ≠ 0) (hℓ₂_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, deriv ℓ₂ u ≠ 0) (ht_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, deriv
    t u ≠ 0) (hℓ₁Inv : ∀ x ∈ Icc (0 : ℝ) 1, ℓ₁Inv (ℓ₁ x) = x) (hℓ₂Inv : ∀ x ∈ Icc (0 : ℝ) 1,
    ℓ₂Inv (ℓ₂ x) = x) (htInv : ∀ u ∈ Icc (0 : ℝ) 1, tInv (t u) = u) : DifferentiableOn ℝ
    (clippedInvLink ℓ₁ ℓ₂ ℓ₁Inv ℓ₂Inv tInv) ({-ℓ₁ 0, ℓ₂ 1} : Set ℝ)ᶜ := fun z hz ↦ by
  rcases eq_or_ne z 0 with rfl | hz0
  · refine DifferentiableAt.differentiableWithinAt (by
      apply differentiableAt_clippedInvLink_zero <;> try assumption
      exacts [(doHD ht_diff (by norm_num)).differentiableAt, hℓ₁_deriv _ (by norm_num),
        ht_deriv _ (by norm_num)])
  have hz3 : z ∈ ({-ℓ₁ 0, 0, ℓ₂ 1} : Set ℝ)ᶜ := by
    simp_all only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or, not_false_eq_true,
      and_self]
  exact ((differentiableOn_clippedInvLink_compl_three hℓ₁_1 hℓ₂_0 hℓ₁_cont hℓ₂_cont ht_cont
    hℓ₁_anti hℓ₂_mono ht_mono ht0 ht_half ht1 hℓ₁_diff hℓ₂_diff ht_diff hℓ₁_deriv hℓ₂_deriv
    (fun u hu _ ↦ ht_deriv u hu) hℓ₁Inv hℓ₂Inv htInv z hz3).differentiableAt
    (({-ℓ₁ 0, 0, ℓ₂ 1} : Set ℝ).toFinite.isClosed.isOpen_compl.mem_nhds
      hz3)).differentiableWithinAt

/-! ### Section 2: Source-note counterexamples for Lemma `lemINVERTLP` -/

private lemma cpeBte {ℓ₁ ℓ₂ t : ℝ → ℝ} (hd₁ : Differentiable ℝ ℓ₁) (hd₂ : Differentiable ℝ ℓ₂)
    (ha₁ : StrictAntiOn ℓ₁ (Icc 0 1)) (hm₂ : StrictMonoOn ℓ₂ (Icc 0 1)) (h1 : ℓ₁ 1 = 0)
    (h2 : ℓ₂ 0 = 0) (hc₁ : StrictConvexOn ℝ (Icc 0 1) ℓ₁) (hc₂ : StrictConvexOn ℝ (Icc 0 1) ℓ₂)
    (ht : ∀ u ∈ Icc 0 1, t u ∈ Icc 0 1) (hmin : ∀ u ∈ Icc 0 1, ∀ v, u * ℓ₁ (t u) + (1 - u) *
    ℓ₂ (t u) ≤ u * ℓ₁ v + (1 - u) * ℓ₂ v) : let L := CPELoss.ofReal ℓ₁ ℓ₂; L.IsWellBehaved ∧
    L.IsStandardMonotone ∧ L.IsDifferentiableOnOpen ∧ L.HasExtremeZeroes ∧ ∀ u ∈ Icc 0 1,
    L.bayesTiltedEstimate u = {t u} :=
  have c₁ := hd₁.continuous.continuousOn; have c₂ := hd₂.continuous.continuousOn
  ⟨CPELoss.isWellBehaved_ofReal c₁ c₂, (CPELoss.isStandardMonotone_iff _).mpr ⟨fun _ a _ b h ↦ by
    simpa using ha₁.antitoneOn a b h, fun _ a _ b h ↦ by simpa using hm₂.monotoneOn a b h⟩,
    (CPELoss.isDifferentiableOnOpen_iff _).mpr ⟨fun _ _ ↦ by simp, by
      simpa using hd₁.differentiableOn, by simpa using hd₂.differentiableOn⟩,
    (CPELoss.hasExtremeZeroes_iff _).mpr ⟨by simp [h1], by simp [h2], fun _ hu ↦ by
      simpa [h1] using ha₁.antitoneOn hu (by norm_num) hu.2, fun _ hu ↦ by
      simpa [h2] using hm₂.monotoneOn (by norm_num) hu hu.1⟩, fun u hu ↦
    let ⟨_, _, hq⟩ := CPELoss.existsUnique_mem_bayesTiltedEstimate_ofReal c₁ c₂ hc₁ hc₂ hu
    have hm := (CPELoss.mem_bayesTiltedEstimate_iff _ u (t u)).mpr ⟨ht u hu,
      (CPELoss.bayesRiskEReal_def _ u).symm ▸ le_antisymm (le_iInf₂ fun v _ ↦ by
        simpa only [CPELoss.pointwiseRisk_ofReal, EReal.coe_le_coe_iff] using hmin u hu v)
      (iInf₂_le _ (ht u hu))⟩
    eq_singleton_iff_unique_mem.mpr ⟨hm, fun _ hv ↦ (hq _ hv).trans (hq _ hm).symm⟩⟩
/-- Counterexample showing Lemma `lemINVERTLP` fails without symmetry **(S)**: for
`ℓ₁(u) = (1 - u)²`, `ℓ₂(u) = 2 u²`, and `t(u) = u / (2 - u)`, `(M), (D), (E)` and strict
convexity hold, yet `t(1 / 2) = 1 / 3 ≠ 1 / 2` and `clippedLink` jumps at `1 / 2`. -/
theorem counterexample_lemINVERTLP_asymmetric : ∃ (ℓ₁ ℓ₂ t : ℝ → ℝ),
    (CPELoss.ofReal ℓ₁ ℓ₂).IsWellBehaved ∧ (CPELoss.ofReal ℓ₁ ℓ₂).IsStandardMonotone ∧
      (CPELoss.ofReal ℓ₁ ℓ₂).IsDifferentiableOnOpen ∧ (CPELoss.ofReal ℓ₁ ℓ₂).HasExtremeZeroes ∧
      StrictAntiOn ℓ₁ (Icc 0 1) ∧ StrictMonoOn ℓ₂ (Icc 0 1) ∧ StrictConvexOn ℝ (Icc 0 1) ℓ₁ ∧
      StrictConvexOn ℝ (Icc 0 1) ℓ₂ ∧ ¬ (CPELoss.ofReal ℓ₁ ℓ₂).IsSymmetric ∧ (∀ u ∈ Icc (0 : ℝ)
      1, (CPELoss.ofReal ℓ₁ ℓ₂).bayesTiltedEstimate u = {t u}) ∧ t 0 = 0 ∧ t 1 = 1 ∧ t (1 / 2) =
      1 / 3 ∧ clippedLink ℓ₁ ℓ₂ t (1 / 2) = -7 / 27 ∧ -(ℓ₁ (t (1 / 2)) - ℓ₂ (t (1 / 2))) = -2 / 9
      ∧ clippedLink ℓ₁ ℓ₂ t (1 / 2) ≠ -(ℓ₁ (t (1 / 2)) - ℓ₂ (t (1 / 2))) ∧ clippedLinkNeg ℓ₁ t
      (1 / 2) = -7 / 27 ∧ clippedLinkPos ℓ₂ t (1 / 2) = -10 / 27 ∧ ¬ ContinuousAt (clippedLink ℓ₁
      ℓ₂ t) (1 / 2) := by
  let ℓ₁ u : ℝ := (1 - u) ^ 2; let ℓ₂ u : ℝ := 2 * u ^ 2; let t u : ℝ := u / (2 - u)
  have ha₁ : StrictAntiOn ℓ₁ (Icc 0 1) := fun _ a _ b _ ↦ by dsimp [ℓ₁]; nlinarith [a.2, b.2]
  have hm₂ : StrictMonoOn ℓ₂ (Icc 0 1) := fun _ a _ b _ ↦ by dsimp [ℓ₂]; nlinarith [a.1, b.1]
  have hsq (f : ℝ → ℝ) k (hk : 0 < k) (h : ∀ x y a, a * f x + (1 - a) * f y - f (a * x + (1 - a)
      * y) = k * a * (1 - a) * (x - y) ^ 2) : StrictConvexOn ℝ (Icc 0 1) f := ⟨convex_Icc 0 1,
    fun x _ y _ hxy a b ha _ hab ↦ by
      rw [show b = 1 - a by linarith]
      simpa [smul_eq_mul] using sub_pos.mp ((h x y a).symm ▸ mul_pos (mul_pos (mul_pos hk ha)
        (by linarith)) (sq_pos_of_ne_zero (sub_ne_zero.2 hxy)))⟩
  have hsc₁ := hsq ℓ₁ 1 one_pos fun _ _ _ ↦ by dsimp [ℓ₁]; ring
  have hsc₂ := hsq ℓ₂ 2 two_pos fun _ _ _ ↦ by dsimp [ℓ₂]; ring
  obtain ⟨hwb, hstd, hD, hE, hBTE⟩ := cpeBte (t := t) (by fun_prop) (by fun_prop) ha₁ hm₂
    (by norm_num [ℓ₁]) (by norm_num [ℓ₂]) hsc₁ hsc₂ (fun u ⟨h0, h1⟩ ↦ ⟨div_nonneg h0
    (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩) fun u ⟨_, h1⟩ v ↦ by
      nlinarith [sq_nonneg (v - t u), show u * ℓ₁ v + (1 - u) * ℓ₂ v - (u * ℓ₁ (t u) + (1 - u) *
        ℓ₂ (t u)) = (2 - u) * (v - t u) ^ 2 by
          dsimp [ℓ₁, ℓ₂, t]; field_simp [show 2 - u ≠ 0 by linarith]; ring]
  have hnv : clippedLinkNeg ℓ₁ t (1 / 2) = -7 / 27 := by
    rw [clippedLinkNeg_def, clippedScalePos_def]; norm_num [ℓ₁, t]
  have hpv : clippedLinkPos ℓ₂ t (1 / 2) = -10 / 27 := by
    rw [clippedLinkPos_def, clippedScaleNeg_def]; norm_num [ℓ₂, t]
  have hcl := (clippedLink_of_le ℓ₁ ℓ₂ t le_rfl).trans hnv
  exact ⟨ℓ₁, ℓ₂, t, hwb, hstd, hD, hE, ha₁, hm₂, hsc₁, hsc₂, fun hS ↦ by
    have h := (CPELoss.isSymmetric_iff _).mp hS 0 (by norm_num)
    simp only [CPELoss.ofReal_lossPos, CPELoss.ofReal_lossNeg, EReal.coe_eq_coe_iff] at h
    norm_num [ℓ₁, ℓ₂] at h, hBTE, by norm_num [t], by norm_num [t], by norm_num [t], hcl,
    by norm_num [ℓ₁, ℓ₂, t], by rw [hcl]; norm_num [ℓ₁, ℓ₂, t], hnv, hpv, fun hc ↦ absurd
    (tendsto_nhds_unique ((hpv ▸ (by
      change ContinuousAt (fun x ↦ clippedScaleNeg ℓ₂ * (ℓ₂ (t x) - ℓ₂ (1 / 2))) _
      fun_prop (disch := norm_num) : ContinuousAt (clippedLinkPos ℓ₂ t) (1 / 2)
      ).continuousWithinAt.tendsto).congr' (Eventually.mono (self_mem_nhdsWithin (s := Ioi
        (1 / 2))) fun _ hx ↦ (clR hx).symm)) (hcl ▸ hc.continuousWithinAt.tendsto)) (by norm_num)⟩
private noncomputable def sc (x : ℝ) := if 0 ≤ x then x ^ (1 / 3 : ℝ) else -((-x) ^ (1 / 3 : ℝ))
private lemma odd3 : Odd 3 := by decide
private lemma scP {x : ℝ} (hx : 0 ≤ x) : sc x = x ^ (1 / 3 : ℝ) := ite_eq_left_iff.mpr (absurd hx)
private lemma sc_pow3 (x : ℝ) : sc x ^ 3 = x := by
  rw [sc]; split_ifs with h <;> [rw [← Real.rpow_natCast, ← Real.rpow_mul h];
    rw [odd3.neg_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]] <;> norm_num
private lemma sc_neg (x) : sc (-x) = -sc x :=
  odd3.strictMono_pow.injective (by rw [sc_pow3, odd3.neg_pow, sc_pow3])
private lemma sc_cube (c : ℝ) : sc (c ^ 3) = c := odd3.strictMono_pow.injective (sc_pow3 _)
private lemma sc_mono : StrictMono sc := fun _ _ h ↦
  lt_of_not_ge fun g ↦ h.not_ge (by simpa [sc_pow3] using odd3.strictMono_pow.monotone g)
private lemma sc_cont : Continuous sc := (continuous_id.rpow_const fun _ ↦ .inr (by norm_num)
  ).if_le (continuous_id.neg.rpow_const fun _ ↦ .inr (by norm_num)).neg continuous_const
  continuous_id fun _ hx ↦ by simp [← hx]
private lemma sc_deriv (x : ℝ) : HasDerivAt (fun y ↦ 3 * (y * sc y)) (4 * sc x) x := by
  have hp {z} (hz : 0 < z) : HasDerivAt (fun y ↦ 3 * (y * sc y)) (4 * sc z) z :=
    (((Real.hasDerivAt_rpow_const (p := 4 / 3) (.inl hz.ne')).const_mul 3).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hz) fun y hy ↦ by
        dsimp; rw [scP hy.le, ← Real.rpow_one_add' hy.le (by norm_num)]; norm_num)).congr_deriv
      (by rw [scP hz.le, show (4 : ℝ) / 3 - 1 = 1 / 3 by norm_num]; ring)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact (((hp (neg_pos.mpr hx)).comp x (hasDerivAt_id x).neg).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp; rw [sc_neg]; ring)).congr_deriv
      (by rw [sc_neg]; ring)
  · exact hasDerivAt_iff_tendsto_slope.mpr ((show 3 * sc 0 = 4 * sc 0 by simp [sc]) ▸
      ((sc_cont.continuousAt.const_mul 3).mono_left nhdsWithin_le_nhds).congr' (Eventually.mono
        self_mem_nhdsWithin fun y (hy : y ≠ 0) ↦ by rw [slope_def_field]; simp; field_simp [hy]))
  · exact hp hx
/-- Counterexample showing Lemma `lemINVERTLP` requires `(ℓ₁' · t')(1 / 2) ≠ 0` at `z = 0`:
`t(u) = 1 / 2 + 4 (u - 1 / 2)³` satisfies `t'(1 / 2) = 0` so `clippedInvLink` fails to be
differentiable at `0` with slope blowing up like `(1 / 4)^(1 / 3) · h^(-2 / 3)` as `h → 0⁺`. -/
theorem counterexample_lemINVERTLP_zero_deriv_at_zero : ∃ (ℓ₁ ℓ₂ t ℓ₁Inv ℓ₂Inv tInv : ℝ → ℝ),
    ContDiff ℝ 1 ℓ₁ ∧ ContDiff ℝ 1 ℓ₂ ∧ (CPELoss.ofReal ℓ₁ ℓ₂).IsWellBehaved ∧ (CPELoss.ofReal ℓ₁
      ℓ₂).IsStandardMonotone ∧ (CPELoss.ofReal ℓ₁ ℓ₂).IsDifferentiableOnOpen ∧ (CPELoss.ofReal ℓ₁
      ℓ₂).IsSymmetric ∧ (CPELoss.ofReal ℓ₁ ℓ₂).HasExtremeZeroes ∧ StrictAntiOn ℓ₁ (Icc 0 1) ∧
      StrictMonoOn ℓ₂ (Icc 0 1) ∧ StrictConvexOn ℝ (Icc 0 1) ℓ₁ ∧ StrictConvexOn ℝ (Icc 0 1) ℓ₂ ∧
      Differentiable ℝ t ∧ StrictMonoOn t (Icc 0 1) ∧ t 0 = 0 ∧ t (1 / 2) = 1 / 2 ∧ t 1 = 1 ∧ (∀ u
      ∈ Icc (0 : ℝ) 1, (CPELoss.ofReal ℓ₁ ℓ₂).bayesTiltedEstimate u = {t u}) ∧ (∀ x ∈ Icc (0 :
      ℝ) 1, ℓ₁Inv (ℓ₁ x) = x) ∧ (∀ x ∈ Icc (0 : ℝ) 1, ℓ₂Inv (ℓ₂ x) = x) ∧ (∀ u ∈ Icc (0 : ℝ) 1,
      tInv (t u) = u) ∧ deriv t (1 / 2) = 0 ∧ ¬ DifferentiableAt ℝ (clippedInvLink ℓ₁ ℓ₂ ℓ₁Inv
      ℓ₂Inv tInv) 0 ∧ (∀ h ∈ Ioo (0 : ℝ) (1 / 2), ((1 / 4 : ℝ) ^ ((1 : ℝ) / 3)) * h ^ (-(2 : ℝ) /
      3) ≤ slope (clippedInvLink ℓ₁ ℓ₂ ℓ₁Inv ℓ₂Inv tInv) 0 h) ∧ Tendsto (slope (clippedInvLink ℓ₁
      ℓ₂ ℓ₁Inv ℓ₂Inv tInv) 0) (𝓝[>] 0) atTop := by
  let t (u : ℝ) := 1 / 2 + 4 * (u - 1 / 2) ^ 3; let j (w : ℝ) := 1 / 2 + sc ((w - 1 / 2) / 4)
  let ℓ₁ (v : ℝ) := 3 * (((v - 1 / 2) / 4) * sc ((v - 1 / 2) / 4)) - v / 2 + 5 / 16
  let ℓ₂ (v : ℝ) := ℓ₁ (1 - v); let i₁ := Function.invFunOn ℓ₁ (Icc 0 1)
  let i₂ := Function.invFunOn ℓ₂ (Icc 0 1); set g := clippedInvLink ℓ₁ ℓ₂ i₁ i₂ j
  have hd₁ v : HasDerivAt ℓ₁ (sc ((v - 1 / 2) / 4) + (-1 / 2)) v := ((((sc_deriv _).comp v
    (((hasDerivAt_id' v).sub_const _).div_const 4)).sub ((hasDerivAt_id' v).div_const
    2)).add_const _).congr_deriv (by ring)
  have hd₂ v : HasDerivAt ℓ₂ (sc ((v - 1 / 2) / 4) + 1 / 2) v := ((hd₁ (1 - v)).comp_of_eq v
    ((hasDerivAt_id v).const_sub 1) rfl).congr_deriv (by
      rw [show (1 - v - 1 / 2) / 4 = -((v - 1 / 2) / 4) by ring, sc_neg]; ring)
  have hc₁ : ContDiff ℝ 1 ℓ₁ := contDiff_one_iff_deriv.mpr ⟨fun v ↦ (hd₁ v).differentiableAt,
    (funext fun v ↦ (hd₁ v).deriv) ▸ (sc_cont.comp (by fun_prop)).add continuous_const⟩
  have hc₂ : ContDiff ℝ 1 ℓ₂ := hc₁.comp (contDiff_const.sub contDiff_id)
  have ha₁ : StrictAntiOn ℓ₁ (Icc 0 1) := strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    hc₁.continuous.continuousOn fun v hv ↦ by
      rw [interior_Icc] at hv; linarith [(hd₁ v).deriv, sc_cube (1 / 2), sc_mono (by
        linarith [hv.2] : (v - 1 / 2) / 4 < (1 / 2 : ℝ) ^ 3)]
  have hm₂ : StrictMonoOn ℓ₂ (Icc 0 1) := fun _ a _ b _ ↦ ha₁ ⟨by linarith [b.2], by
    linarith [b.1]⟩ ⟨by linarith [a.2], by linarith [a.1]⟩ (by linarith)
  have hsc {s} (hs : Convex ℝ s) k f (hf : ∀ v, HasDerivAt f (sc ((v - 1 / 2) / 4) + k) v) :
      StrictConvexOn ℝ s f := StrictMonoOn.strictConvexOn_of_deriv hs
    (continuous_iff_continuousAt.mpr fun v ↦ (hf v).continuousAt).continuousOn fun a _ b _ _ ↦ by
      rw [(hf a).deriv, (hf b).deriv]; exact add_lt_add_left (sc_mono (by linarith)) k
  have hsc₁ := hsc (convex_Icc 0 1) (-1 / 2) ℓ₁ hd₁
  have hsc₂ := hsc (convex_Icc 0 1) (1 / 2) ℓ₂ hd₂
  have hv₁ : ℓ₁ 1 = 0 ∧ ℓ₁ 0 = 1 / 2 := by
    dsimp [ℓ₁]; rw [show (1 - 1 / 2 : ℝ) / 4 = (1 / 2) ^ 3 by norm_num,
      show (0 - 1 / 2 : ℝ) / 4 = (-1 / 2) ^ 3 by norm_num, sc_cube, sc_cube]; norm_num
  have hv₂ : ℓ₂ 0 = 0 ∧ ℓ₂ 1 = 1 / 2 := by simpa [ℓ₂] using hv₁
  have htd u : HasDerivAt t (12 * (u - 1 / 2) ^ 2) u := (((((hasDerivAt_id u).sub_const _).pow
    3).const_mul 4).const_add _).congr_deriv (by dsimp; ring)
  have hts : StrictMono t := fun a b _ ↦ by
    dsimp [t]; linarith [odd3.strictMono_pow (by linarith : a - 1 / 2 < b - 1 / 2)]
  have ⟨ht0, ht1⟩ : t 0 = 0 ∧ t 1 = 1 := by norm_num [t]
  obtain ⟨hwb, hstd, hD, hE, hBTE⟩ := cpeBte (fun v ↦ (hd₁ v).differentiableAt)
    (fun v ↦ (hd₂ v).differentiableAt) ha₁ hm₂ hv₁.1 hv₂.1 hsc₁ hsc₂ (fun u hu ↦
      ⟨ht0 ▸ hts.monotone hu.1, ht1 ▸ hts.monotone hu.2⟩) fun u _ v ↦ by
      have hΦd y : HasDerivAt (fun z ↦ u * ℓ₁ z + (1 - u) * ℓ₂ z) (sc ((y - 1 / 2) / 4) + (1 / 2
          - u)) y := (((hd₁ y).const_mul u).add ((hd₂ y).const_mul (1 - u))).congr_deriv (by ring)
      exact (hsc convex_univ (1 / 2 - u) _ hΦd).convexOn.isMinOn_of_rightDeriv_eq_zero (by simp)
        (by rw [(hΦd (t u)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _), show
          (t u - 1 / 2) / 4 = (u - 1 / 2) ^ 3 by dsimp [t]; ring, sc_cube]; ring) trivial
  have hi₂ : ∀ x ∈ Icc 0 1, i₂ (ℓ₂ x) = x := fun _ h ↦ hm₂.injOn.leftInvOn_invFunOn h
  have hj : ∀ u ∈ Icc 0 1, j (t u) = u := fun u _ ↦ by
    dsimp [j, t]
    rw [show (1 / 2 + 4 * (u - 1 / 2) ^ 3 - 1 / 2) / 4 = (u - 1 / 2) ^ 3 by ring, sc_cube]; ring
  have hslope_lb : ∀ h ∈ Ioo (0 : ℝ) (1 / 2), ((1 / 4 : ℝ) ^ ((1 : ℝ) / 3)) * h ^ (-(2 : ℝ) / 3)
      ≤ slope g 0 h := fun h hh ↦ by
    obtain ⟨v, hv, hℓv⟩ := intermediate_value_Icc zero_le_one hc₂.continuous.continuousOn (show 7
      / 8 * h + 1 / 16 ∈ Icc (ℓ₂ 0) (ℓ₂ 1) by rw [hv₂.1, hv₂.2]; constructor <;> linarith [hh.1,
      hh.2])
    have hlt : ℓ₂ (1 / 2 + h) < 7 / 8 * h + 1 / 16 := by
      dsimp [ℓ₂, ℓ₁]; rw [show (1 - (1 / 2 + h) - 1 / 2) / 4 = -(h / 4) by ring, sc_neg]
      nlinarith [hh.1, (sc_mono (by linarith [hh.2] : h / 4 < (1 / 2 : ℝ) ^ 3)).trans_eq
        (sc_cube _)]
    have hvh := (hm₂.lt_iff_lt ⟨by linarith [hh.1], by linarith [hh.2]⟩ hv).mp (hℓv.symm ▸ hlt)
    have hg0 : g 0 = 1 / 2 := by
      dsimp [g]; rw [cP (by linarith [hv₁.2]) le_rfl (by linarith [hv₂.2]), mul_zero, zero_add,
        hi₂ _ (by norm_num)]; norm_num [j, sc]
    have hgh : g h = j v := by
      dsimp [g]; rw [cP (by linarith [hv₁.2]) hh.1.le (by linarith [hv₂.2, hh.2]), hv₂.2,
        show ℓ₂ (1 / 2) = 1 / 16 by dsimp [ℓ₂, ℓ₁]; norm_num [sc],
        show ((1 / 2 - 1 / 16) / (1 / 2)) * h + 1 / 16 = ℓ₂ v by linarith, hi₂ v hv]
    rw [slope_def_field, sub_zero, hg0, hgh, le_div_iff₀ hh.1, mul_assoc, ← Real.rpow_add_one
      hh.1.ne', show -(2 : ℝ) / 3 + 1 = 1 / 3 by norm_num, ← Real.mul_rpow (by norm_num) hh.1.le]
    simpa [j, sc, hh.1.le] using sc_mono.monotone (show 1 / 4 * h ≤ (v - 1 / 2) / 4 by linarith)
  have htend : Tendsto (slope g 0) (𝓝[>] 0) atTop := tendsto_atTop_mono' (𝓝[>] 0)
    (Eventually.mono (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) hslope_lb)
    ((tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(2 : ℝ) / 3 < 0)).const_mul_atTop
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4) ((1 : ℝ) / 3)))
  exact ⟨ℓ₁, ℓ₂, t, i₁, i₂, j, hc₁, hc₂, hwb, hstd, hD, (CPELoss.isSymmetric_iff _).mpr fun _ _ ↦
    by simp [ℓ₂, sub_sub_cancel], hE, ha₁, hm₂, hsc₁, hsc₂, fun u ↦ (htd u).differentiableAt,
    hts.strictMonoOn _, ht0, by norm_num [t], ht1, hBTE, fun _ h ↦ ha₁.injOn.leftInvOn_invFunOn h,
    hi₂, hj, by rw [(htd (1 / 2)).deriv]; norm_num, fun hd ↦ not_tendsto_nhds_of_tendsto_atTop htend
    _ (hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt).2, hslope_lb, htend⟩

/-! ### Section 3: Closed-form `α`-loss CIL (`lemPILalphaloss`, `eq:tildefupdate`) -/

/-- Closed-form clipped link `f_{ℓ^α}(u)` for `α`-loss (`main.tex:1713–1718`). -/
noncomputable def alphaClippedLink (α u : ℝ) : ℝ := holderConj α * (if u ≤ 1 / 2 then (2 * u ^ α
  / (u ^ α + (1 - u) ^ α)) ^ (holderConj α)⁻¹ - 1 else 1 - (2 * (1 - u) ^ α / (u ^ α +
  (1 - u) ^ α)) ^ (holderConj α)⁻¹)
lemma alphaClippedLink_def (α u : ℝ) : alphaClippedLink α u = holderConj α * (if u ≤ 1 / 2 then
    (2 * u ^ α / (u ^ α + (1 - u) ^ α)) ^ (holderConj α)⁻¹ - 1 else 1 - (2 * (1 - u) ^ α /
    (u ^ α + (1 - u) ^ α)) ^ (holderConj α)⁻¹) := by rfl
/-- Closed-form clipped inverse link `f̃⁻¹(z)` for `α`-loss (`main.tex:1719–1726`). -/
noncomputable def alphaCIL (α z : ℝ) : ℝ := if z ≤ -holderConj α then 0 else if z ≤ 0 then
  (holderConj α + z) ^ (holderConj α / α) / ((holderConj α + z) ^ (holderConj α / α) + (2 *
  (holderConj α) ^ holderConj α - (holderConj α + z) ^ holderConj α) ^ α⁻¹) else if z ≤
  holderConj α then (2 * (holderConj α) ^ holderConj α - (holderConj α - z) ^ holderConj α) ^ α⁻¹
  / ((holderConj α - z) ^ (holderConj α / α) + (2 * (holderConj α) ^ holderConj α - (holderConj
  α - z) ^ holderConj α) ^ α⁻¹) else 1
lemma alphaCIL_def (α z : ℝ) : alphaCIL α z = if z ≤ -holderConj α then 0 else if z ≤ 0 then
    (holderConj α + z) ^ (holderConj α / α) / ((holderConj α + z) ^ (holderConj α / α) + (2 *
    (holderConj α) ^ holderConj α - (holderConj α + z) ^ holderConj α) ^ α⁻¹) else if z ≤
    holderConj α then (2 * (holderConj α) ^ holderConj α - (holderConj α - z) ^ holderConj α) ^
    α⁻¹ / ((holderConj α - z) ^ (holderConj α / α) + (2 * (holderConj α) ^ holderConj α -
    (holderConj α - z) ^ holderConj α) ^ α⁻¹) else 1 := by rfl
private noncomputable def cA (α z : ℝ) := (holderConj α + z) ^ (holderConj α / α)
private noncomputable def cB (α z : ℝ) :=
  (2 * (holderConj α) ^ holderConj α - (holderConj α + z) ^ holderConj α) ^ α⁻¹
private noncomputable def cQ (α z : ℝ) := cA α z / (cA α z + cB α z)
private lemma hcP {α} (h : 1 < α) : 0 < holderConj α :=
  holderConj_def α ▸ div_pos (by linarith) (by linarith)
private lemma cPD {α u : ℝ} (h : 0 < α) (hu : u ∈ Icc 0 1) : 0 < u ^ α + (1 - u) ^ α :=
  hu.1.eq_or_lt.elim (fun e ↦ by simp [← e, Real.zero_rpow h.ne']) fun _ ↦
    add_pos_of_pos_of_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _)
private lemma cD {α w : ℝ} (hα : 1 < α) (h1 : -holderConj α ≤ w) (h2 : w ≤ 0) : 0 < 2 *
    (holderConj α) ^ holderConj α - (holderConj α + w) ^ holderConj α := sub_pos.mpr <|
  (Real.rpow_le_rpow (by linarith) (by linarith) (hcP hα).le).trans_lt <|
    lt_two_mul_self (Real.rpow_pos_of_pos (hcP hα) _)
private lemma cX {α w : ℝ} (hα : 1 < α) (h1 : -holderConj α < w) (h2 : w ≤ 0) : 0 < holderConj α
    + w ∧ 0 < 2 * (holderConj α) ^ holderConj α - (holderConj α + w) ^ holderConj α ∧ 0 < cA α w
    ∧ 0 < cB α w := ⟨by linarith, cD hα h1.le h2, Real.rpow_pos_of_pos (by linarith) _,
  Real.rpow_pos_of_pos (cD hα h1.le h2) _⟩
private lemma cLe {α z} (h : z ≤ -holderConj α) : alphaCIL α z = 0 :=
  alphaCIL_def α z ▸ ite_eq_left_iff.mpr (absurd h)
private lemma cNeg {α z} (hα : 1 < α) (h1 : -holderConj α ≤ z) (h2 : z ≤ 0) :
    alphaCIL α z = cQ α z := by
  rw [alphaCIL_def]; split_ifs with h
  · obtain rfl := h1.antisymm h; simp [cQ, cA, (div_pos (hcP hα) (zero_lt_one.trans hα)).ne']
  · rfl
/-- Rewritten `α / (α - 1)` form of `alphaCIL` (`main.tex:1730–1738`, `eq:tildefupdate`). -/
theorem alphaCIL_eq_tildefupdate {α : ℝ} (hα : 1 < α) (z : ℝ) : alphaCIL α z = if z ≤ -(α / (α -
    1)) then 0 else if z ≤ 0 then (α / (α - 1) + z) ^ (1 / (α - 1)) / ((α / (α - 1) + z) ^ (1 /
    (α - 1)) + (2 * (α / (α - 1)) ^ (α / (α - 1)) - (α / (α - 1) + z) ^ (α / (α - 1))) ^ α⁻¹)
    else if z ≤ α / (α - 1) then (2 * (α / (α - 1)) ^ (α / (α - 1)) - (α / (α - 1) - z) ^ (α /
    (α - 1))) ^ α⁻¹ / ((α / (α - 1) - z) ^ (1 / (α - 1)) + (2 * (α / (α - 1)) ^ (α / (α - 1)) -
    (α / (α - 1) - z) ^ (α / (α - 1))) ^ α⁻¹) else 1 := by
  rw [alphaCIL_def, show holderConj α / α = 1 / (α - 1) by
    rw [holderConj_def]; field_simp [show α ≠ 0 by linarith], holderConj_def]
/-- `alphaClippedLink α u` agrees with `clippedLink` applied to `alphaLoss α` on `[0, 1]`. -/
theorem alphaClippedLink_eq_clippedLink {α u : ℝ} (hα : 1 < α) (hu : u ∈ Icc (0 : ℝ) 1) :
    alphaClippedLink α u = clippedLink (fun v ↦ ((alphaLoss (α : EReal)).lossPos v).toReal)
      (fun v ↦ ((alphaLoss (α : EReal)).lossNeg v).toReal) (alphaTiltedProb α) u := by
  have hα0 := zero_lt_one.trans hα; have hc := hcP hα; have hS := cPD hα0 hu
  set c := holderConj α; set L₁ : ℝ → ℝ := fun v ↦ ((alphaLoss (α : EReal)).lossPos v).toReal
  have hℓ {v} (hv : 0 ≤ v) : L₁ v = c * (1 - v ^ c⁻¹) := hv.eq_or_lt.elim (fun h ↦ by
    rw [← h]; dsimp [L₁]; rw [alphaLoss_coe_lossPos_of_nonpos_of_one_lt hα le_rfl,
      EReal.toReal_coe, ← holderConj_def]; simp [c, hc.ne']) fun hp ↦ by
    dsimp [L₁, c]
    rw [alphaLoss_coe_lossPos_of_pos hα0 hα.ne' hp, EReal.toReal_coe, holderConj_def, inv_div]
  have hbr {x} (hx : 0 ≤ x) : c * ((2 * x) ^ c⁻¹ - 1) = (L₁ 0 / (L₁ 0 - L₁ (1 / 2))) *
      (L₁ (1 / 2) - L₁ x) := by
    rw [hℓ le_rfl, hℓ (by norm_num), hℓ hx, Real.zero_rpow (inv_ne_zero hc.ne'), one_div,
      Real.inv_rpow two_pos.le, Real.mul_rpow two_pos.le hx]; field_simp [hc.ne']; ring
  rw [alphaClippedLink_def, clippedLink_def]; split_ifs
  · rw [clippedLinkNeg_def, clippedScalePos_def, mul_div_assoc, ← alphaTiltedProb_def]
    exact hbr (alphaTiltedProb_def α u ▸ div_nonneg (Real.rpow_nonneg hu.1 α) hS.le)
  · have hb := hbr (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hu.2) α) hS.le)
    simp only [clippedLinkPos_def, clippedScaleNeg_def, alphaLoss_lossNeg, ← alphaLoss_lossPos,
      sub_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    rw [show 1 - alphaTiltedProb α u = (1 - u) ^ α / (u ^ α + (1 - u) ^ α) by
      rw [alphaTiltedProb_def]; field_simp [hS.ne']; ring]
    rw [← mul_div_assoc] at hb; linarith [hb]
private lemma aSub {α : ℝ} (u : ℝ) : alphaClippedLink α (1 - u) = -alphaClippedLink α u := by
  rw [alphaClippedLink_def, alphaClippedLink_def]; split_ifs
  · norm_num [show u = 1 / 2 by linarith]; rw [← two_mul, div_self (by positivity)]; simp
  all_goals first | linarith | (simp [add_comm]; ring)
/-- At `z = 0`, `alphaCIL α 0 = 1 / 2` for every `1 < α`. -/
@[simp] theorem alphaCIL_zero {α : ℝ} (hα : 1 < α) : alphaCIL α 0 = 1 / 2 := by
  have hc := hcP hα; rw [cNeg hα (neg_le.mpr (by linarith)) le_rfl]; dsimp only [cQ, cA, cB]
  rw [add_zero, two_mul, add_sub_cancel_right, ← Real.rpow_mul hc.le, div_eq_mul_inv]
  field_simp [(Real.rpow_pos_of_pos hc _).ne']; ring
/-- Odd symmetry around `1 / 2`: `alphaCIL α (-z) = 1 - alphaCIL α z` for all `z : ℝ`, `1 < α`. -/
theorem alphaCIL_neg {α : ℝ} (hα : 1 < α) (z : ℝ) : alphaCIL α (-z) = 1 - alphaCIL α z := by
  have hc := hcP hα; suffices h : ∀ w ≤ 0, alphaCIL α (-w) = 1 - alphaCIL α w from (le_or_gt z
    0).elim (h z) fun _ ↦ by linarith [neg_neg z ▸ h (-z) (by linarith)]
  intro w hw; rcases lt_trichotomy w (-holderConj α) with hw1 | rfl | hw1
  · rw [cLe hw1.le, alphaCIL_def]; split_ifs <;> linarith
  · rw [neg_neg, cLe le_rfl, alphaCIL_def]; split_ifs <;> try linarith
    simp [hc.ne', (zero_lt_one.trans hα).ne', div_self (by positivity : (2 * (holderConj α) ^
      holderConj α) ^ α⁻¹ ≠ 0)]
  · rcases hw.eq_or_lt with rfl | _; · rw [neg_zero, alphaCIL_zero hα]; norm_num
    obtain ⟨_, _, hA, hB⟩ := cX hα hw1 hw; rw [cNeg hα hw1.le hw, alphaCIL_def]
    split_ifs <;> try linarith
    rw [sub_neg_eq_add]; change cB α w / (cA α w + cB α w) = 1 - cQ α w; dsimp [cQ]
    field_simp [(add_pos hA hB).ne']; ring
private lemma cGe {α z : ℝ} (hα : 1 < α) (hz : holderConj α ≤ z) : alphaCIL α z = 1 := by
  rw [← neg_neg z, alphaCIL_neg hα, cLe (by linarith), sub_zero]
/-- On `(-holderConj α, holderConj α)`, `alphaCIL α z` takes values strictly inside `(0, 1)`. -/
theorem alphaCIL_mem_Ioo {α z : ℝ} (hα : 1 < α) (hz : z ∈ Ioo (-holderConj α) (holderConj α)) :
    alphaCIL α z ∈ Ioo (0 : ℝ) 1 :=
  have hn w (h1 : -holderConj α < w) (h2 : w ≤ 0) : alphaCIL α w ∈ Ioo 0 1 :=
    let ⟨_, _, hA, hB⟩ := cX hα h1 h2; cNeg hα h1.le h2 ▸ ⟨div_pos hA (add_pos hA hB),
      (div_lt_one (add_pos hA hB)).mpr (by linarith)⟩
  (le_or_gt z 0).elim (hn z hz.1) fun hz0 ↦ by
    obtain ⟨h1, h2⟩ := hn (-z) (by linarith [hz.2]) (by linarith)
    rw [← neg_neg z, alphaCIL_neg hα]
    exact ⟨by linarith, by linarith⟩
/-- Everywhere on `ℝ`, `alphaCIL α z ∈ [0, 1]` for `1 < α`. -/
theorem alphaCIL_mem_Icc {α : ℝ} (hα : 1 < α) (z : ℝ) : alphaCIL α z ∈ Icc (0 : ℝ) 1 :=
  (le_or_gt z (-holderConj α)).elim (fun hz ↦ by rw [cLe hz]; norm_num) fun hz1 ↦ (lt_or_ge z
    (holderConj α)).elim (fun hz2 ↦ Ioo_subset_Icc_self (alphaCIL_mem_Ioo hα ⟨hz1, hz2⟩))
    fun hz2 ↦ by rw [cGe hα hz2]; norm_num
private lemma aLM {α w : ℝ} (hα : 1 < α) (hw : w ∈ Icc 0 (1 / 2)) : alphaClippedLink α w =
    holderConj α * ((2 * w ^ α / (w ^ α + (1 - w) ^ α)) ^ (holderConj α)⁻¹ - 1) ∧
    alphaClippedLink α w ∈ Icc (-holderConj α) 0 := by
  have hα0 := zero_lt_one.trans hα; have hc := hcP hα; have hwle : w ≤ 1 - w := by linarith [hw.2]
  have hS := cPD hα0 ⟨hw.1, by linarith [hw.2]⟩; have hr := div_nonneg (mul_nonneg two_pos.le
    (Real.rpow_nonneg hw.1 α)) hS.le; have := Real.rpow_nonneg hr (holderConj α)⁻¹
  rw [alphaClippedLink_def, ite_eq_left_iff.mpr (absurd hw.2)]; exact ⟨rfl, ⟨by nlinarith,
    mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr (Real.rpow_le_one hr ((div_le_one hS).mpr
    (by linarith [Real.rpow_le_rpow hw.1 hwle hα0.le])) (inv_pos.mpr hc).le))⟩⟩
/-- Left inversion on `[0, 1]`: `alphaCIL α (alphaClippedLink α u) = u` for `1 < α`. -/
theorem alphaCIL_alphaClippedLink {α u : ℝ} (hα : 1 < α) (hu : u ∈ Icc (0 : ℝ) 1) :
    alphaCIL α (alphaClippedLink α u) = u := by
  have hα0 := zero_lt_one.trans hα; have hc := hcP hα
  have hl w (hw : w ∈ Icc 0 (1 / 2)) : alphaCIL α (alphaClippedLink α w) = w := by
    rcases hw.1.eq_or_lt with rfl | hw0; · simp [alphaClippedLink_def, hα0.ne', hc.ne', cLe]
    obtain ⟨hze, hmem⟩ := aLM hα hw; set c := holderConj α; set S := w ^ α + (1 - w) ^ α
    set r := 2 * w ^ α / S; set z := alphaClippedLink α w; set P := c ^ (c / α) * (2 / S) ^ α⁻¹
    have hS := cPD hα0 ⟨hw.1, by linarith [hw.2]⟩; have hw1 : 0 ≤ 1 - w := by linarith [hw.2]
    have hp {y} (hy : 0 ≤ y) : (2 * y ^ α / S) ^ α⁻¹ = (2 / S) ^ α⁻¹ * y := by
      rw [mul_div_right_comm, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hy,
        mul_inv_cancel₀ hα0.ne', Real.rpow_one]
    have hrp {p : ℝ} : (c + z) ^ p = c ^ p * r ^ (c⁻¹ * p) := by
      rw [show c + z = c * r ^ c⁻¹ by rw [hze]; ring, Real.mul_rpow hc.le (by positivity),
        ← Real.rpow_mul (by positivity : 0 ≤ r)]
    have hcA : cA α z = P * w := by
      dsimp [cA, P]; rw [hrp, show c⁻¹ * (c / α) = α⁻¹ by field_simp [hc.ne'], hp hw0.le]; ring
    have hcB : cB α z = P * (1 - w) := by
      dsimp [cB, P]; rw [hrp, inv_mul_cancel₀ hc.ne', Real.rpow_one, show 2 * c ^ c - c ^ c * r = c
        ^ c * (2 * (1 - w) ^ α / S) by dsimp [r, S]; field_simp [hS.ne']; ring, Real.mul_rpow (by
        positivity) (by positivity), ← Real.rpow_mul hc.le, show c * α⁻¹ = c / α by ring, hp hw1]
      ring
    rw [cNeg hα hmem.1 hmem.2, cQ, hcA, hcB]; field_simp [(by positivity : P ≠ 0)]; ring
  exact (le_or_gt u (1 / 2)).elim (fun h ↦ hl u ⟨hu.1, h⟩) fun _ ↦ by
    have h := hl (1 - u) ⟨sub_nonneg.mpr hu.2, by linarith⟩; rw [aSub, alphaCIL_neg hα] at h
    linarith
private lemma aSM {α : ℝ} (hα : 1 < α) :
    StrictMonoOn (alphaCIL α) (Icc (-holderConj α) (holderConj α)) := by
  have hα0 := zero_lt_one.trans hα; have hc := hcP hα; set c := holderConj α
  have hl : StrictMonoOn (alphaCIL α) (Icc (-c) 0) := fun a ha b hb hab ↦ by
    obtain ⟨_, _, hAb, hBb⟩ := cX hα (by linarith [ha.1]) hb.2
    rw [cNeg hα ha.1 ha.2, cNeg hα (ha.1.trans hab.le) hb.2, cQ, cQ, div_lt_div_iff₀
      (add_pos_of_nonneg_of_pos (show 0 ≤ cA α a from Real.rpow_nonneg (by linarith [ha.1]) _)
        (show 0 < cB α a from Real.rpow_pos_of_pos (cD hα ha.1 ha.2) _)) (add_pos hAb hBb)]
    nlinarith [show cA α a < cA α b from Real.rpow_lt_rpow (by linarith [ha.1]) (by linarith)
      (div_pos hc hα0), show cB α b < cB α a from Real.rpow_lt_rpow (cD hα (ha.1.trans hab.le)
      hb.2).le (sub_lt_sub_left (Real.rpow_lt_rpow (by linarith [ha.1]) (by linarith) hc) _)
      (inv_pos.mpr hα0)]
  intro a ⟨ha1, _⟩ b ⟨_, hb2⟩ hab; refine (le_or_gt b 0).elim (fun h ↦ hl ⟨ha1, hab.le.trans h⟩
    ⟨ha1.trans hab.le, h⟩ hab) fun hb0 ↦ (le_or_gt 0 a).elim (fun ha0 ↦ by
    linarith [hl ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (neg_lt_neg hab),
      alphaCIL_neg hα a, alphaCIL_neg hα b]) fun ha0 ↦ by
    linarith [hl ⟨ha1, ha0.le⟩ ⟨neg_nonpos.mpr hc.le, le_rfl⟩ ha0, hl ⟨by linarith, by linarith⟩
      ⟨neg_nonpos.mpr hc.le, le_rfl⟩ (neg_lt_zero.mpr hb0), alphaCIL_zero hα, alphaCIL_neg hα b]
/-- Right inversion on `[-holderConj α, holderConj α]`: `alphaClippedLink α (alphaCIL α z) = z`
for `1 < α`. -/
theorem alphaClippedLink_alphaCIL {α z : ℝ} (hα : 1 < α) (hz : z ∈ Icc (-holderConj α) (holderConj
    α)) : alphaClippedLink α (alphaCIL α z) = z :=
  have hm := alphaCIL_mem_Icc hα z
  (aSM hα).injOn ((le_or_gt (alphaCIL α z) (1 / 2)).elim (fun h ↦ Icc_subset_Icc_right (hcP hα).le
    (aLM hα ⟨hm.1, h⟩).2) fun _ ↦ have h := aSub (alphaCIL α z) ▸ (aLM hα ⟨sub_nonneg.mpr hm.2,
    by linarith⟩).2; ⟨by linarith [h.2, hcP hα], by linarith [h.1]⟩) hz
    (alphaCIL_alphaClippedLink hα hm)
/-- `alphaCIL α` is continuous on all of `ℝ` for every `1 < α`. -/
theorem continuous_alphaCIL {α : ℝ} (hα : 1 < α) : Continuous (alphaCIL α) := by
  have hc := hcP hα; set c := holderConj α; have hl : ContinuousOn (c + ·) (Icc (-c) 0) := by
    fun_prop
  have hc2 : ContinuousOn (alphaCIL α) (Icc (-c) 0) := ((hl.rpow_const fun _ _ ↦ .inr (by
    positivity)).div ((hl.rpow_const fun _ _ ↦ .inr (by positivity)).fun_add
    ((continuousOn_const.sub (hl.rpow_const fun _ _ ↦ .inr hc.le)).rpow_const fun _ hz ↦ .inl
    (cD hα hz.1 hz.2).ne')) fun _ hz ↦ (add_pos_of_nonneg_of_pos (Real.rpow_nonneg (by
    linarith [hz.1]) _) (Real.rpow_pos_of_pos (cD hα hz.1 hz.2) _)).ne').congr fun _ hz ↦ cNeg hα
    hz.1 hz.2
  exact cont4 (neg_lt_zero.mpr hc).le hc.le (continuousOn_const.congr fun _ ↦ cLe) hc2
    ((continuousOn_const.fun_sub (hc2.comp continuous_neg.continuousOn fun _ hz ↦ ⟨by linarith
      [hz.2], by linarith [hz.1]⟩)).congr fun z _ ↦ by dsimp; rw [← neg_neg z, alphaCIL_neg hα,
      neg_neg]) (continuousOn_const.congr fun _ ↦ cGe hα)
/-- `alphaCIL α` is strictly increasing on `[-holderConj α, holderConj α]` for `1 < α`. -/
theorem strictMonoOn_alphaCIL {α : ℝ} (hα : 1 < α) : StrictMonoOn (alphaCIL α) (Icc (-holderConj
    α) (holderConj α)) := by exact aSM hα
/-- `alphaCIL α` is monotone non-decreasing on all of `ℝ` for `1 < α`. -/
theorem monotone_alphaCIL {α : ℝ} (hα : 1 < α) : Monotone (alphaCIL α) := fun a b hab ↦
  (le_or_gt a (-holderConj α)).elim (fun ha ↦ by rw [cLe ha]; exact (alphaCIL_mem_Icc hα b).1)
    fun ha ↦ (le_or_gt (holderConj α) b).elim (fun hb ↦ cGe hα hb ▸ (alphaCIL_mem_Icc hα a).2)
      fun hb ↦ (strictMonoOn_alphaCIL hα).monotoneOn ⟨ha.le, hab.trans hb.le⟩
        ⟨ha.le.trans hab, hb.le⟩ hab
/-- `alphaCIL α` is differentiable everywhere on `ℝ \ {-holderConj α, holderConj α}` for `1 < α`
(including at `z = 0`). -/
theorem differentiableOn_alphaCIL_compl_endpoints {α : ℝ} (hα : 1 < α) :
    DifferentiableOn ℝ (alphaCIL α) ({-holderConj α, holderConj α} : Set ℝ)ᶜ := by
  have hc := hcP hα; set c := holderConj α
  have hQd z (hz : z ∈ Ioc (-c) 0) : DifferentiableAt ℝ (cQ α) z := by
    obtain ⟨hs, hd, hA0, hB0⟩ := cX hα hz.1 hz.2
    have hr {p : ℝ} : DifferentiableAt ℝ (fun w ↦ (c + w) ^ p) z :=
      (by fun_prop : DifferentiableAt ℝ (c + ·) z).rpow_const (.inl hs.ne')
    exact hr.div (hr.add ((hr.const_sub _).rpow_const (.inl hd.ne'))) (add_pos hA0 hB0).ne'
  have hpos {w} (h1 : 0 < w) (h2 : w < c) : alphaCIL α w = 1 - cQ α (-w) := by
    rw [← neg_neg w, alphaCIL_neg hα, neg_neg, cNeg hα (by linarith) (by linarith)]
  have hQ0 := (hQd 0 ⟨neg_lt_zero.mpr hc, le_rfl⟩).hasDerivAt
  have hd0 : DifferentiableAt ℝ (alphaCIL α) 0 := (hd_if (by
    dsimp; rw [neg_zero, (cNeg hα (neg_nonpos.mpr hc.le) le_rfl).symm.trans (alphaCIL_zero hα)]
    norm_num) hQ0 ((hQ0.comp_of_eq 0 (hasDerivAt_neg 0) neg_zero.symm).const_sub 1 |>.congr_deriv
    (by ring))).differentiableAt.congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds
    (neg_neg_of_pos hc) hc) fun w hw ↦ by
      dsimp; split_ifs with h <;> [exact cNeg hα hw.1.le h; exact hpos (not_le.mp h) hw.2])
  intro z hz; simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
  exact (lt_or_gt_of_ne hz.1).elim (fun h₁ ↦ dwC (Iio_mem_nhds h₁) fun _ hw ↦ cLe hw.le) fun h₁ ↦
    (lt_trichotomy z 0).elim (fun h₂ ↦ ((hQd z ⟨h₁, h₂.le⟩).congr_of_eventuallyEq (Eventually.mono
      (Ioo_mem_nhds h₁ h₂) fun _ hw ↦ cNeg hα hw.1.le hw.2.le)).differentiableWithinAt) fun h₂ ↦
    h₂.elim (fun h₀ ↦ h₀ ▸ hd0.differentiableWithinAt) fun h₂ ↦ (lt_or_gt_of_ne hz.2).elim (fun
      h₃ ↦ (((hQd (-z) ⟨by linarith, by linarith⟩).comp z differentiableAt_id.neg).const_sub 1
      |>.congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds h₂ h₃) fun _ hw ↦ hpos hw.1
      hw.2)).differentiableWithinAt) fun h₃ ↦ dwC (Ioi_mem_nhds h₃) fun _ hw ↦ cGe hα hw.le

/-! ### Section 4: Naive partial-loss clipping vanishes (`remDer`, `main.tex:1746–1748`) -/

/-- Naively clipped positive partial loss replacing `ℓ₁(u)` by `0` on `[1 / 2, 1]`. -/
noncomputable def naiveClippedPartialLossPos (ℓ₁ : ℝ → ℝ) (u : ℝ) : EReal :=
  if 1 / 2 ≤ u then 0 else (ℓ₁ u : EReal)
lemma naiveClippedPartialLossPos_def (ℓ₁ : ℝ → ℝ) (u : ℝ) :
    naiveClippedPartialLossPos ℓ₁ u = if 1 / 2 ≤ u then 0 else (ℓ₁ u : EReal) := by rfl
/-- Naively clipped negative partial loss replacing `ℓ₂(u)` by `0` on `[0, 1 / 2]`. -/
noncomputable def naiveClippedPartialLossNeg (ℓ₂ : ℝ → ℝ) (u : ℝ) : EReal :=
  if u ≤ 1 / 2 then 0 else (ℓ₂ u : EReal)
lemma naiveClippedPartialLossNeg_def (ℓ₂ : ℝ → ℝ) (u : ℝ) :
    naiveClippedPartialLossNeg ℓ₂ u = if u ≤ 1 / 2 then 0 else (ℓ₂ u : EReal) := by rfl
/-- CPE loss formed from the naively clipped partial losses (`main.tex:1746–1748`). -/
noncomputable def naiveClippedCPELoss (ℓ₁ ℓ₂ : ℝ → ℝ) : CPELoss :=
  ⟨naiveClippedPartialLossPos ℓ₁, naiveClippedPartialLossNeg ℓ₂⟩
lemma naiveClippedCPELoss_def (ℓ₁ ℓ₂ : ℝ → ℝ) : naiveClippedCPELoss ℓ₁ ℓ₂ =
    ⟨naiveClippedPartialLossPos ℓ₁, naiveClippedPartialLossNeg ℓ₂⟩ := by rfl
@[simp] lemma naiveClippedCPELoss_lossPos (ℓ₁ ℓ₂ : ℝ → ℝ) (u : ℝ) :
    (naiveClippedCPELoss ℓ₁ ℓ₂).lossPos u = naiveClippedPartialLossPos ℓ₁ u := by rfl
@[simp] lemma naiveClippedCPELoss_lossNeg (ℓ₁ ℓ₂ : ℝ → ℝ) (u : ℝ) :
    (naiveClippedCPELoss ℓ₁ ℓ₂).lossNeg u = naiveClippedPartialLossNeg ℓ₂ u := by rfl
/-- For non-negative `ℓ₁, ℓ₂` on `[0, 1]`, `naiveClippedCPELoss` has zero extended Bayes risk. -/
theorem bayesRiskEReal_naiveClippedCPELoss {ℓ₁ ℓ₂ : ℝ → ℝ} (h₁ : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ ℓ₁ u)
    (h₂ : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ ℓ₂ u) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    (naiveClippedCPELoss ℓ₁ ℓ₂).bayesRiskEReal v = 0 := by
  rw [CPELoss.bayesRiskEReal_def]; refine le_antisymm ((iInf₂_le (1 / 2) (by norm_num)).trans_eq
    (by simp [CPELoss.pointwiseRisk_def, naiveClippedPartialLossPos_def,
      naiveClippedPartialLossNeg_def])) (le_iInf₂ fun u hu ↦ ?_)
  simp only [CPELoss.pointwiseRisk_def, naiveClippedCPELoss_lossPos, naiveClippedCPELoss_lossNeg,
    naiveClippedPartialLossPos_def, naiveClippedPartialLossNeg_def]
  refine add_nonneg (mul_nonneg (EReal.coe_nonneg.mpr hv.1) ?_) (mul_nonneg (EReal.coe_nonneg.mpr
    (sub_nonneg.mpr hv.2)) ?_) <;> split_ifs <;> simp [h₁ u hu, h₂ u hu]
/-- For non-negative `ℓ₁, ℓ₂` on `[0, 1]`, `naiveClippedCPELoss` has zero real Bayes risk. -/
theorem bayesRisk_naiveClippedCPELoss {ℓ₁ ℓ₂ : ℝ → ℝ} (h₁ : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ ℓ₁ u)
    (h₂ : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ ℓ₂ u) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    (naiveClippedCPELoss ℓ₁ ℓ₂).bayesRisk v = 0 :=
  CPELoss.bayesRisk_def _ v ▸ bayesRiskEReal_naiveClippedCPELoss h₁ h₂ hv ▸ EReal.toReal_zero
/-- Remark `remDer` (`main.tex:1746–1748`):
`deriv (naiveClippedCPELoss ℓ₁ ℓ₂).bayesRisk v = 0`. -/
theorem deriv_bayesRisk_naiveClippedCPELoss {ℓ₁ ℓ₂ : ℝ → ℝ} (h₁ : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ ℓ₁ u)
    (h₂ : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ ℓ₂ u) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) : deriv
    (naiveClippedCPELoss ℓ₁ ℓ₂).bayesRisk v = 0 := ((hasDerivAt_const v 0).congr_of_eventuallyEq
  (Eventually.mono (Ioo_mem_nhds hv.1 hv.2) fun _ hw ↦ bayesRisk_naiveClippedCPELoss h₁ h₂
    (Ioo_subset_Icc_self hw))).deriv

end Papers.arxiv_2106_09920
