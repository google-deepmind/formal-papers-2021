module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Michielan, Clara Stegehuis,
   "Cliques in geometric inhomogeneous random graph", arXiv:2106.01875,
   https://arxiv.org/abs/2106.01875, DOI: https://doi.org/10.1093/comnet/cnac002. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01875.Defs

/-!
# Cliques in Geometric Inhomogeneous Random Graphs: Exponent Optimization (`arxiv-2106.01875`)

This module formalizes the phase-transition degree-exponent threshold $\tau_k = 3 - 2 / k$ and the
complete solution of the localized clique scaling-exponent maximization problem $\max f(\alpha,
\beta)$ over $\alpha_i \ge 0$ and $\beta_i^{(h)} \le 0$ for `arXiv:2106.01875v3` (*Cliques in
geometric inhomogeneous random graphs*, R. Michielan, C. Stegehuis).

## Main declarations

* **Phase-transition threshold $\tau_k = 3 - 2 / k$**: `girgThresholdTau`, `girgThresholdTau_def`,
  `girgThresholdTau_three`, `girgThresholdTau_mem_Ioo`, `strictMonoOn_girgThresholdTau`,
  `girgNonGeom_iff_lt_girgThresholdTau`, `girgGeom_iff_girgThresholdTau_lt`,
  `girgNonGeom_of_lt_seven_thirds`.
* **Optimal scaling exponent**: `girgExponent_opt`.
* **Global upper bound and strict uniqueness of the maximizer**: `girgExponent_le_max`,
  `girgExponent_le_opt`, `girgExponent_lt_opt_of_ne`, `girgExponent_eq_opt_iff`,
  `thm_lowerbound_argmax`.

## Source correspondence

`main.tex` (`arXiv:2106.01875v3`):
- Phase-transition threshold $\tau_k = 3 - 2 / k$ and triangle threshold $7 / 3$ (lines 98, 285,
  335): `girgThresholdTau`, `girgThresholdTau_three`, `girgThresholdTau_mem_Ioo`,
  `strictMonoOn_girgThresholdTau`, `girgNonGeom_iff_lt_girgThresholdTau`,
  `girgGeom_iff_girgThresholdTau_lt`, `girgNonGeom_of_lt_seven_thirds`.
- ``, ``: `girgExponent_opt`.
- ``(ii) (maximizer formula), ``,
  ``: `girgExponent_le_max`, `girgExponent_le_opt`,
  `girgExponent_lt_opt_of_ne`, `girgExponent_eq_opt_iff`, `thm_lowerbound_argmax`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_01875

/-! ### 1. Phase-Transition Threshold $\tau_k = 3 - 2 / k$ -/

/-- Phase-transition power-law exponent threshold $\tau_k = 3 - 2 / k$ separating the
non-geometric ($\tau < \tau_k$) and geometric ($\tau > \tau_k$) $k$-clique regimes. -/
def girgThresholdTau (k : ℕ) : ℝ := 3 - 2 / (k : ℝ)

/-- Definitional unfolding of `girgThresholdTau`. -/
theorem girgThresholdTau_def (k : ℕ) : girgThresholdTau k = 3 - 2 / (k : ℝ) := by rfl

@[simp]
theorem girgThresholdTau_three : girgThresholdTau 3 = 7 / 3 := by
  rw [girgThresholdTau_def]; norm_num

/-- For every clique size $k \ge 3$, the phase-transition threshold $\tau_k$ lies strictly inside
the heavy-tailed interval $(2, 3)$. -/
theorem girgThresholdTau_mem_Ioo {k : ℕ} (hk : 3 ≤ k) : girgThresholdTau k ∈ Set.Ioo 2 3 := by
  rw [girgThresholdTau_def, Set.mem_Ioo]
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hdiv_pos : 0 < 2 / (k : ℝ) := div_pos (by norm_num) hk_pos
  have hdiv_lt : 2 / (k : ℝ) < 1 := (div_lt_one hk_pos).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- The phase-transition threshold $k \mapsto \tau_k$ is strictly increasing on
$\{k \mid 3 \le k\}$. -/
theorem strictMonoOn_girgThresholdTau : StrictMonoOn girgThresholdTau (Set.Ici 3) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  rw [girgThresholdTau_def, girgThresholdTau_def]
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : 2 / (b : ℝ) < 2 / (a : ℝ) :=
    div_lt_div_of_pos_left (by norm_num) ha_pos (Nat.cast_lt.mpr hab)
  linarith

/-- For $\tau < 3$ and $k \ge 1$, the non-geometric condition $k > 2 / (3 - \tau)$ is equivalent
to $\tau < \tau_k$. -/
theorem girgNonGeom_iff_lt_girgThresholdTau {τ : ℝ} {k : ℕ} (hτ₃ : τ < 3) (hk : 1 ≤ k) :
    (k : ℝ) > 2 / (3 - τ) ↔ τ < girgThresholdTau k := by
  have h3 : 0 < 3 - τ := sub_pos.mpr hτ₃
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [girgThresholdTau_def, gt_iff_lt, div_lt_iff₀ h3]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : 2 / (k : ℝ) < 3 - τ := (div_lt_iff₀ hk0).mpr (by linarith)
    linarith
  · have h' : 2 < (3 - τ) * (k : ℝ) := (div_lt_iff₀ hk0).mp (by linarith)
    linarith

/-- For $\tau < 3$ and $k \ge 1$, the geometric condition $k < 2 / (3 - \tau)$ is equivalent to
$\tau_k < \tau$. -/
theorem girgGeom_iff_girgThresholdTau_lt {τ : ℝ} {k : ℕ} (hτ₃ : τ < 3) (hk : 1 ≤ k) :
    (k : ℝ) < 2 / (3 - τ) ↔ girgThresholdTau k < τ := by
  have h3 : 0 < 3 - τ := sub_pos.mpr hτ₃
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [girgThresholdTau_def, lt_div_iff₀ h3]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : 3 - τ < 2 / (k : ℝ) := (lt_div_iff₀ hk0).mpr (by linarith)
    linarith
  · have h' : (3 - τ) * (k : ℝ) < 2 := (lt_div_iff₀ hk0).mp (by linarith)
    linarith

/-- When $\tau < 7 / 3$, every clique of size $k \ge 3$ lies in the non-geometric regime
$k > 2 / (3 - \tau)$. -/
theorem girgNonGeom_of_lt_seven_thirds {τ : ℝ} {k : ℕ} (hτ₃ : τ < 7 / 3) (hk : 3 ≤ k) :
    (k : ℝ) > 2 / (3 - τ) := by
  rw [girgNonGeom_iff_lt_girgThresholdTau (by linarith) (by omega)]
  have hmono : girgThresholdTau 3 ≤ girgThresholdTau k :=
    strictMonoOn_girgThresholdTau.monotoneOn (Set.mem_Ici.mpr le_rfl) hk hk
  rw [girgThresholdTau_three] at hmono
  linarith

/-! ### 2. Optimal Value of `girgExponent` -/

private lemma card_subtype_ne {k : ℕ} (iStar : Fin k) :
    Fintype.card {j : Fin k // j ≠ iStar} = k - 1 := by
  have heq : {j : Fin k // j ≠ iStar} ≃ {j : Fin k // j ∈ Finset.univ.erase iStar} :=
    Equiv.subtypeEquivRight fun j ↦ by simp
  rw [Fintype.card_congr heq, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ iStar), Finset.card_univ, Fintype.card_fin]

private lemma card_posFin_of_one_le {k : ℕ} (hk₁ : 1 ≤ k) :
    Fintype.card {i : Fin k // 0 < i.1} = k - 1 := by
  have heq : {i : Fin k // 0 < i.1} ≃ {j : Fin k // j ≠ ⟨0, hk₁⟩} :=
    Equiv.subtypeEquivRight fun j ↦ by simp [Fin.ext_iff]; omega
  rw [Fintype.card_congr heq, card_subtype_ne]

/-- Value of $f(\boldsymbol{\alpha}^*, \boldsymbol{\beta}^*)$ across all regimes for $d > 0$,
$\tau < 3$, and $k \ge 1$:
$f(\boldsymbol{\alpha}^*, \boldsymbol{\beta}^*) = \max(1, (3 - \tau) k / 2)$. -/
theorem girgExponent_opt {d : ℕ} (hd : 0 < d) {τ : ℝ} (hτ₃ : τ < 3) (γ : ℝ) {k : ℕ}
    (hk₁ : 1 ≤ k) :
    girgExponent d τ γ k (girgOptAlpha τ k) (girgOptBeta d τ k) =
      max 1 ((3 - τ) * (k : ℝ) / 2) := by
  have h3 : 0 < 3 - τ := sub_pos.mpr hτ₃
  rcases lt_trichotomy (k : ℝ) (2 / (3 - τ)) with hlt | heq | hgt
  · rw [girgExponent_opt_g hd γ hk₁ hlt]
    have hprod : (k : ℝ) * (3 - τ) < 2 := (lt_div_iff₀ h3).mp hlt
    exact (max_eq_left (by linarith)).symm
  · have hnot : ¬ ((k : ℝ) > 2 / (3 - τ)) := by linarith
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hmax : max 1 ((3 - τ) * (k : ℝ) / 2) = 1 := by
      have hrhs : (3 - τ) * (k : ℝ) / 2 = 1 := by rw [heq]; field_simp [h3.ne']
      rw [hrhs, max_self]
    rw [hmax, girgExponent_of_pos hd, girgOptAlpha_def, girgOptBeta_def, girgOptAlphaScalar_def,
      girgOptBetaScalar_def, ite_eq_right_iff.mpr (fun hp ↦ (hnot hp).elim),
      ite_eq_right_iff.mpr (fun hp ↦ (hnot hp).elim)]
    have hpair : ∀ p ∈ (girgOffDiagPairs k).attach, γ * min ((0 : ℝ) + 0 - 1 - (d : ℝ) *
        (if hp1 : 0 < p.1.1.1 then Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
          (fun _ : Fin d ↦ max (-(1 / (d : ℝ))) (-(1 / (d : ℝ))))
        else Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
          (fun _ : Fin d ↦ -(1 / (d : ℝ))))) 0 = 0 := by
      intro p _; simp_rw [max_self, Finset.sup'_const]
      have hval : (0 : ℝ) + 0 - 1 - (d : ℝ) * (-(1 / (d : ℝ))) = 0 := by field_simp [hd_ne]; ring
      split_ifs <;> rw [hval, min_self, mul_zero]
    rw [Finset.sum_eq_zero hpair]
    simp only [Finset.sum_const_zero, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, card_posFin_of_one_le hk₁, nsmul_eq_mul]
    rw [Nat.cast_sub hk₁, Nat.cast_one]; field_simp [hd_ne]; ring
  · rw [girgExponent_opt_ng hd γ hgt]
    have hprod : 2 < (k : ℝ) * (3 - τ) := (div_lt_iff₀ h3).mp hgt
    exact (max_eq_right (by linarith)).symm

/-! ### 3. Global Upper Bound and Strict Uniqueness of the Maximizer -/

private lemma eq_of_le_of_sum_eq {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hle : ∀ i ∈ s, f i ≤ g i) (hsum : ∑ i ∈ s, f i = ∑ i ∈ s, g i) : ∀ i ∈ s, f i = g i := by
  classical
  intro i hi; by_contra hne
  exact (Finset.sum_lt_sum hle ⟨i, hi, lt_of_le_of_ne (hle i hi) hne⟩).ne hsum

private lemma sup'_max_eq {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f g : ι → ℝ) :
    s.sup' hs (fun h ↦ max (f h) (g h)) = max (s.sup' hs f) (s.sup' hs g) :=
  le_antisymm
    (Finset.sup'_le hs _ fun _ hh ↦ max_le_max (Finset.le_sup' f hh) (Finset.le_sup' g hh))
    (max_le (Finset.sup'_le hs _ fun _ hh ↦
        (le_max_left _ _).trans (Finset.le_sup' (fun h' ↦ max (f h') (g h')) hh))
      (Finset.sup'_le hs _ fun _ hh ↦
        (le_max_right _ _).trans (Finset.le_sup' (fun h' ↦ max (f h') (g h')) hh)))

private lemma min_clamp_dist_eq {d : ℕ} (hd : 0 < d) {A : ℝ} (hA : 0 ≤ A) (M : ℝ) :
    min (A - 1 - (d : ℝ) * max M (-(1 / (d : ℝ)))) 0 = min (A - 1 - (d : ℝ) * M) 0 := by
  rcases le_or_gt (-(1 / (d : ℝ))) M with hle | hlt
  · rw [max_eq_left hle]
  · rw [max_eq_right hlt.le]
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have h1 : A - 1 - (d : ℝ) * (-(1 / (d : ℝ))) = A := by field_simp [hd_pos.ne']; ring
    have h2 : (d : ℝ) * M < -1 := by
      have hmul_lt := mul_lt_mul_of_pos_left hlt hd_pos
      have hmul : (d : ℝ) * (-(1 / (d : ℝ))) = -1 := by field_simp [hd_pos.ne']
      linarith
    rw [h1, min_eq_right hA, min_eq_right (by linarith)]

private def girgSupBeta {d k : ℕ} (hd : 0 < d) (β : {i : Fin k // 0 < i.1} → Fin d → ℝ)
    (i : {i : Fin k // 0 < i.1}) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) (fun h ↦ β i h)

private def girgClampBeta {d k : ℕ} (hd : 0 < d) (β : {i : Fin k // 0 < i.1} → Fin d → ℝ)
    (i : {i : Fin k // 0 < i.1}) : ℝ := max (girgSupBeta hd β i) (-(1 / (d : ℝ)))

private def girgExtBeta {d k : ℕ} (hd : 0 < d) (β : {i : Fin k // 0 < i.1} → Fin d → ℝ)
    (i : Fin k) : ℝ := if hi : 0 < i.1 then girgClampBeta hd β ⟨i, hi⟩ else -(1 / (d : ℝ))

private lemma girgClampBeta_lo {d k : ℕ} (hd : 0 < d) (β : {i : Fin k // 0 < i.1} → Fin d → ℝ)
    (i : {i : Fin k // 0 < i.1}) : -(1 / (d : ℝ)) ≤ girgClampBeta hd β i := le_max_right _ _

private lemma girgClampBeta_nonpos {d k : ℕ} (hd : 0 < d)
    {β : {i : Fin k // 0 < i.1} → Fin d → ℝ} (hβ : ∀ i h, β i h ≤ 0)
    (i : {i : Fin k // 0 < i.1}) : girgClampBeta hd β i ≤ 0 :=
  max_le (Finset.sup'_le _ _ fun h _ ↦ hβ i h)
    (neg_nonpos.mpr (div_nonneg zero_le_one (Nat.cast_nonneg d)))

private lemma girgExtBeta_of_pos {d k : ℕ} (hd : 0 < d) (β : {i : Fin k // 0 < i.1} → Fin d → ℝ)
    {i : Fin k} (hi : 0 < i.1) : girgExtBeta hd β i = girgClampBeta hd β ⟨i, hi⟩ := by
  dsimp only [girgExtBeta]; exact dite_eq_left_of_eq_true (eq_true hi)

private lemma girgExtBeta_of_not_pos {d k : ℕ} (hd : 0 < d)
    (β : {i : Fin k // 0 < i.1} → Fin d → ℝ) {i : Fin k} (hi : ¬ 0 < i.1) :
    girgExtBeta hd β i = -(1 / (d : ℝ)) := by
  dsimp only [girgExtBeta]; exact dite_eq_right_of_eq_false (eq_false hi)

private def girgPairExcess {d k : ℕ} (hd : 0 < d) (α : Fin k → ℝ)
    (β : {i : Fin k // 0 < i.1} → Fin d → ℝ) (p : Fin k × Fin k) : ℝ :=
  α p.1 + α p.2 - 1 - (d : ℝ) * max (girgExtBeta hd β p.1) (girgExtBeta hd β p.2)

private def girgClampedExp {d k : ℕ} (hd : 0 < d) (τ γ : ℝ) (α : Fin k → ℝ)
    (β : {i : Fin k // 0 < i.1} → Fin d → ℝ) : ℝ :=
  (k : ℝ) + (1 - τ) * (∑ i : Fin k, α i) +
    (∑ i : {i : Fin k // 0 < i.1}, (d : ℝ) * girgClampBeta hd β i) +
    ∑ p ∈ girgOffDiagPairs k, γ * min (girgPairExcess hd α β p) 0

private lemma girgExponent_le_girgClampedExp {d k : ℕ} (hd : 0 < d) (τ γ : ℝ) {α : Fin k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (β : {i : Fin k // 0 < i.1} → Fin d → ℝ) :
    girgExponent d τ γ k α β ≤ girgClampedExp hd τ γ α β ∧
      (girgExponent d τ γ k α β = girgClampedExp hd τ γ α β →
        ∀ i h, β i h = girgClampBeta hd β i) := by
  let hne_d : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  have hpair : ∀ p ∈ (girgOffDiagPairs k).attach,
      γ * min (α p.1.1 + α p.1.2 - 1 - (d : ℝ) *
        (if hp1 : 0 < p.1.1.1 then Finset.univ.sup' hne_d (fun h ↦ max (β ⟨p.1.1, hp1⟩ h)
            (β ⟨p.1.2, Nat.zero_lt_of_lt (mem_girgOffDiagPairs.mp p.2)⟩ h))
        else Finset.univ.sup' hne_d
          (fun h ↦ β ⟨p.1.2, Nat.zero_lt_of_lt (mem_girgOffDiagPairs.mp p.2)⟩ h))) 0 =
      γ * min (girgPairExcess hd α β p.1) 0 := by
    intro p _; congr 1
    set hp2 : 0 < p.1.2.1 := Nat.zero_lt_of_lt (mem_girgOffDiagPairs.mp p.2)
    have hA : 0 ≤ α p.1.1 + α p.1.2 := add_nonneg (hα p.1.1) (hα p.1.2)
    dsimp only [girgPairExcess]; split_ifs with hp1
    · rw [sup'_max_eq hne_d, girgExtBeta_of_pos hd β hp1, girgExtBeta_of_pos hd β hp2]
      have hmax_eq : max (girgClampBeta hd β ⟨p.1.1, hp1⟩) (girgClampBeta hd β ⟨p.1.2, hp2⟩) =
          max (max (girgSupBeta hd β ⟨p.1.1, hp1⟩) (girgSupBeta hd β ⟨p.1.2, hp2⟩))
            (-(1 / (d : ℝ))) := by
        dsimp only [girgClampBeta]; exact (max_max_max_comm _ _ _ _).trans (by rw [max_self])
      rw [hmax_eq, min_clamp_dist_eq hd hA]; rfl
    · rw [girgExtBeta_of_not_pos hd β hp1, girgExtBeta_of_pos hd β hp2,
        max_eq_right (girgClampBeta_lo hd β ⟨p.1.2, hp2⟩)]
      dsimp only [girgClampBeta]
      exact (min_clamp_dist_eq hd hA (girgSupBeta hd β ⟨p.1.2, hp2⟩)).symm
  have hexp : girgExponent d τ γ k α β =
      (k : ℝ) + (1 - τ) * (∑ i : Fin k, α i) + (∑ i : {i : Fin k // 0 < i.1}, ∑ h : Fin d, β i h) +
        ∑ p ∈ girgOffDiagPairs k, γ * min (girgPairExcess hd α β p) 0 := by
    rw [girgExponent_of_pos hd, Finset.sum_congr rfl hpair,
      Finset.sum_attach (girgOffDiagPairs k) (fun q ↦ γ * min (girgPairExcess hd α β q) 0)]
  have hterm_le : ∀ i : {i : Fin k // 0 < i.1},
      (∑ h : Fin d, β i h) ≤ (d : ℝ) * girgClampBeta hd β i := fun i ↦ by
    calc (∑ h : Fin d, β i h) ≤ ∑ _h : Fin d, girgClampBeta hd β i :=
          Finset.sum_le_sum fun h _ ↦
            (Finset.le_sup' (fun h' ↦ β i h') (Finset.mem_univ h)).trans (le_max_left _ _)
      _ = (d : ℝ) * girgClampBeta hd β i := by simp
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm_le i
  rw [hexp]; dsimp only [girgClampedExp]
  refine ⟨by linarith, fun heq i h ↦ ?_⟩
  have hsum_eq : (∑ i' : {i : Fin k // 0 < i.1}, ∑ h' : Fin d, β i' h') =
      ∑ i' : {i : Fin k // 0 < i.1}, (d : ℝ) * girgClampBeta hd β i' := by linarith
  have hi_eq : (∑ h' : Fin d, β i h') = ∑ _h' : Fin d, girgClampBeta hd β i := by
    simpa using eq_of_le_of_sum_eq (fun i' _ ↦ hterm_le i') hsum_eq i (Finset.mem_univ i)
  exact eq_of_le_of_sum_eq
    (fun h' _ ↦ (Finset.le_sup' (fun h'' ↦ β i h'') (Finset.mem_univ h')).trans (le_max_left _ _))
    hi_eq h (Finset.mem_univ h)

private def girgStarPair {k : ℕ} (iStar j : Fin k) : Fin k × Fin k :=
  if iStar < j then (iStar, j) else (j, iStar)

private lemma girgStarPair_mem {k : ℕ} {iStar j : Fin k} (hne : j ≠ iStar) :
    girgStarPair iStar j ∈ girgOffDiagPairs k := by
  rw [mem_girgOffDiagPairs]; dsimp only [girgStarPair]; split_ifs with hlt
  · exact hlt
  · exact lt_of_le_of_ne (not_lt.mp hlt) hne

private lemma injective_girgStarPair {k : ℕ} (iStar : Fin k) :
    Function.Injective (fun j : {j : Fin k // j ≠ iStar} ↦ girgStarPair iStar j.1) := by
  rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hEq; dsimp only [girgStarPair] at hEq
  split_ifs at hEq with h₁ h₂ h₂
  · exact Subtype.ext (Prod.mk.inj hEq).2
  · exact (hj₂ (Prod.mk.inj hEq).1.symm).elim
  · exact (hj₁ (Prod.mk.inj hEq).1).elim
  · exact Subtype.ext (Prod.mk.inj hEq).1

private lemma girgPairExcess_starPair {d k : ℕ} (hd : 0 < d) (α : Fin k → ℝ)
    (β : {i : Fin k // 0 < i.1} → Fin d → ℝ) (iStar j : Fin k) :
    girgPairExcess hd α β (girgStarPair iStar j) =
      α iStar + α j - 1 - (d : ℝ) * max (girgExtBeta hd β iStar) (girgExtBeta hd β j) := by
  dsimp only [girgPairExcess, girgStarPair]; split_ifs
  · rfl
  · rw [add_comm (α j) (α iStar), max_comm (girgExtBeta hd β j) (girgExtBeta hd β iStar)]

private def girgStarEquiv {k : ℕ} (hk₁ : 1 ≤ k) (iStar : Fin k) :
    {j : Fin k // j ≠ iStar} ≃ {i : Fin k // 0 < i.1} where
  toFun j := if hj0 : 0 < j.1.1 then ⟨j.1, hj0⟩ else ⟨iStar, by have := Fin.val_ne_of_ne j.2; omega⟩
  invFun i := if hi : i.1 = iStar then
      ⟨⟨0, hk₁⟩, fun h0 ↦ by have := congrArg Fin.val h0; subst hi; exact i.2.ne this⟩
    else ⟨i.1, hi⟩
  left_inv := fun ⟨j, hj⟩ ↦ by
    dsimp only; by_cases hj0 : 0 < j.1
    · rw [dite_eq_left_of_eq_true (eq_true hj0)]; dsimp only
      rw [dite_eq_right_of_eq_false (eq_false hj)]
    · rw [dite_eq_right_of_eq_false (eq_false hj0)]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true rfl)]; exact Subtype.ext (Fin.ext (by dsimp; omega))
  right_inv := fun ⟨i, hi⟩ ↦ by
    dsimp only; by_cases h1 : i = iStar
    · rw [dite_eq_left_of_eq_true (eq_true h1)]; dsimp only
      rw [dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl 0))]; exact Subtype.ext h1.symm
    · rw [dite_eq_right_of_eq_false (eq_false h1)]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hi)]

private lemma girgClampBeta_starEquiv_le_max {d k : ℕ} (hd : 0 < d) (hk₁ : 1 ≤ k)
    (β : {i : Fin k // 0 < i.1} → Fin d → ℝ) (iStar : Fin k) (j : {j : Fin k // j ≠ iStar}) :
    girgClampBeta hd β (girgStarEquiv hk₁ iStar j) ≤
      max (girgExtBeta hd β iStar) (girgExtBeta hd β j.1) := by
  by_cases hj0 : 0 < j.1.1
  · have hφ : girgStarEquiv hk₁ iStar j = ⟨j.1, hj0⟩ := by
      dsimp only [girgStarEquiv]; exact dite_eq_left_of_eq_true (eq_true hj0)
    rw [hφ, girgExtBeta_of_pos hd β hj0]; exact le_max_right _ _
  · have hi0 : 0 < iStar.1 := by have := Fin.val_ne_of_ne j.2; omega
    have hφ : girgStarEquiv hk₁ iStar j = ⟨iStar, hi0⟩ := by
      dsimp only [girgStarEquiv]; exact dite_eq_right_of_eq_false (eq_false hj0)
    rw [hφ, girgExtBeta_of_pos hd β hi0]; exact le_max_left _ _

private lemma sum_fin_eq_add_subtype_ne {k : ℕ} (iStar : Fin k) (f : Fin k → ℝ) :
    (∑ i : Fin k, f i) = f iStar + ∑ j : {j : Fin k // j ≠ iStar}, f j.1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ iStar),
    ← Finset.sum_coe_sort (Finset.univ.erase iStar) f]
  congr 1; exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun j ↦ by simp) _ _ fun _ ↦ rfl

private def girgStarMid {d k : ℕ} (hd : 0 < d) (τ : ℝ) (α : Fin k → ℝ)
    (β : {i : Fin k // 0 < i.1} → Fin d → ℝ) (iStar : Fin k) : ℝ :=
  (k : ℝ) + (1 - τ) * (∑ i : Fin k, α i) +
    (∑ i : {i : Fin k // 0 < i.1}, (d : ℝ) * girgClampBeta hd β i) +
    ∑ j : {j : Fin k // j ≠ iStar}, min (girgPairExcess hd α β (girgStarPair iStar j.1)) 0

private lemma girgClampedExp_le_girgStarMid {d k : ℕ} (hd : 0 < d) {τ γ : ℝ} (hγ : 1 < γ)
    (α : Fin k → ℝ) (β : {i : Fin k // 0 < i.1} → Fin d → ℝ) (iStar : Fin k) :
    girgClampedExp hd τ γ α β ≤ girgStarMid hd τ α β iStar ∧
      (girgClampedExp hd τ γ α β = girgStarMid hd τ α β iStar →
        ∀ p ∈ girgOffDiagPairs k, 0 ≤ girgPairExcess hd α β p) := by
  classical
  let S_star := Finset.univ.image (fun j : {j : Fin k // j ≠ iStar} ↦ girgStarPair iStar j.1)
  have hS_sub : S_star ⊆ girgOffDiagPairs k := fun p hp ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp; exact girgStarPair_mem j.2
  have hsplit : (∑ p ∈ girgOffDiagPairs k, γ * min (girgPairExcess hd α β p) 0) =
      (∑ p ∈ girgOffDiagPairs k \ S_star, γ * min (girgPairExcess hd α β p) 0) +
        ∑ j : {j : Fin k // j ≠ iStar},
          γ * min (girgPairExcess hd α β (girgStarPair iStar j.1)) 0 := by
    rw [← Finset.sum_sdiff hS_sub,
      Finset.sum_image (fun x _ y _ hxy ↦ injective_girgStarPair iStar hxy)]
  have hsdiff : ∀ p ∈ girgOffDiagPairs k \ S_star, γ * min (girgPairExcess hd α β p) 0 ≤ 0 :=
    fun p _ ↦ mul_nonpos_of_nonneg_of_nonpos (by linarith) (min_le_right _ 0)
  have hstar : ∀ j : {j : Fin k // j ≠ iStar},
      γ * min (girgPairExcess hd α β (girgStarPair iStar j.1)) 0 ≤
        min (girgPairExcess hd α β (girgStarPair iStar j.1)) 0 :=
    fun j ↦ by nlinarith [min_le_right (girgPairExcess hd α β (girgStarPair iStar j.1)) 0]
  have hsdiff_sum := Finset.sum_nonpos hsdiff
  have hstar_sum := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hstar j
  dsimp only [girgClampedExp, girgStarMid]; rw [hsplit]
  refine ⟨by linarith, fun heq p hp ↦ ?_⟩
  have hsdiff_eq : (∑ q ∈ girgOffDiagPairs k \ S_star,
      γ * min (girgPairExcess hd α β q) 0) = 0 := by linarith
  have hstar_eq : (∑ j : {j : Fin k // j ≠ iStar},
        γ * min (girgPairExcess hd α β (girgStarPair iStar j.1)) 0) =
      ∑ j : {j : Fin k // j ≠ iStar},
        min (girgPairExcess hd α β (girgStarPair iStar j.1)) 0 := by linarith
  by_cases hpS : p ∈ S_star
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hpS
    have hj := eq_of_le_of_sum_eq (fun j' _ ↦ hstar j') hstar_eq j (Finset.mem_univ j)
    have hmin0 : min (girgPairExcess hd α β (girgStarPair iStar j.1)) 0 = 0 := by nlinarith
    exact not_lt.mp fun hlt ↦ by rw [min_eq_left hlt.le] at hmin0; exact hlt.ne hmin0
  · have hp_sdiff : p ∈ girgOffDiagPairs k \ S_star := Finset.mem_sdiff.mpr ⟨hp, hpS⟩
    have hq := eq_of_le_of_sum_eq hsdiff (hsdiff_eq.trans Finset.sum_const_zero.symm) p hp_sdiff
    have hmin0 : min (girgPairExcess hd α β p) 0 = 0 := by nlinarith
    exact not_lt.mp fun hlt ↦ by rw [min_eq_left hlt.le] at hmin0; exact hlt.ne hmin0

private def girgStarUpper (τ : ℝ) {k : ℕ} (α : Fin k → ℝ) (iStar : Fin k) : ℝ :=
  (k : ℝ) + (1 - τ) * α iStar +
    ∑ j : {j : Fin k // j ≠ iStar}, ((1 - τ) * α j.1 + min (α iStar + α j.1 - 1) 0)

private lemma girgStarMid_le_girgStarUpper {d k : ℕ} (hd : 0 < d) (hk₁ : 1 ≤ k) (τ : ℝ)
    (α : Fin k → ℝ) {β : {i : Fin k // 0 < i.1} → Fin d → ℝ} (hβ : ∀ i h, β i h ≤ 0)
    (iStar : Fin k) :
    girgStarMid hd τ α β iStar ≤ girgStarUpper τ α iStar ∧
      (girgStarMid hd τ α β iStar = girgStarUpper τ α iStar →
        ∀ j : {j : Fin k // j ≠ iStar},
          min (α iStar + α j.1 - 1) ((d : ℝ) * girgClampBeta hd β (girgStarEquiv hk₁ iStar j)) =
            min (α iStar + α j.1 - 1) 0) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let φ := girgStarEquiv hk₁ iStar
  have hsum_b' : (∑ i : {i : Fin k // 0 < i.1}, (d : ℝ) * girgClampBeta hd β i) =
      ∑ j : {j : Fin k // j ≠ iStar}, (d : ℝ) * girgClampBeta hd β (φ j) :=
    (Fintype.sum_equiv φ (fun j ↦ (d : ℝ) * girgClampBeta hd β (φ j))
      (fun i ↦ (d : ℝ) * girgClampBeta hd β i) fun _ ↦ rfl).symm
  have hstep1 : ∀ j : {j : Fin k // j ≠ iStar},
      (d : ℝ) * girgClampBeta hd β (φ j) + min (girgPairExcess hd α β (girgStarPair iStar j.1)) 0 ≤
        min (α iStar + α j.1 - 1) ((d : ℝ) * girgClampBeta hd β (φ j)) := by
    intro j; rw [girgPairExcess_starPair]
    have hmul := mul_le_mul_of_nonneg_left (girgClampBeta_starEquiv_le_max hd hk₁ β iStar j)
      hd_pos.le
    rcases le_total
        (α iStar + α j.1 - 1 - (d : ℝ) * max (girgExtBeta hd β iStar) (girgExtBeta hd β j.1))
        0 with h1 | h1 <;>
      rcases le_total (α iStar + α j.1 - 1) ((d : ℝ) * girgClampBeta hd β (φ j)) with h2 | h2 <;>
      simp only [min_eq_left, min_eq_right, *] <;> linarith
  have hstep2 : ∀ j : {j : Fin k // j ≠ iStar},
      min (α iStar + α j.1 - 1) ((d : ℝ) * girgClampBeta hd β (φ j)) ≤
        min (α iStar + α j.1 - 1) 0 :=
    fun j ↦ min_le_min_left _
      (mul_nonpos_of_nonneg_of_nonpos hd_pos.le (girgClampBeta_nonpos hd hβ (φ j)))
  have hmid_eq : girgStarMid hd τ α β iStar =
      (k : ℝ) + (1 - τ) * α iStar + ∑ j : {j : Fin k // j ≠ iStar}, ((1 - τ) * α j.1 +
        ((d : ℝ) * girgClampBeta hd β (φ j) +
          min (girgPairExcess hd α β (girgStarPair iStar j.1)) 0)) := by
    dsimp only [girgStarMid]
    rw [sum_fin_eq_add_subtype_ne iStar α, hsum_b', mul_add, Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun (j : {j : Fin k // j ≠ iStar}) _ ↦
    add_le_add (le_refl ((1 - τ) * α j.1)) ((hstep1 j).trans (hstep2 j))
  rw [hmid_eq]; dsimp only [girgStarUpper]
  refine ⟨by linarith, fun heq j ↦ ?_⟩
  have hsum_eq : (∑ j' : {j : Fin k // j ≠ iStar}, ((1 - τ) * α j'.1 +
        ((d : ℝ) * girgClampBeta hd β (φ j') +
          min (girgPairExcess hd α β (girgStarPair iStar j'.1)) 0))) =
      ∑ j' : {j : Fin k // j ≠ iStar}, ((1 - τ) * α j'.1 + min (α iStar + α j'.1 - 1) 0) := by
    linarith
  have hj := eq_of_le_of_sum_eq
    (fun j' _ ↦ add_le_add le_rfl ((hstep1 j').trans (hstep2 j'))) hsum_eq j (Finset.mem_univ j)
  linarith [hstep1 j, hstep2 j]

private def girgEndpointUpper (τ : ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  (k : ℝ) + (k : ℝ) * (1 - τ) * a + ((k : ℝ) - 1) * min (2 * a - 1) 0

private lemma single_var_step {τ a t : ℝ} (hτ₂ : 2 < τ) (hat : a ≤ t) :
    (1 - τ) * t + min (a + t - 1) 0 ≤ (1 - τ) * a + min (2 * a - 1) 0 ∧
      ((1 - τ) * t + min (a + t - 1) 0 = (1 - τ) * a + min (2 * a - 1) 0 → t = a) := by
  have hmin : min (a + t - 1) 0 - min (2 * a - 1) 0 ≤ t - a := by
    rcases le_total (a + t - 1) 0 with h1 | h1 <;> rcases le_total (2 * a - 1) 0 with h2 | h2 <;>
      simp only [min_eq_left, min_eq_right, *] <;> linarith
  exact ⟨by nlinarith, fun _ ↦ by nlinarith⟩

private lemma girgStarUpper_le_girgEndpointUpper {τ : ℝ} (hτ₂ : 2 < τ) {k : ℕ} (hk₁ : 1 ≤ k)
    {α : Fin k → ℝ} {iStar : Fin k} (hiStar : ∀ m : Fin k, α iStar ≤ α m) :
    girgStarUpper τ α iStar ≤ girgEndpointUpper τ k (α iStar) ∧
      (girgStarUpper τ α iStar = girgEndpointUpper τ k (α iStar) →
        ∀ m : Fin k, α m = α iStar) := by
  have hend_eq : girgEndpointUpper τ k (α iStar) =
      (k : ℝ) + (1 - τ) * α iStar +
        ∑ _j : {j : Fin k // j ≠ iStar}, ((1 - τ) * α iStar + min (2 * α iStar - 1) 0) := by
    dsimp only [girgEndpointUpper]
    rw [Finset.sum_const, Finset.card_univ, card_subtype_ne iStar, nsmul_eq_mul,
      Nat.cast_sub hk₁, Nat.cast_one]; ring
  have hsum_le := Finset.sum_le_sum (s := Finset.univ)
    fun (j : {j : Fin k // j ≠ iStar}) _ ↦ (single_var_step hτ₂ (hiStar j.1)).1
  rw [hend_eq]; dsimp only [girgStarUpper]
  refine ⟨by linarith, fun heq m ↦ ?_⟩
  by_cases hm : m = iStar
  · subst hm; rfl
  · have hsum_eq : (∑ j : {j : Fin k // j ≠ iStar},
          ((1 - τ) * α j.1 + min (α iStar + α j.1 - 1) 0)) =
        ∑ _j : {j : Fin k // j ≠ iStar}, ((1 - τ) * α iStar + min (2 * α iStar - 1) 0) := by
      linarith
    have hj := eq_of_le_of_sum_eq
      (fun (j : {j : Fin k // j ≠ iStar}) _ ↦ (single_var_step hτ₂ (hiStar j.1)).1) hsum_eq
      ⟨m, hm⟩ (Finset.mem_univ _)
    exact (single_var_step hτ₂ (hiStar m)).2 hj

private lemma endpoint_bound {τ : ℝ} (hτ₂ : 2 < τ) (hτ₃ : τ < 3) {k : ℕ} (hk₂ : 2 ≤ k) {a : ℝ}
    (ha : 0 ≤ a) :
    girgEndpointUpper τ k a ≤ max 1 ((3 - τ) * (k : ℝ) / 2) ∧
      ((k : ℝ) ≠ 2 / (3 - τ) → girgEndpointUpper τ k a = max 1 ((3 - τ) * (k : ℝ) / 2) →
        a = girgOptAlphaScalar τ k) := by
  dsimp only [girgEndpointUpper]
  have h3 : 0 < 3 - τ := sub_pos.mpr hτ₃
  rcases le_or_gt a (1 / 2) with ha_le | ha_gt
  · rw [min_eq_left (by linarith)]
    have hconv : (k : ℝ) + (k : ℝ) * (1 - τ) * a + ((k : ℝ) - 1) * (2 * a - 1) =
        (1 - 2 * a) * 1 + (2 * a) * ((3 - τ) * (k : ℝ) / 2) := by ring
    refine ⟨by rw [hconv]; nlinarith [le_max_left 1 ((3 - τ) * (k : ℝ) / 2),
      le_max_right 1 ((3 - τ) * (k : ℝ) / 2)], fun hk_ne heq ↦ ?_⟩
    have haff : (k : ℝ) + (k : ℝ) * (1 - τ) * a + ((k : ℝ) - 1) * (2 * a - 1) =
        1 + ((3 - τ) * (k : ℝ) - 2) * a := by ring
    rw [haff] at heq; rw [girgOptAlphaScalar_def]
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · have hnot : ¬ ((k : ℝ) > 2 / (3 - τ)) := not_lt_of_gt hlt
      rw [ite_eq_right_iff.mpr (fun hp ↦ (hnot hp).elim)]
      have hprod : (k : ℝ) * (3 - τ) < 2 := (lt_div_iff₀ h3).mp hlt
      rw [max_eq_left (by linarith)] at heq; nlinarith
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hgt).elim)]
      have hprod : 2 < (k : ℝ) * (3 - τ) := (div_lt_iff₀ h3).mp hgt
      rw [max_eq_right (by linarith)] at heq; nlinarith
  · rw [min_eq_right (by linarith), mul_zero, add_zero]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul := mul_lt_mul_of_pos_left (mul_lt_mul_of_neg_left ha_gt (by linarith : 1 - τ < 0))
      hk_pos
    have hlt : (k : ℝ) + (k : ℝ) * (1 - τ) * a < max 1 ((3 - τ) * (k : ℝ) / 2) :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    exact ⟨hlt.le, fun _ heq ↦ (hlt.ne heq).elim⟩

private lemma girgExponent_le_and_eq_case_one {d : ℕ} (hd : 0 < d) {τ : ℝ} (γ : ℝ)
    (hτ₂ : 2 < τ) (hτ₃ : τ < 3) {α : Fin 1 → ℝ} (hα : ∀ i, 0 ≤ α i)
    (β : {i : Fin 1 // 0 < i.1} → Fin d → ℝ) :
    girgExponent d τ γ 1 α β ≤ max 1 ((3 - τ) * ((1 : ℕ) : ℝ) / 2) ∧
      (girgExponent d τ γ 1 α β = max 1 ((3 - τ) * ((1 : ℕ) : ℝ) / 2) →
        α = girgOptAlpha τ 1 ∧ β = girgOptBeta d τ 1) := by
  have _ : IsEmpty {i : Fin 1 // 0 < i.1} := ⟨fun i ↦ by have := i.1.2; have := i.2; omega⟩
  have hsum_α : (∑ i : Fin 1, α i) = α 0 := Fin.sum_univ_one α
  have hsum_β : (∑ i : {i : Fin 1 // 0 < i.1}, ∑ h : Fin d, β i h) = 0 := by simp
  have hsum_p : (∑ p ∈ (girgOffDiagPairs 1).attach,
      γ * min (α p.1.1 + α p.1.2 - 1 - (d : ℝ) *
        (if hp1 : 0 < p.1.1.1 then Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
            (fun h ↦ max (β ⟨p.1.1, hp1⟩ h)
              (β ⟨p.1.2, Nat.zero_lt_of_lt (mem_girgOffDiagPairs.mp p.2)⟩ h))
        else Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
          (fun h ↦ β ⟨p.1.2, Nat.zero_lt_of_lt (mem_girgOffDiagPairs.mp p.2)⟩ h))) 0) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by
      have := mem_girgOffDiagPairs.mp p.2; have := p.1.1.2; have := p.1.2.2; omega
  have hexp : girgExponent d τ γ 1 α β = 1 + (1 - τ) * α 0 := by
    rw [girgExponent_of_pos hd, hsum_α, hsum_β, hsum_p, Nat.cast_one, add_zero, add_zero]
  have hmax : max 1 ((3 - τ) * ((1 : ℕ) : ℝ) / 2) = 1 := by
    rw [Nat.cast_one]; exact max_eq_left (by linarith)
  rw [hexp, hmax]; have ha0 := hα 0
  refine ⟨by nlinarith, fun heq ↦ ?_⟩
  have hα0 : α 0 = 0 := by nlinarith
  have hnot : ¬ (((1 : ℕ) : ℝ) > 2 / (3 - τ)) := not_lt_of_gt <| by
    rw [Nat.cast_one, lt_div_iff₀ (sub_pos.mpr hτ₃)]; linarith
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ isEmptyElim i⟩
  rw [Subsingleton.elim i 0, hα0, girgOptAlpha_def]; dsimp only
  rw [girgOptAlphaScalar_def, ite_eq_right_iff.mpr (fun hp ↦ (hnot hp).elim)]

private lemma girgExponent_le_and_eq_of_two_le {d : ℕ} (hd : 0 < d) {τ γ : ℝ} (hτ₂ : 2 < τ)
    (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk₂ : 2 ≤ k) {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    {β : {i : Fin k // 0 < i.1} → Fin d → ℝ} (hβ : ∀ i h, β i h ≤ 0) :
    girgExponent d τ γ k α β ≤ max 1 ((3 - τ) * (k : ℝ) / 2) ∧
      ((k : ℝ) ≠ 2 / (3 - τ) →
        girgExponent d τ γ k α β = max 1 ((3 - τ) * (k : ℝ) / 2) →
          α = girgOptAlpha τ k ∧ β = girgOptBeta d τ k) := by
  have hk₁ : 1 ≤ k := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨iStar, _, hiStar_mem⟩ :=
    Finset.exists_min_image Finset.univ α ⟨⟨0, hk₁⟩, Finset.mem_univ _⟩
  have hiStar : ∀ m : Fin k, α iStar ≤ α m := fun m ↦ hiStar_mem m (Finset.mem_univ m)
  obtain ⟨hA1, hA2⟩ := girgExponent_le_girgClampedExp hd τ γ hα β
  obtain ⟨hB1, hB2⟩ := girgClampedExp_le_girgStarMid hd (τ := τ) hγ α β iStar
  obtain ⟨hC1, hC2⟩ := girgStarMid_le_girgStarUpper hd hk₁ τ α hβ iStar
  obtain ⟨hD1, hD2⟩ := girgStarUpper_le_girgEndpointUpper hτ₂ hk₁ hiStar
  obtain ⟨hE1, hE2⟩ := endpoint_bound hτ₂ hτ₃ hk₂ (hα iStar)
  refine ⟨hA1.trans (hB1.trans (hC1.trans (hD1.trans hE1))), fun hk_ne heq_max ↦ ?_⟩
  have ha_opt := hE2 hk_ne (by linarith)
  have hα_const := hD2 (by linarith)
  have hα_eq : α = girgOptAlpha τ k := funext fun m ↦ by
    rw [hα_const m, ha_opt, girgOptAlpha_def]
  have hβ_clamp := hA2 (by linarith)
  have hb'_opt : ∀ i : {i : Fin k // 0 < i.1}, girgClampBeta hd β i = girgOptBetaScalar d τ k := by
    rw [girgOptBetaScalar_def]
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · have hnot : ¬ ((k : ℝ) > 2 / (3 - τ)) := not_lt_of_gt hlt
      simp only [ite_eq_right_iff.mpr (fun hp ↦ (hnot hp).elim)]
      have hα_zero : ∀ m : Fin k, α m = 0 := fun m ↦ by
        rw [hα_const m, ha_opt, girgOptAlphaScalar_def,
          ite_eq_right_iff.mpr (fun hp ↦ (hnot hp).elim)]
      intro i
      have h0i := hB2 (by linarith) ((⟨0, hk₁⟩ : Fin k), i.1) (mem_girgOffDiagPairs.mpr i.2)
      dsimp only [girgPairExcess] at h0i
      rw [hα_zero ⟨0, hk₁⟩, hα_zero i.1, girgExtBeta_of_not_pos hd β (Nat.lt_irrefl 0),
        girgExtBeta_of_pos hd β i.2, max_eq_right (girgClampBeta_lo hd β i)] at h0i
      have hle : girgClampBeta hd β i ≤ -(1 / (d : ℝ)) := by
        have hdiv := (le_div_iff₀' hd_pos).mpr (by linarith : (d : ℝ) * girgClampBeta hd β i ≤ -1)
        linarith [show (-1 : ℝ) / (d : ℝ) = -(1 / (d : ℝ)) by ring]
      exact le_antisymm hle (girgClampBeta_lo hd β i)
    · simp only [ite_eq_left_iff.mpr (fun hn ↦ (hn hgt).elim)]
      have hα_half : ∀ m : Fin k, α m = 1 / 2 := fun m ↦ by
        rw [hα_const m, ha_opt, girgOptAlphaScalar_def,
          ite_eq_left_iff.mpr (fun hn ↦ (hn hgt).elim)]
      intro i; let φ := girgStarEquiv hk₁ iStar
      have hj := hC2 (by linarith) (φ.symm i)
      rw [hα_half iStar, hα_half (φ.symm i).1, show (1 / 2 : ℝ) + 1 / 2 - 1 = 0 by norm_num,
        min_self, min_eq_right
          (mul_nonpos_of_nonneg_of_nonpos hd_pos.le (girgClampBeta_nonpos hd hβ (φ (φ.symm i)))),
        φ.apply_symm_apply] at hj
      exact mul_left_cancel₀ hd_pos.ne' (hj.trans (mul_zero (d : ℝ)).symm)
  refine ⟨hα_eq, funext fun i ↦ funext fun h ↦ ?_⟩
  rw [hβ_clamp i h, hb'_opt i, girgOptBeta_def]

/-- Global upper bound on the localized clique scaling exponent: for $d > 0$, $\tau \in (2, 3)$,
$\gamma > 1$, $k \ge 1$, $\alpha_i \ge 0$, and $\beta_i^{(h)} \le 0$,
$f(\alpha, \beta) \le \max(1, (3 - \tau) k / 2)$. -/
theorem girgExponent_le_max {d : ℕ} (hd : 0 < d) {τ γ : ℝ} (hτ₂ : 2 < τ) (hτ₃ : τ < 3)
    (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k) {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    {β : {i : Fin k // 0 < i.1} → Fin d → ℝ} (hβ : ∀ i h, β i h ≤ 0) :
    girgExponent d τ γ k α β ≤ max 1 ((3 - τ) * (k : ℝ) / 2) := by
  rcases eq_or_lt_of_le hk₁ with rfl | hk_gt
  · exact (girgExponent_le_and_eq_case_one hd γ hτ₂ hτ₃ hα β).1
  · exact (girgExponent_le_and_eq_of_two_le hd hτ₂ hτ₃ hγ hk_gt hα hβ).1

/-- Optimality of $(\boldsymbol{\alpha}^*, \boldsymbol{\beta}^*)$: for $d > 0$, $\tau \in (2, 3)$,
$\gamma > 1$, $k \ge 1$, $\alpha_i \ge 0$, and $\beta_i^{(h)} \le 0$,
$f(\alpha, \beta) \le f(\boldsymbol{\alpha}^*, \boldsymbol{\beta}^*)$. -/
theorem girgExponent_le_opt {d : ℕ} (hd : 0 < d) {τ γ : ℝ} (hτ₂ : 2 < τ) (hτ₃ : τ < 3)
    (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k) {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    {β : {i : Fin k // 0 < i.1} → Fin d → ℝ} (hβ : ∀ i h, β i h ≤ 0) :
    girgExponent d τ γ k α β ≤
      girgExponent d τ γ k (girgOptAlpha τ k) (girgOptBeta d τ k) := by
  rw [girgExponent_opt hd hτ₃ γ hk₁]
  exact girgExponent_le_max hd hτ₂ hτ₃ hγ hk₁ hα hβ

/-- Strict uniqueness of the maximizer off the critical curve $k = 2 / (3 - \tau)$: any feasible
$(\alpha, \beta) \ne (\boldsymbol{\alpha}^*, \boldsymbol{\beta}^*)$ satisfies
$f(\alpha, \beta) < f(\boldsymbol{\alpha}^*, \boldsymbol{\beta}^*)$. -/
theorem girgExponent_lt_opt_of_ne {d : ℕ} (hd : 0 < d) {τ γ : ℝ} (hτ₂ : 2 < τ) (hτ₃ : τ < 3)
    (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k) (hk_ne : (k : ℝ) ≠ 2 / (3 - τ)) {α : Fin k → ℝ}
    (hα : ∀ i, 0 ≤ α i) {β : {i : Fin k // 0 < i.1} → Fin d → ℝ} (hβ : ∀ i h, β i h ≤ 0)
    (hne : α ≠ girgOptAlpha τ k ∨ β ≠ girgOptBeta d τ k) :
    girgExponent d τ γ k α β <
      girgExponent d τ γ k (girgOptAlpha τ k) (girgOptBeta d τ k) := by
  refine lt_of_le_of_ne (girgExponent_le_opt hd hτ₂ hτ₃ hγ hk₁ hα hβ) fun heq ↦ ?_
  rw [girgExponent_opt hd hτ₃ γ hk₁] at heq
  have hopt : α = girgOptAlpha τ k ∧ β = girgOptBeta d τ k := by
    rcases eq_or_lt_of_le hk₁ with rfl | hk_gt
    · exact (girgExponent_le_and_eq_case_one hd γ hτ₂ hτ₃ hα β).2 heq
    · exact (girgExponent_le_and_eq_of_two_le hd hτ₂ hτ₃ hγ hk_gt hα hβ).2 hk_ne heq
  exact hne.elim (fun h ↦ h hopt.1) (fun h ↦ h hopt.2)

/-- Off the critical curve $k = 2 / (3 - \tau)$, a feasible pair $(\alpha, \beta)$ attains the
optimal scaling exponent if and only if $(\alpha, \beta) = (\boldsymbol{\alpha}^*,
\boldsymbol{\beta}^*)$. -/
theorem girgExponent_eq_opt_iff {d : ℕ} (hd : 0 < d) {τ γ : ℝ} (hτ₂ : 2 < τ) (hτ₃ : τ < 3)
    (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k) (hk_ne : (k : ℝ) ≠ 2 / (3 - τ)) {α : Fin k → ℝ}
    (hα : ∀ i, 0 ≤ α i) {β : {i : Fin k // 0 < i.1} → Fin d → ℝ} (hβ : ∀ i h, β i h ≤ 0) :
    girgExponent d τ γ k α β =
        girgExponent d τ γ k (girgOptAlpha τ k) (girgOptBeta d τ k) ↔
      α = girgOptAlpha τ k ∧ β = girgOptBeta d τ k := by
  refine ⟨fun heq ↦ ?_, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
  by_contra hnot
  exact (girgExponent_lt_opt_of_ne hd hτ₂ hτ₃ hγ hk₁ hk_ne hα hβ (not_and_or.mp hnot)).ne heq

private lemma girgOptAlpha_nonneg (τ : ℝ) (k : ℕ) (i : Fin k) : 0 ≤ girgOptAlpha τ k i := by
  rw [girgOptAlpha_def, girgOptAlphaScalar_def]; split_ifs <;> norm_num

private lemma girgOptBeta_nonpos (d : ℕ) (τ : ℝ) (k : ℕ) (i : {i : Fin k // 0 < i.1})
    (h : Fin d) : girgOptBeta d τ k i h ≤ 0 := by
  rw [girgOptBeta_def, girgOptBetaScalar_def]; split_ifs
  · exact le_rfl
  · exact neg_nonpos.mpr (div_nonneg zero_le_one (Nat.cast_nonneg d))

/-- Characterization of the global maximizer of `girgExponent` over the feasible cone
$\{\alpha_i \ge 0,\; \beta_i^{(h)} \le 0\}$ off the critical curve $k = 2 / (3 - \tau)$: a feasible
pair $(\alpha, \beta)$ maximizes $f$ if and only if
$(\alpha, \beta) = (\boldsymbol{\alpha}^*, \boldsymbol{\beta}^*)$. -/
theorem thm_lowerbound_argmax {d : ℕ} (hd : 0 < d) {τ γ : ℝ} (hτ₂ : 2 < τ) (hτ₃ : τ < 3)
    (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k) (hk_ne : (k : ℝ) ≠ 2 / (3 - τ)) {α : Fin k → ℝ}
    (hα : ∀ i, 0 ≤ α i) {β : {i : Fin k // 0 < i.1} → Fin d → ℝ} (hβ : ∀ i h, β i h ≤ 0) :
    (∀ (α' : Fin k → ℝ) (β' : {i : Fin k // 0 < i.1} → Fin d → ℝ),
      (∀ i, 0 ≤ α' i) → (∀ i h, β' i h ≤ 0) →
        girgExponent d τ γ k α' β' ≤ girgExponent d τ γ k α β) ↔
      α = girgOptAlpha τ k ∧ β = girgOptBeta d τ k := by
  refine ⟨fun hmax ↦ ?_, fun ⟨h₁, h₂⟩ α' β' hα' hβ' ↦ ?_⟩
  · have hge := hmax (girgOptAlpha τ k) (girgOptBeta d τ k)
      (girgOptAlpha_nonneg τ k) (girgOptBeta_nonpos d τ k)
    have hle := girgExponent_le_opt hd hτ₂ hτ₃ hγ hk₁ hα hβ
    exact (girgExponent_eq_opt_iff hd hτ₂ hτ₃ hγ hk₁ hk_ne hα hβ).mp (le_antisymm hle hge)
  · rw [h₁, h₂]
    exact girgExponent_le_opt hd hτ₂ hτ₃ hγ hk₁ hα' hβ'

end Papers.arxiv_2106_01875

end

end
