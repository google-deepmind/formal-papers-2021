module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiang Zhang, Kai Wan, Hua Sun, Mingyue Ji, and Giuseppe Caire, "A New Design of Cache-aided
Multiuser Private Information Retrieval with Uncoded Prefetching", arXiv:2102.01643 (v2),
https://arxiv.org/abs/2102.01643. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2102_01643.LoadCurves

/-!
# Comparison with the Product Design (Corollary 1)

Formalization of Corollary 1 (``) and Appendix A
(``) of Zhang, Wan, Sun, Ji, and Caire (`arXiv:2102.01643v2`),
proving `proposedLoadCurve Ku N M ≤ productDesignLoadCurve Ku N M` for all `Ku ≥ 2`, `N ≥ 2`,
and `M ∈ [0, 2]`.

## Main declarations

- `Papers.arxiv_2102_01643.productDesignLoadCurve_convexOn`,
  `Papers.arxiv_2102_01643.productDesignLoadCurve_le_node`,
  `Papers.arxiv_2102_01643.productDesignLoadCurve_zero`,
  `Papers.arxiv_2102_01643.productDesignLoadCurve_two`,
  `Papers.arxiv_2102_01643.productDesignLoadCurve_le_two_sub`: convexity, endpoint values,
  and affine upper bound `2 - M` for the product design load curve `R^{PD}(M)`.
- `Papers.arxiv_2102_01643.cornerMemory_le_productDesignMemory`: `M_t ≤ M_t^{PD}`.
- `Papers.arxiv_2102_01643.proposedLoadCurve_at_productDesignMemory_le`: bound on `R(M_s^{PD})`
  via convex combination of `(M_s, R_s)` and `(2, 0)`.
- `Papers.arxiv_2102_01643.proposedLoadCurve_le_productDesignLoadCurve`:
  `R(M) ≤ R^{PD}(M)` on `[0, 2]` (Corollary 1).
- `Papers.arxiv_2102_01643.appendixASecant`,
  `Papers.arxiv_2102_01643.appendixA_secant_discrepancy`: discrepancy witness showing the
  intermediate secant formula in Appendix A does not agree with `productDesignLoadCurve`.

## Source correspondence

Corresponds to `Uncoded_MuPIR_ISIT_arXIV_v1.tex` (`arXiv:2102.01643v2`):
- Section III (``),
  Appendix A (``, Eqs. (17)–(19)).

## Formalization Notes

In Appendix A (``, Eq. (19)), the intermediate secant formula
`\widehat{R}_t^{PD}(M)` (`appendixASecant`) has misprinted coefficients so it does not pass
through `(M_t^{PD}, R^{PD}(M_t^{PD}))` and `(M_{t+1}^{PD}, R^{PD}(M_{t+1}^{PD}))`, and the
unclipped formula is evaluated at `(M_t^{PD}, R_t^{PD})` even when `(M_1^{PD}, R_1^{PD})` lies
strictly above the lower convex envelope `R^{PD}(M)` (as at `(Ku, N, t) = (3, 2, 1)`, where
`R_1^{PD} = 4/3` while `R^{PD}(2/3) = 5/4` and `appendixASecant 3 2 1 (4/3) = -3/2`).
The Corollary 1 inequality `R(M) ≤ R^{PD}(M)` is unaffected and proved directly here by
convexity of `R(M)` between `(M_s, R_s)` and `(2, 0)`.
-/

public section

noncomputable section

open scoped BigOperators
open Set

namespace Papers.arxiv_2102_01643

/-! ### 1. Product Design Load Curve Properties -/

private lemma productDesignLoadPoint_nonneg {K Ku N t : ℕ} (ht : t ≤ Ku) :
    0 ≤ productDesignLoadPoint K Ku N t := by
  rw [productDesignLoadPoint_def]
  refine le_min (by positivity) ?_
  rw [productDesignMemory_def]
  rcases Nat.eq_zero_or_pos Ku with rfl | hKu_pos
  · simp
  · have hKuR : (0 : ℝ) < Ku := by exact_mod_cast hKu_pos
    rw [sub_nonneg, div_le_iff₀ hKuR]
    have hnat : t * K ≤ K * Ku := by
      calc t * K = K * t := Nat.mul_comm t K
        _ ≤ K * Ku := Nat.mul_le_mul_left K ht
    exact_mod_cast hnat

private lemma productDesignLoadPoint_Ku (K Ku N : ℕ) (hKu : 1 ≤ Ku) :
    productDesignLoadPoint K Ku N Ku = 0 := by
  rw [productDesignLoadPoint_def, productDesignMemory_def]
  have hKuR : (0 : ℝ) < Ku := by exact_mod_cast hKu
  have h1 : (((Ku - Ku : ℕ) : ℝ) / ((Ku + 1 : ℕ) : ℝ) * (1 + 1 / (N : ℝ))) = 0 := by
    simp
  have h2 : (K : ℝ) - ((Ku * K : ℕ) : ℝ) / (Ku : ℝ) = 0 := by
    push_cast
    field_simp
    ring
  rw [h1, h2, min_self]

/-- `productDesignLoadCurve Ku N` is convex on `[0, 2]`. -/
theorem productDesignLoadCurve_convexOn (Ku N : ℕ) (hKu : 1 ≤ Ku) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 2) (productDesignLoadCurve Ku N) := by
  rw [productDesignLoadCurve_def, ← convexHull_productDesignNodes_eq hKu]
  exact Convex.convexOn_convexEnvelopeOf (bddBelow_productDesignNodeVal Ku N)

/-- At every node `m ∈ productDesignNodes Ku`,
`productDesignLoadCurve Ku N m ≤ productDesignNodeVal Ku N m`. -/
theorem productDesignLoadCurve_le_node {Ku N : ℕ} {m : ℝ} (hm : m ∈ productDesignNodes Ku) :
    productDesignLoadCurve Ku N m ≤ productDesignNodeVal Ku N m := by
  rw [productDesignLoadCurve_def]
  exact Convex.convexEnvelopeOf_le_of_mem (bddBelow_productDesignNodeVal Ku N) hm

/-- At `M = 0`, `productDesignLoadCurve Ku N 0 = 2`. -/
theorem productDesignLoadCurve_zero (Ku N : ℕ) (hKu : 1 ≤ Ku) :
    productDesignLoadCurve Ku N 0 = 2 := by
  refine le_antisymm ((productDesignLoadCurve_le_node (zero_mem_productDesignNodes Ku)).trans_eq
    (productDesignNodeVal_zero Ku N)) ?_
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 2) (fun m : ℝ ↦ 2 - (Ku : ℝ) * m) :=
    (convexOn_const (2 : ℝ) (convex_Icc 0 2)).sub
      ((concaveOn_id (convex_Icc 0 2)).smul (by positivity))
  have hle : ∀ m ∈ productDesignNodes Ku, (2 : ℝ) - (Ku : ℝ) * m ≤ productDesignNodeVal Ku N m := by
    intro m hm
    rw [productDesignNodes_def] at hm
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc] at hm
    rcases hm with rfl | ⟨t, ht, rfl⟩
    · simp
    · rw [productDesignNodeVal_point hKu (Finset.mem_Icc.mpr ht)]
      have hr_nn : 0 ≤ productDesignLoadPoint 2 Ku N t := productDesignLoadPoint_nonneg ht.2
      have hKuR : (0 : ℝ) < Ku := by exact_mod_cast hKu
      have hkm : (2 : ℝ) ≤ (Ku : ℝ) * productDesignMemory 2 Ku t := by
        rw [productDesignMemory_def]
        push_cast
        rw [mul_div_cancel₀ _ hKuR.ne']
        have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht.1
        linarith
      linarith
  simpa using le_productDesignLoadCurve N hKu hconv hle ⟨le_rfl, by norm_num⟩

/-- At `M = 2`, `productDesignLoadCurve Ku N 2 = 0`. -/
theorem productDesignLoadCurve_two (Ku N : ℕ) (hKu : 1 ≤ Ku) :
    productDesignLoadCurve Ku N 2 = 0 := by
  have h2eq : productDesignMemory 2 Ku Ku = 2 := by
    rw [productDesignMemory_def]
    have hKuR : (0 : ℝ) < Ku := by exact_mod_cast hKu
    push_cast
    field_simp
  have hub : productDesignLoadCurve Ku N 2 ≤ 0 := by
    rw [← h2eq]
    refine (productDesignLoadCurve_le_node
      (productDesignMemory_mem_productDesignNodes (Finset.mem_Icc.mpr ⟨hKu, le_rfl⟩))).trans_eq ?_
    rw [productDesignNodeVal_point hKu (Finset.mem_Icc.mpr ⟨hKu, le_rfl⟩),
      productDesignLoadPoint_Ku 2 Ku N hKu]
  refine le_antisymm hub ?_
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 2) (fun _ : ℝ ↦ (0 : ℝ)) :=
    convexOn_const 0 (convex_Icc 0 2)
  have hle : ∀ m ∈ productDesignNodes Ku, (0 : ℝ) ≤ productDesignNodeVal Ku N m := by
    intro m hm
    rw [productDesignNodes_def] at hm
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc] at hm
    rcases hm with rfl | ⟨t, ht, rfl⟩
    · norm_num
    · rw [productDesignNodeVal_point hKu (Finset.mem_Icc.mpr ht)]
      exact productDesignLoadPoint_nonneg ht.2
  exact le_productDesignLoadCurve N hKu hconv hle ⟨by norm_num, le_rfl⟩

/-- `productDesignLoadCurve Ku N M ≤ 2 - M` for all `M ∈ [0, 2]`. -/
theorem productDesignLoadCurve_le_two_sub {Ku N : ℕ} (hKu : 1 ≤ Ku)
    {M : ℝ} (hM : M ∈ Set.Icc (0 : ℝ) 2) :
    productDesignLoadCurve Ku N M ≤ 2 - M := by
  have hcomb : (1 - M / 2) • (0 : ℝ) + (M / 2) • (2 : ℝ) = M := by simp
  have h1 : 0 ≤ 1 - M / 2 := by linarith [hM.2]
  have h2 : 0 ≤ M / 2 := by linarith [hM.1]
  have hsum : (1 - M / 2) + M / 2 = 1 := by ring
  have hc := (productDesignLoadCurve_convexOn Ku N hKu).2
    (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc 0 2)
    (⟨by norm_num, le_rfl⟩ : (2 : ℝ) ∈ Set.Icc 0 2) h1 h2 hsum
  rw [hcomb, productDesignLoadCurve_zero Ku N hKu, productDesignLoadCurve_two Ku N hKu] at hc
  simp only [smul_eq_mul, mul_zero, add_zero] at hc
  linarith

/-! ### 2. Comparison of Proposed Load Curve and Product Design (Corollary 1) -/

private lemma ku_mul_choose_pred {Ku t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ Ku) :
    Ku * Nat.choose (Ku - 1) (t - 1) = t * Nat.choose Ku t := by
  rcases Ku with _ | Ku'
  · omega
  · rcases t with _ | t'
    · omega
    · simp only [Nat.succ_sub_one]
      linarith [Nat.add_one_mul_choose_eq Ku' t']

/-- The proposed scheme's corner memory `M_t` does not exceed the product design corner memory
`M_t^{PD}` for `1 ≤ t ≤ Ku - 1`. -/
theorem cornerMemory_le_productDesignMemory {Ku N t : ℕ} (hKu : 2 ≤ Ku) (hN : 2 ≤ N)
    (ht1 : 1 ≤ t) (ht2 : t + 1 ≤ Ku) :
    cornerMemory 2 Ku N t ≤ productDesignMemory 2 Ku t := by
  rw [cornerMemory_def, productDesignMemory_def]
  have hden1 : (0 : ℝ) < ((Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1) : ℕ) : ℝ) := by
    exact_mod_cast cornerDenom_pos ht2 hN
  have hden2 : (0 : ℝ) < (Ku : ℝ) := by exact_mod_cast (by omega : 0 < Ku)
  rw [div_le_div_iff₀ hden1 hden2]
  have hchoose : Ku * Nat.choose (Ku - 1) (t - 1) = t * Nat.choose Ku t :=
    ku_mul_choose_pred ht1 (by omega)
  have hnat : (2 * Nat.choose (Ku - 1) (t - 1) * (N - 1)) * Ku ≤
      (t * 2) * (Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1)) := by
    calc
      (2 * Nat.choose (Ku - 1) (t - 1) * (N - 1)) * Ku
        = 2 * (Ku * Nat.choose (Ku - 1) (t - 1)) * (N - 1) := by ring
      _ = 2 * (t * Nat.choose Ku t) * (N - 1) := by rw [hchoose]
      _ = (t * 2) * (Nat.choose Ku t * (N - 1)) := by ring
      _ ≤ (t * 2) * (Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1)) :=
          Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  exact_mod_cast hnat

/-- At each intermediate product design memory `M_s^{PD}` (`1 ≤ s ≤ Ku - 1`), the proposed lower
convex envelope satisfies `R(M_s^{PD}) ≤ ((Ku - s) / (s + 1)) * (1 + 1 / N)`. -/
theorem proposedLoadCurve_at_productDesignMemory_le {Ku N s : ℕ} (hKu : 2 ≤ Ku) (hN : 2 ≤ N)
    (hs1 : 1 ≤ s) (hs2 : s + 1 ≤ Ku) :
    proposedLoadCurve Ku N (productDesignMemory 2 Ku s) ≤
      ((Ku - s : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ) * (1 + 1 / (N : ℝ)) := by
  set M_s : ℝ := cornerMemory 2 Ku N s
  set M_pd : ℝ := productDesignMemory 2 Ku s
  have hM_s_pos : 0 < M_s := cornerMemory_pos hs1 hs2 hN
  have hM_s_le : M_s ≤ M_pd := cornerMemory_le_productDesignMemory hKu hN hs1 hs2
  have hM_pd_lt : M_pd < 2 := by
    dsimp only [M_pd]
    rw [productDesignMemory_def]
    have hKuR : (0 : ℝ) < Ku := by exact_mod_cast (by omega : 0 < Ku)
    rw [div_lt_iff₀ hKuR]
    have hs_lt : (s : ℝ) < Ku := by exact_mod_cast (by omega : s < Ku)
    push_cast
    linarith
  have hM_s_lt : M_s < 2 := hM_s_le.trans_lt hM_pd_lt
  have h2Ms_pos : 0 < 2 - M_s := sub_pos.mpr hM_s_lt
  set lam : ℝ := (M_pd - M_s) / (2 - M_s)
  have hlam_nonneg : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hM_s_le) h2Ms_pos.le
  have h1lam_eq : 1 - lam = (2 - M_pd) / (2 - M_s) := by
    dsimp only [lam]
    field_simp
    ring
  have h1lam_nonneg : 0 ≤ 1 - lam := by
    rw [h1lam_eq]
    exact div_nonneg (sub_nonneg.mpr hM_pd_lt.le) h2Ms_pos.le
  have hsum : (1 - lam) + lam = 1 := by ring
  have hcomb : (1 - lam) • M_s + lam • (2 : ℝ) = M_pd := by
    dsimp only [lam]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hconv := (proposedLoadCurve_convexOn Ku hN).2
    (⟨hM_s_pos.le, hM_s_lt.le⟩ : M_s ∈ Set.Icc 0 2)
    (⟨by norm_num, le_rfl⟩ : (2 : ℝ) ∈ Set.Icc 0 2) h1lam_nonneg hlam_nonneg hsum
  rw [hcomb, proposedLoadCurve_two Ku hN, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hconv
  have hs_mem : s ∈ Finset.Icc 1 (Ku - 1) := Finset.mem_Icc.mpr ⟨hs1, by omega⟩
  have hcorner : proposedLoadCurve Ku N M_s ≤
      ((Nat.choose Ku (s + 1) * (N + 1) : ℕ) : ℝ) /
        ((Nat.choose Ku s * (N - 1) + Nat.choose Ku (s + 1) : ℕ) : ℝ) := by
    refine (proposedLoadCurve_corner_le hN hs_mem).trans ?_
    rw [cornerLoad_def]
    exact min_le_left _ _
  have hsecant :
      proposedLoadCurve Ku N M_pd ≤
        ((2 - M_pd) / (2 - M_s)) *
          (((Nat.choose Ku (s + 1) * (N + 1) : ℕ) : ℝ) /
            ((Nat.choose Ku s * (N - 1) + Nat.choose Ku (s + 1) : ℕ) : ℝ)) := by
    calc
      proposedLoadCurve Ku N M_pd ≤ (1 - lam) * proposedLoadCurve Ku N M_s := hconv
      _ = ((2 - M_pd) / (2 - M_s)) * proposedLoadCurve Ku N M_s := by rw [h1lam_eq]
      _ ≤ ((2 - M_pd) / (2 - M_s)) *
            (((Nat.choose Ku (s + 1) * (N + 1) : ℕ) : ℝ) /
              ((Nat.choose Ku s * (N - 1) + Nat.choose Ku (s + 1) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hcorner (by rw [← h1lam_eq]; exact h1lam_nonneg)
  have hchoose1_nat : Ku * Nat.choose (Ku - 1) (s - 1) = s * Nat.choose Ku s :=
    ku_mul_choose_pred hs1 (by omega)
  have hchoose2_nat : (s + 1) * Nat.choose Ku (s + 1) = (Ku - s) * Nat.choose Ku s := by
    simpa [Nat.mul_comm] using Nat.choose_succ_right_eq Ku s
  let a : ℝ := (Nat.choose Ku s : ℝ)
  let b : ℝ := (Nat.choose Ku (s + 1) : ℝ)
  let c : ℝ := (Nat.choose (Ku - 1) (s - 1) : ℝ)
  have ha_pos : 0 < a := by dsimp only [a]; exact_mod_cast Nat.choose_pos (by omega : s ≤ Ku)
  have hb_pos : 0 < b := by dsimp only [b]; exact_mod_cast Nat.choose_pos hs2
  have hKu_pos : (0 : ℝ) < Ku := by exact_mod_cast (by omega : 0 < Ku)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hchoose1 : (Ku : ℝ) * c = (s : ℝ) * a := by
    dsimp only [a, c]; exact_mod_cast hchoose1_nat
  have hchoose2 : ((s : ℝ) + 1) * b = ((Ku : ℝ) - (s : ℝ)) * a := by
    dsimp only [a, b]
    have h1 : ((s + 1 : ℕ) : ℝ) * (Nat.choose Ku (s + 1) : ℝ) =
        ((Ku - s : ℕ) : ℝ) * (Nat.choose Ku s : ℝ) := by exact_mod_cast hchoose2_nat
    rwa [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : s ≤ Ku)] at h1
  have hN_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hKu_sub_cast : ((Ku - s : ℕ) : ℝ) = (Ku : ℝ) - (s : ℝ) := by
    rw [Nat.cast_sub (by omega : s ≤ Ku)]
  have hden_lin_pos : 0 < ((s : ℝ) + 1) * ((N : ℝ) - 1) + (Ku : ℝ) := by positivity
  have h_ident :
      ((2 - M_pd) / (2 - M_s)) *
          (((Nat.choose Ku (s + 1) * (N + 1) : ℕ) : ℝ) /
            ((Nat.choose Ku s * (N - 1) + Nat.choose Ku (s + 1) : ℕ) : ℝ)) =
        (((Ku : ℝ) - (s : ℝ)) * ((N : ℝ) + 1)) /
          (((s : ℝ) + 1) * ((N : ℝ) - 1) + (Ku : ℝ)) := by
    have hD_pos : 0 < a * ((N : ℝ) - 1) + b := by positivity
    have hMs_eq : M_s = 2 * c * ((N : ℝ) - 1) / (a * ((N : ℝ) - 1) + b) := by
      dsimp only [M_s, a, b, c]
      rw [cornerMemory_def]
      push_cast
      rw [hN_cast]
    have hMpd_eq : M_pd = 2 * (s : ℝ) / (Ku : ℝ) := by
      dsimp only [M_pd]
      rw [productDesignMemory_def]
      push_cast
      ring
    have hfac :
        (Ku : ℝ) * (a * ((N : ℝ) - 1) + b - c * ((N : ℝ) - 1)) =
          (((s : ℝ) + 1) * ((N : ℝ) - 1) + (Ku : ℝ)) * b := by
      calc
        (Ku : ℝ) * (a * ((N : ℝ) - 1) + b - c * ((N : ℝ) - 1))
          = (Ku : ℝ) * a * ((N : ℝ) - 1) + (Ku : ℝ) * b - ((Ku : ℝ) * c) * ((N : ℝ) - 1) := by
              ring
        _ = (((Ku : ℝ) - (s : ℝ)) * a) * ((N : ℝ) - 1) + (Ku : ℝ) * b := by
              rw [hchoose1]; ring
        _ = (((s : ℝ) + 1) * b) * ((N : ℝ) - 1) + (Ku : ℝ) * b := by rw [← hchoose2]
        _ = (((s : ℝ) + 1) * ((N : ℝ) - 1) + (Ku : ℝ)) * b := by ring
    have hden1_pos : 0 < (Ku : ℝ) * (a * ((N : ℝ) - 1) + b - c * ((N : ℝ) - 1)) := by
      rw [hfac]; positivity
    have hlhs_eq :
        ((2 - 2 * (s : ℝ) / (Ku : ℝ)) /
            (2 - 2 * c * ((N : ℝ) - 1) / (a * ((N : ℝ) - 1) + b))) *
          (b * ((N : ℝ) + 1) / (a * ((N : ℝ) - 1) + b)) =
        (((Ku : ℝ) - (s : ℝ)) * b * ((N : ℝ) + 1)) /
          ((Ku : ℝ) * (a * ((N : ℝ) - 1) + b - c * ((N : ℝ) - 1))) := by
      have hsub_ne : (a * ((N : ℝ) - 1) + b - c * ((N : ℝ) - 1)) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hden1_pos; linarith
      field_simp [hKu_pos.ne', hD_pos.ne', hsub_ne]
    push_cast
    rw [hN_cast, hMs_eq, hMpd_eq]
    change ((2 - 2 * (s : ℝ) / (Ku : ℝ)) /
        (2 - 2 * c * ((N : ℝ) - 1) / (a * ((N : ℝ) - 1) + b))) *
        (b * ((N : ℝ) + 1) / (a * ((N : ℝ) - 1) + b)) =
      (((Ku : ℝ) - (s : ℝ)) * ((N : ℝ) + 1)) / (((s : ℝ) + 1) * ((N : ℝ) - 1) + (Ku : ℝ))
    rw [hlhs_eq, div_eq_div_iff hden1_pos.ne' hden_lin_pos.ne']
    calc
      ((Ku : ℝ) - (s : ℝ)) * b * ((N : ℝ) + 1) * (((s : ℝ) + 1) * ((N : ℝ) - 1) + (Ku : ℝ))
        = ((Ku : ℝ) - (s : ℝ)) * ((N : ℝ) + 1) *
            ((((s : ℝ) + 1) * ((N : ℝ) - 1) + (Ku : ℝ)) * b) := by ring
      _ = ((Ku : ℝ) - (s : ℝ)) * ((N : ℝ) + 1) *
            ((Ku : ℝ) * (a * ((N : ℝ) - 1) + b - c * ((N : ℝ) - 1))) := by rw [← hfac]
  refine (hsecant.trans_eq h_ident).trans ?_
  rw [hKu_sub_cast]
  have h_rhs :
      ((Ku : ℝ) - (s : ℝ)) / ((s : ℝ) + 1) * (1 + 1 / (N : ℝ)) =
        (((Ku : ℝ) - (s : ℝ)) * ((N : ℝ) + 1)) / (((s : ℝ) + 1) * (N : ℝ)) := by
    field_simp
  rw [Nat.cast_add, Nat.cast_one, h_rhs]
  have hden_cmp : ((s : ℝ) + 1) * (N : ℝ) ≤ ((s : ℝ) + 1) * ((N : ℝ) - 1) + (Ku : ℝ) := by
    have hs1_le : (s : ℝ) + 1 ≤ (Ku : ℝ) := by exact_mod_cast hs2
    linarith
  have hnum_nonneg : 0 ≤ ((Ku : ℝ) - (s : ℝ)) * ((N : ℝ) + 1) := by
    have hs_le : (s : ℝ) ≤ (Ku : ℝ) := by exact_mod_cast (by omega : s ≤ Ku)
    have h1 : 0 ≤ (Ku : ℝ) - (s : ℝ) := sub_nonneg.mpr hs_le
    positivity
  exact div_le_div_of_nonneg_left hnum_nonneg (by positivity) hden_cmp

/-- For `K = 2`, `Ku ≥ 2`, `N ≥ 2`, and all `M ∈ [0, 2]`, the proposed scheme's load curve is at
most the product design load curve: `R(M) ≤ R^{PD}(M)`. -/
theorem proposedLoadCurve_le_productDesignLoadCurve {Ku N : ℕ} (hKu : 2 ≤ Ku) (hN : 2 ≤ N)
    {M : ℝ} (hM : M ∈ Set.Icc (0 : ℝ) 2) :
    proposedLoadCurve Ku N M ≤ productDesignLoadCurve Ku N M := by
  refine le_productDesignLoadCurve N (by omega) (proposedLoadCurve_convexOn Ku hN) ?_ hM
  intro m hm
  rw [productDesignNodes_def] at hm
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc] at hm
  rcases hm with rfl | ⟨s, hs, rfl⟩
  · rw [proposedLoadCurve_zero Ku hN, productDesignNodeVal_zero]
  · rw [productDesignNodeVal_point (by omega) (Finset.mem_Icc.mpr hs)]
    rcases eq_or_lt_of_le hs.2 with hs_eq | hs_lt
    · have h2eq : productDesignMemory 2 Ku s = 2 := by
        rw [hs_eq, productDesignMemory_def]
        have hKuR : (0 : ℝ) < Ku := by exact_mod_cast (by omega : 0 < Ku)
        push_cast
        field_simp
      rw [h2eq, hs_eq, proposedLoadCurve_two Ku hN, productDesignLoadPoint_Ku 2 Ku N (by omega)]
    · rw [productDesignLoadPoint_def]
      refine le_min (proposedLoadCurve_at_productDesignMemory_le hKu hN hs.1 hs_lt) ?_
      exact proposedLoadCurve_le_two_sub Ku hN
        (productDesignNodes_subset_Icc (by omega)
          (productDesignMemory_mem_productDesignNodes (Finset.mem_Icc.mpr hs)))

/-! ### 3. Product-Design Intermediate Secant Formula Discrepancy -/

/-- Candidate affine secant expression
`(1 + 1 / N) / (t + 1) * (2 * Ku - t + 1 - Ku * (Ku + 1) / (2 * t) * M)`. -/
def appendixASecant (Ku N t : ℕ) (M : ℝ) : ℝ :=
  (1 + 1 / (N : ℝ)) / ((t : ℝ) + 1) *
    (2 * (Ku : ℝ) - (t : ℝ) + 1 - (Ku : ℝ) * ((Ku : ℝ) + 1) / ((t : ℝ) * 2) * M)

lemma appendixASecant_def (Ku N t : ℕ) (M : ℝ) :
    appendixASecant Ku N t M =
      (1 + 1 / (N : ℝ)) / ((t : ℝ) + 1) *
        (2 * (Ku : ℝ) - (t : ℝ) + 1 - (Ku : ℝ) * ((Ku : ℝ) + 1) / ((t : ℝ) * 2) * M) := (rfl)

/-- Discrepancy witness for `(Ku, N, t) = (3, 2, 1)`: `appendixASecant 3 2 1` evaluates to `3 / 2`
at `M_1^{PD} = 2 / 3` (whereas `R^{PD}(2/3) = 5 / 4` and `R_1^{PD} = 4 / 3`) and to `-3 / 2` at
`M_2^{PD} = 4 / 3` (whereas `R_2^{PD} = R^{PD}(4/3) = 1 / 2`). -/
theorem appendixA_secant_discrepancy :
    appendixASecant 3 2 1 (productDesignMemory 2 3 1) = 3 / 2 ∧
    productDesignLoadCurve 3 2 (productDesignMemory 2 3 1) = 5 / 4 ∧
    appendixASecant 3 2 1 (productDesignMemory 2 3 2) = -3 / 2 ∧
    productDesignLoadPoint 2 3 2 2 = 1 / 2 ∧
    productDesignLoadCurve 3 2 (productDesignMemory 2 3 2) = 1 / 2 ∧
    appendixASecant 3 2 1 (productDesignMemory 2 3 1) ≠
      productDesignLoadCurve 3 2 (productDesignMemory 2 3 1) ∧
    appendixASecant 3 2 1 (productDesignMemory 2 3 2) ≠
      productDesignLoadCurve 3 2 (productDesignMemory 2 3 2) := by
  have hm1 : productDesignMemory 2 3 1 = 2 / 3 := by
    rw [productDesignMemory_def]; norm_num
  have hm2 : productDesignMemory 2 3 2 = 4 / 3 := by
    rw [productDesignMemory_def]; norm_num
  have hp1 : productDesignLoadPoint 2 3 2 1 = 4 / 3 := by
    rw [productDesignLoadPoint_def, hm1]; norm_num
  have hp2 : productDesignLoadPoint 2 3 2 2 = 1 / 2 := by
    rw [productDesignLoadPoint_def, hm2]; norm_num
  have ha1 : appendixASecant 3 2 1 (productDesignMemory 2 3 1) = 3 / 2 := by
    rw [appendixASecant_def, hm1]; norm_num
  have ha2 : appendixASecant 3 2 1 (productDesignMemory 2 3 2) = -3 / 2 := by
    rw [appendixASecant_def, hm2]; norm_num
  have hcurve1 : productDesignLoadCurve 3 2 (productDesignMemory 2 3 1) = 5 / 4 := by
    have hub : productDesignLoadCurve 3 2 (2 / 3) ≤ 5 / 4 := by
      have hconv := (productDesignLoadCurve_convexOn 3 2 (by norm_num)).2
        (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc 0 2)
        (⟨by norm_num, by norm_num⟩ : (4 / 3 : ℝ) ∈ Set.Icc 0 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hcomb : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (4 / 3 : ℝ) = 2 / 3 := by norm_num
      have h43 : productDesignLoadCurve 3 2 (4 / 3) ≤ 1 / 2 := by
        rw [← hm2, ← hp2]
        have hmem2 : (2 : ℕ) ∈ Finset.Icc 1 3 := Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
        exact (productDesignLoadCurve_le_node
          (productDesignMemory_mem_productDesignNodes hmem2)).trans_eq
          (productDesignNodeVal_point (by norm_num) hmem2)
      rw [hcomb, productDesignLoadCurve_zero 3 2 (by norm_num)] at hconv
      simp only [smul_eq_mul] at hconv
      linarith
    have hlb : 5 / 4 ≤ productDesignLoadCurve 3 2 (2 / 3) := by
      have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 2) (fun m : ℝ ↦ 2 - (9 / 8 : ℝ) * m) :=
        (convexOn_const (2 : ℝ) (convex_Icc 0 2)).sub
          ((concaveOn_id (convex_Icc 0 2)).smul (by norm_num))
      have hle : ∀ m ∈ productDesignNodes 3,
          (2 : ℝ) - (9 / 8 : ℝ) * m ≤ productDesignNodeVal 3 2 m := by
        intro m hm
        rw [productDesignNodes_def] at hm
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc] at hm
        rcases hm with rfl | ⟨t, ht, rfl⟩
        · norm_num
        · rw [productDesignNodeVal_point (by norm_num) (Finset.mem_Icc.mpr ht)]
          have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 := by omega
          rcases ht_cases with rfl | rfl | rfl
          · rw [hm1, hp1]; norm_num
          · rw [hm2, hp2]; norm_num
          · have hm3 : productDesignMemory 2 3 3 = 2 := by
              rw [productDesignMemory_def]; norm_num
            rw [hm3, productDesignLoadPoint_Ku 2 3 2 (by norm_num)]
            norm_num
      have hmin := le_productDesignLoadCurve 2 (by norm_num) hconv hle
        (⟨by norm_num, by norm_num⟩ : (2 / 3 : ℝ) ∈ Set.Icc 0 2)
      linarith
    rw [hm1]
    linarith
  have hcurve2 : productDesignLoadCurve 3 2 (productDesignMemory 2 3 2) = 1 / 2 := by
    have hub : productDesignLoadCurve 3 2 (4 / 3) ≤ 1 / 2 := by
      rw [← hm2, ← hp2]
      have hmem2 : (2 : ℕ) ∈ Finset.Icc 1 3 := Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
      exact (productDesignLoadCurve_le_node
        (productDesignMemory_mem_productDesignNodes hmem2)).trans_eq
        (productDesignNodeVal_point (by norm_num) hmem2)
    have hlb : 1 / 2 ≤ productDesignLoadCurve 3 2 (4 / 3) := by
      have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 2) (fun m : ℝ ↦ 3 / 2 - (3 / 4 : ℝ) * m) :=
        (convexOn_const (3 / 2 : ℝ) (convex_Icc 0 2)).sub
          ((concaveOn_id (convex_Icc 0 2)).smul (by norm_num))
      have hle : ∀ m ∈ productDesignNodes 3,
          (3 / 2 : ℝ) - (3 / 4 : ℝ) * m ≤ productDesignNodeVal 3 2 m := by
        intro m hm
        rw [productDesignNodes_def] at hm
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc] at hm
        rcases hm with rfl | ⟨t, ht, rfl⟩
        · norm_num
        · rw [productDesignNodeVal_point (by norm_num) (Finset.mem_Icc.mpr ht)]
          have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 := by omega
          rcases ht_cases with rfl | rfl | rfl
          · rw [hm1, hp1]; norm_num
          · rw [hm2, hp2]; norm_num
          · have hm3 : productDesignMemory 2 3 3 = 2 := by
              rw [productDesignMemory_def]; norm_num
            rw [hm3, productDesignLoadPoint_Ku 2 3 2 (by norm_num)]
            norm_num
      have hmin := le_productDesignLoadCurve 2 (by norm_num) hconv hle
        (⟨by norm_num, by norm_num⟩ : (4 / 3 : ℝ) ∈ Set.Icc 0 2)
      linarith
    rw [hm2]
    linarith
  refine ⟨ha1, hcurve1, ha2, hp2, hcurve2, ?_, ?_⟩
  · rw [ha1, hcurve1]; norm_num
  · rw [ha2, hcurve2]; norm_num

end Papers.arxiv_2102_01643
