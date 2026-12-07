module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiang Zhang, Kai Wan, Hua Sun, Mingyue Ji, and Giuseppe Caire, "A New Design of Cache-aided
Multiuser Private Information Retrieval with Uncoded Prefetching", arXiv:2102.01643 (v2),
https://arxiv.org/abs/2102.01643. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2102_01643.Converses
public import Papers.arxiv_2102_01643.LoadCurves
public import Papers.arxiv_2102_01643.MemorySharing

/-!
# Optimality Regimes and Order-Optimality Corollaries for Cache-Aided MuPIR

Formalization of the order-optimality and exact-optimality corollaries in Section III of Zhang,
Wan, Sun, Ji, and Caire (`arXiv:2102.01643v2`), proved under standard Lean axioms by combining
the lower convex envelope load curve `proposedLoadCurve`, achievability (`MemorySharing`), and
the first-principles information-theoretic converses (`Converses`):

- Order optimality within factors `2` and `8` across `M ∈ [0, 2]`.
- Exact optimality in the small-memory regime `0 ≤ M ≤ M_1` for `Ku ∈ {2, 3}` under uncoded
  prefetching, together with unconditional attainability on `uniformDemandPMF 2 Ku`.
- Exact optimality in the large-memory regime `M_{Ku - 1} ≤ M ≤ 2` for `Ku ≥ 2` under arbitrary
  prefetching, together with unconditional attainability on `uniformDemandPMF 2 Ku`.

## Main declarations

- `Papers.arxiv_2102_01643.cornerMemory_one_eq`,
  `Papers.arxiv_2102_01643.proposedLoadCurve_small_memory_eq`,
  `Papers.arxiv_2102_01643.corollary_small_memory_optimal`,
  `Papers.arxiv_2102_01643.small_memory_tight_on_uniformDemand`: small-memory closed form and
  exact optimality for `Ku ∈ {2, 3}` and `0 ≤ M ≤ M_1`.
- `Papers.arxiv_2102_01643.cornerMemory_last_large_eq`,
  `Papers.arxiv_2102_01643.proposedLoadCurve_large_memory_eq`,
  `Papers.arxiv_2102_01643.corollary_large_memory_optimal_general`,
  `Papers.arxiv_2102_01643.corollary_large_memory_optimal`,
  `Papers.arxiv_2102_01643.large_memory_tight_on_uniformDemand`: large-memory closed form and
  exact optimality for `Ku ≥ 2` and `M_{Ku - 1} ≤ M ≤ 2`.
- `Papers.arxiv_2102_01643.corollary_factor_two_optimal`,
  `Papers.arxiv_2102_01643.corollary_factor_eight_optimal`: multiplicative order optimality
  within factors `2` and `8` on `[0, 2]`.

## Source correspondence

Corresponds to `Uncoded_MuPIR_ISIT_arXIV_v1.tex` (`arXiv:2102.01643v2`), Section III:
- `` (order optimality): `corollary_factor_eight_optimal`,
  `corollary_factor_two_optimal`.
- ``: `cornerMemory_one_eq`,
  `proposedLoadCurve_small_memory_eq`, `corollary_small_memory_optimal`.
- ``: `cornerMemory_last_large_eq`,
  `proposedLoadCurve_large_memory_eq`, `corollary_large_memory_optimal`,
  `corollary_large_memory_optimal_general`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2102_01643

/-! ### 1. Small-Memory Regime (`Ku ∈ {2, 3}`, `0 ≤ M ≤ M_1`) -/

private lemma cast_sub_one {n : ℕ} (hn : 1 ≤ n) : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
  rw [Nat.cast_sub hn, Nat.cast_one]

private lemma choose_sub_one {n : ℕ} (hn : 1 ≤ n) : Nat.choose n (n - 1) = n := by
  rw [← Nat.choose_symm (by omega : n - 1 ≤ n), show n - (n - 1) = 1 by omega,
    Nat.choose_one_right]

private lemma cornerLoad_one_small_eq {Ku N : ℕ} (hKu : Ku = 2 ∨ Ku = 3) (hN : 2 ≤ N) :
    cornerLoad 2 Ku N 1 = 2 - (3 / 2 : ℝ) * cornerMemory 2 Ku N 1 := by
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rcases hKu with rfl | rfl
  · rw [cornerLoad_def, cornerMemory_def]
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.choose_one_right,
      show Nat.choose 2 2 = 1 by decide]
    push_cast; rw [cast_sub_one (by omega : 1 ≤ N)]
    have hden : 0 < 2 * ((N : ℝ) - 1) + 1 := by linarith
    have hden_ne := hden.ne'
    have hle : ((N : ℝ) + 1) / (2 * ((N : ℝ) - 1) + 1) ≤
        2 - (2 * ((N : ℝ) - 1)) / (2 * ((N : ℝ) - 1) + 1) := by
      rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hden]; linarith
    have hmin := min_eq_left hle; simp only [one_mul] at hmin ⊢; rw [hmin]; field_simp; ring
  · rw [cornerLoad_def, cornerMemory_def]
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.choose_one_right,
      show Nat.choose 3 2 = 3 by decide]
    push_cast; rw [cast_sub_one (by omega : 1 ≤ N)]
    have hden : 0 < 3 * ((N : ℝ) - 1) + 3 := by linarith
    have hden_ne := hden.ne'; have hN1_ne : ((N : ℝ) - 1 + 1) ≠ 0 := by linarith
    have hle : (3 * ((N : ℝ) + 1)) / (3 * ((N : ℝ) - 1) + 3) ≤
        2 - (2 * ((N : ℝ) - 1)) / (3 * ((N : ℝ) - 1) + 3) := by
      rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hden]; linarith
    rw [min_eq_left hle]; field_simp; ring

/-- Small-memory exact formula for `proposedLoadCurve`: for `K = 2`, `Ku ∈ {2, 3}`, `N ≥ 2`, and
`0 ≤ M ≤ M_1`, `proposedLoadCurve Ku N M = 2 - (3 / 2) * M`. -/
theorem proposedLoadCurve_small_memory_eq {Ku N : ℕ} (hKu : Ku = 2 ∨ Ku = 3) (hN : 2 ≤ N)
    {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M ≤ cornerMemory 2 Ku N 1) :
    proposedLoadCurve Ku N M = 2 - (3 / 2 : ℝ) * M := by
  have hKu2 : 2 ≤ Ku := by omega
  have hM1_pos : 0 < cornerMemory 2 Ku N 1 := cornerMemory_pos le_rfl hKu2 hN
  have hM1_lt2 : cornerMemory 2 Ku N 1 < 2 := cornerMemory_lt_two le_rfl hKu2 hN
  refine le_antisymm ?_ ?_
  · let lam : ℝ := M / cornerMemory 2 Ku N 1
    have hlam0 : 0 ≤ lam := div_nonneg hM0 hM1_pos.le
    have hlam1 : lam ≤ 1 := (div_le_one hM1_pos).mpr hM1
    have hcomb : (1 - lam) • (0 : ℝ) + lam • cornerMemory 2 Ku N 1 = M := by
      dsimp [lam]; simp only [mul_zero, zero_add]; exact div_mul_cancel₀ M hM1_pos.ne'
    have hconv := (proposedLoadCurve_convexOn Ku hN).2
      (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc 0 2)
      (⟨hM1_pos.le, hM1_lt2.le⟩ : cornerMemory 2 Ku N 1 ∈ Set.Icc 0 2)
      (sub_nonneg.mpr hlam1) hlam0 (sub_add_cancel 1 lam)
    rw [hcomb, proposedLoadCurve_zero Ku hN] at hconv
    have hcorner := proposedLoadCurve_corner_le (Ku := Ku) (N := N) (t := 1) hN
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rw [cornerLoad_one_small_eq hKu hN] at hcorner
    have hmul_c := mul_le_mul_of_nonneg_left hcorner hlam0
    have hlam_eq : lam * cornerMemory 2 Ku N 1 = M := div_mul_cancel₀ M hM1_pos.ne'
    simp only [smul_eq_mul] at hconv; linarith [show (1 - lam) * 2 +
      lam * (2 - (3 / 2 : ℝ) * cornerMemory 2 Ku N 1) = 2 - (3 / 2 : ℝ) * M by
        rw [← hlam_eq]; ring]
  · let g : ℝ → ℝ := fun m ↦ 2 - (3 / 2 : ℝ) * m
    have hconv_g : ConvexOn ℝ (Set.Icc (0 : ℝ) 2) g :=
      (convexOn_const (2 : ℝ) (convex_Icc 0 2)).sub
        ((concaveOn_id (convex_Icc 0 2)).smul (by norm_num))
    have hle_nodes : ∀ m ∈ proposedNodes Ku N, g m ≤ proposedNodeVal Ku N m := by
      intro m hm; rw [proposedNodes_def] at hm
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc] at hm
      rcases hm with rfl | rfl | ⟨t, ht, rfl⟩
      · dsimp [g]; rw [proposedNodeVal_zero]; norm_num
      · dsimp [g]; rw [proposedNodeVal_two]; norm_num
      · rw [proposedNodeVal_corner hN (Finset.mem_Icc.mpr ht)]
        rcases hKu with rfl | rfl
        · obtain rfl : t = 1 := by omega
          dsimp [g]; exact (cornerLoad_one_small_eq (Or.inl rfl) hN).ge
        · rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
          · dsimp [g]; exact (cornerLoad_one_small_eq (Or.inr rfl) hN).ge
          · dsimp [g]; have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            rw [cornerLoad_def, cornerMemory_def]
            simp only [show 3 - 1 = 2 by decide, show 2 - 1 = 1 by decide, Nat.choose_one_right,
              show Nat.choose 3 2 = 3 by decide, show Nat.choose 3 3 = 1 by decide]
            push_cast; rw [cast_sub_one (by omega : 1 ≤ N)]
            have hden : 0 < 3 * ((N : ℝ) - 1) + 1 := by linarith
            have hden_ne := hden.ne'
            have hle_b : ((N : ℝ) + 1) / (3 * ((N : ℝ) - 1) + 1) ≤
                2 - (4 * ((N : ℝ) - 1)) / (3 * ((N : ℝ) - 1) + 1) := by
              rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hden]; linarith
            have hnorm : min (1 * ((N : ℝ) + 1) / (3 * ((N : ℝ) - 1) + 1))
                (2 - 4 * ((N : ℝ) - 1) / (3 * ((N : ℝ) - 1) + 1)) =
                ((N : ℝ) + 1) / (3 * ((N : ℝ) - 1) + 1) := by
              convert min_eq_left hle_b using 2; ring
            rw [hnorm, le_div_iff₀ hden]
            linarith [show (2 - (3 / 2 : ℝ) * ((2 * 2 * ((N : ℝ) - 1)) /
              (3 * ((N : ℝ) - 1) + 1))) * (3 * ((N : ℝ) - 1) + 1) = 2 by field_simp; ring]
    exact le_proposedLoadCurve Ku hN hconv_g hle_nodes ⟨hM0, hM1.trans hM1_lt2.le⟩

/-- Closed-form expression for the first corner memory `M_1` (`t = 1`) at `K = 2`:
`M_1 = 2 * (N - 1) / (Ku * (N - 1) + Ku * (Ku - 1) / 2)`. -/
theorem cornerMemory_one_eq {Ku N : ℕ} (hKu : 2 ≤ Ku) (hN : 2 ≤ N) :
    cornerMemory 2 Ku N 1 =
      (2 * ((N : ℝ) - 1)) / ((Ku : ℝ) * ((N : ℝ) - 1) + (Ku : ℝ) * ((Ku : ℝ) - 1) / 2) := by
  have hc2 : (Nat.choose Ku 2 : ℝ) = (Ku : ℝ) * ((Ku : ℝ) - 1) / 2 := by
    have hcast : ((Ku * (Ku - 1) : ℕ) : ℝ) = ((Nat.choose Ku 2 * 2 : ℕ) : ℝ) := by
      rw [← Nat.div_mul_cancel (Nat.even_mul_pred_self Ku).two_dvd, Nat.choose_two_right Ku]
    push_cast at hcast; rw [cast_sub_one (by omega : 1 ≤ Ku)] at hcast; linarith
  rw [cornerMemory_def]; simp only [Nat.sub_self, Nat.choose_zero_right, Nat.choose_one_right]
  push_cast; rw [cast_sub_one (Nat.one_le_of_lt hN), hc2]

/-- Small-memory optimality: for `K = 2`, `N ≥ 2`, `Ku ∈ {2, 3}`, and `0 ≤ M ≤ M_1`,
`proposedLoadCurve Ku N M` is optimal among all uncoded-prefetching schemes. -/
theorem corollary_small_memory_optimal {Ku N : ℕ} (hKu : Ku = 2 ∨ Ku = 3) (hN : 2 ≤ N)
    {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M ≤ cornerMemory 2 Ku N 1)
    {demandPMF : PMF (Fin Ku → Fin 2)} (hsupp : ∀ θ, demandPMF θ ≠ 0)
    {R : ℝ} (hach : IsAchievableFor 2 Ku N demandPMF M R) :
    proposedLoadCurve Ku N M ≤ R := by
  rw [proposedLoadCurve_small_memory_eq hKu hN hM0 hM1]
  exact uncoded_small_memory_converse_of_isAchievableFor hKu hsupp hach

/-- Joint achievability and optimality of `proposedLoadCurve Ku N M` on the uniform demand
distribution in the small-memory regime `0 ≤ M ≤ M_1` (`Ku ∈ {2, 3}`, `N ≥ 2`). -/
theorem small_memory_tight_on_uniformDemand {Ku N : ℕ} (hKu : Ku = 2 ∨ Ku = 3) (hN : 2 ≤ N)
    {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M ≤ cornerMemory 2 Ku N 1) :
    IsAchievableFor 2 Ku N (uniformDemandPMF 2 Ku) M (proposedLoadCurve Ku N M) ∧
      ∀ R : ℝ, IsAchievableFor 2 Ku N (uniformDemandPMF 2 Ku) M R →
        proposedLoadCurve Ku N M ≤ R := by
  have hlt2 : cornerMemory 2 Ku N 1 < 2 := cornerMemory_lt_two le_rfl (by omega) hN
  exact ⟨theorem_1_achievableFor Ku hN uniformDemandPMF_apply_ne_zero ⟨hM0, hM1.trans hlt2.le⟩,
    fun _ hach ↦ corollary_small_memory_optimal hKu hN hM0 hM1 uniformDemandPMF_apply_ne_zero hach⟩

/-! ### 2. Large-Memory Regime (`Ku ≥ 2`, `M_{Ku - 1} ≤ M ≤ 2`) -/

/-- Closed-form expression for the last corner memory `M_{Ku - 1}` (`t = Ku - 1`) at `K = 2`:
`M_{Ku - 1} = 2 * (Ku - 1) * (N - 1) / (Ku * (N - 1) + 1)`. -/
theorem cornerMemory_last_large_eq {Ku N : ℕ} (hKu : 2 ≤ Ku) (hN : 2 ≤ N) :
    cornerMemory 2 Ku N (Ku - 1) =
      (2 * ((Ku : ℝ) - 1) * ((N : ℝ) - 1)) / ((Ku : ℝ) * ((N : ℝ) - 1) + 1) := by
  have hc3 : Nat.choose Ku (Ku - 1 + 1) = 1 := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ Ku), Nat.choose_self]
  rw [cornerMemory_def, choose_sub_one (by omega : 1 ≤ Ku - 1), choose_sub_one (by omega), hc3]
  push_cast; rw [cast_sub_one (by omega : 1 ≤ N), cast_sub_one (by omega : 1 ≤ Ku)]

private lemma cornerLoad_last_large_eq {Ku N : ℕ} (hKu : 2 ≤ Ku) (hN : 2 ≤ N) :
    cornerLoad 2 Ku N (Ku - 1) =
      (1 - cornerMemory 2 Ku N (Ku - 1) / 2) * (1 + 1 / (N : ℝ)) := by
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hKu_real : (2 : ℝ) ≤ (Ku : ℝ) := by exact_mod_cast hKu
  have hc3 : Nat.choose Ku (Ku - 1 + 1) = 1 := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ Ku), Nat.choose_self]
  rw [cornerLoad_def, choose_sub_one (by omega), hc3, cornerMemory_last_large_eq hKu hN]
  push_cast; rw [cast_sub_one (by omega : 1 ≤ N)]
  have hden : 0 < (Ku : ℝ) * ((N : ℝ) - 1) + 1 := by nlinarith
  have hle_b : ((N : ℝ) + 1) / ((Ku : ℝ) * ((N : ℝ) - 1) + 1) ≤
      2 - (2 * ((Ku : ℝ) - 1) * ((N : ℝ) - 1)) / ((Ku : ℝ) * ((N : ℝ) - 1) + 1) := by
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hden]; nlinarith
  have hmin := min_eq_left hle_b; simp only [one_mul] at hmin ⊢
  have hN_ne : (N : ℝ) ≠ 0 := by linarith
  have hden_ne := hden.ne'; rw [hmin]; field_simp; ring

/-- Large-memory exact formula for `proposedLoadCurve`: for `K = 2`, `Ku ≥ 2`, `N ≥ 2`, and
`M_{Ku - 1} ≤ M ≤ 2`, `proposedLoadCurve Ku N M = (1 - M / 2) * (1 + 1 / N)`. -/
theorem proposedLoadCurve_large_memory_eq {Ku N : ℕ} (hKu : 2 ≤ Ku) (hN : 2 ≤ N)
    {M : ℝ} (hM1 : cornerMemory 2 Ku N (Ku - 1) ≤ M) (hM2 : M ≤ 2) :
    proposedLoadCurve Ku N M = (1 - M / 2) * (1 + 1 / (N : ℝ)) := by
  have ht_pos : 1 ≤ Ku - 1 := by omega
  have ht_le : Ku - 1 + 1 ≤ Ku := by omega
  have hM1_pos : 0 < cornerMemory 2 Ku N (Ku - 1) := cornerMemory_pos ht_pos ht_le hN
  have hM1_lt2 : cornerMemory 2 Ku N (Ku - 1) < 2 := cornerMemory_lt_two ht_pos ht_le hN
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  refine le_antisymm ?_ ?_
  · let denom : ℝ := 2 - cornerMemory 2 Ku N (Ku - 1)
    have hdenom_pos : 0 < denom := by dsimp [denom]; linarith
    let lam : ℝ := (M - cornerMemory 2 Ku N (Ku - 1)) / denom
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hM1) hdenom_pos.le
    have hlam1 : lam ≤ 1 := by rw [div_le_one hdenom_pos]; dsimp [denom]; linarith
    have hcomb : (1 - lam) • cornerMemory 2 Ku N (Ku - 1) + lam • (2 : ℝ) = M := by
      dsimp [lam, denom]; field_simp; ring
    have hconv := (proposedLoadCurve_convexOn Ku hN).2
      (⟨hM1_pos.le, hM1_lt2.le⟩ : cornerMemory 2 Ku N (Ku - 1) ∈ Set.Icc 0 2)
      (⟨by norm_num, le_rfl⟩ : (2 : ℝ) ∈ Set.Icc 0 2)
      (sub_nonneg.mpr hlam1) hlam0 (sub_add_cancel 1 lam)
    rw [hcomb, proposedLoadCurve_two Ku hN] at hconv
    have hcorner := proposedLoadCurve_corner_le (Ku := Ku) (N := N) (t := Ku - 1) hN
      (Finset.mem_Icc.mpr ⟨ht_pos, le_rfl⟩)
    rw [cornerLoad_last_large_eq hKu hN] at hcorner
    have hmul_c := mul_le_mul_of_nonneg_left hcorner (sub_nonneg.mpr hlam1)
    have hM_eq : (1 - lam) * cornerMemory 2 Ku N (Ku - 1) + lam * 2 = M := by
      simpa [smul_eq_mul] using hcomb
    simp only [smul_eq_mul, mul_zero, add_zero] at hconv
    calc
      proposedLoadCurve Ku N M
        ≤ (1 - lam) * proposedLoadCurve Ku N (cornerMemory 2 Ku N (Ku - 1)) := hconv
      _ ≤ (1 - lam) * ((1 - cornerMemory 2 Ku N (Ku - 1) / 2) * (1 + 1 / (N : ℝ))) := hmul_c
      _ = (1 - ((1 - lam) * cornerMemory 2 Ku N (Ku - 1) + lam * 2) / 2) *
            (1 + 1 / (N : ℝ)) := by ring
      _ = (1 - M / 2) * (1 + 1 / (N : ℝ)) := by rw [hM_eq]
  · let g : ℝ → ℝ := fun m ↦ (1 - m / 2) * (1 + 1 / (N : ℝ))
    have hconv_g : ConvexOn ℝ (Set.Icc (0 : ℝ) 2) g := by
      refine ⟨convex_Icc 0 2, fun x _ y _ a b _ _ hab ↦ ?_⟩; dsimp [g, smul_eq_mul]
      have hlin : a * (1 - x / 2) + b * (1 - y / 2) = (a + b) - (a * x + b * y) / 2 := by ring
      rw [hab] at hlin; rw [show (1 - (a * x + b * y) / 2) * (1 + 1 / (N : ℝ)) =
        (a * (1 - x / 2) + b * (1 - y / 2)) * (1 + 1 / (N : ℝ)) by rw [hlin]]; ring_nf; rfl
    have hle_nodes : ∀ m ∈ proposedNodes Ku N, g m ≤ proposedNodeVal Ku N m := by
      intro m hm; rw [proposedNodes_def] at hm
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc] at hm
      rcases hm with rfl | rfl | ⟨t, ht, rfl⟩
      · dsimp [g]; rw [proposedNodeVal_zero]
        linarith [(div_le_one hN_pos).mpr (by linarith : (1 : ℝ) ≤ N)]
      · dsimp [g]; rw [proposedNodeVal_two]; norm_num
      · rw [proposedNodeVal_corner hN (Finset.mem_Icc.mpr ht), cornerLoad_def]
        refine le_min ?_ ?_
        · dsimp [g]; rw [cornerMemory_def]
          have hpascal : Nat.choose Ku t =
              Nat.choose (Ku - 1) (t - 1) + Nat.choose (Ku - 1) t := by
            rcases Ku with _ | Ku' <;> [omega; (rcases t with _ | t' <;>
              [omega; simp [Nat.choose_succ_succ]])]
          have hchoose_le : Nat.choose (Ku - 1) t ≤ Nat.choose Ku (t + 1) := by
            rcases Ku with _ | Ku'
            · omega
            · simp only [Nat.succ_sub_one, Nat.choose_succ_succ]; exact Nat.le_add_right _ _
          have hnum_le_nat :
              (Nat.choose Ku t - Nat.choose (Ku - 1) (t - 1)) * (N - 1) + Nat.choose Ku (t + 1) ≤
                Nat.choose Ku (t + 1) * N := by
            rw [show Nat.choose Ku t - Nat.choose (Ku - 1) (t - 1) =
              Nat.choose (Ku - 1) t by omega]
            calc
              Nat.choose (Ku - 1) t * (N - 1) + Nat.choose Ku (t + 1)
                ≤ Nat.choose Ku (t + 1) * (N - 1) + Nat.choose Ku (t + 1) := by gcongr
              _ = Nat.choose Ku (t + 1) * ((N - 1) + 1) := by ring
              _ = Nat.choose Ku (t + 1) * N := by rw [Nat.sub_add_cancel (by omega : 1 ≤ N)]
          have hnum_le :
              (((Nat.choose Ku t : ℝ) - (Nat.choose (Ku - 1) (t - 1) : ℝ)) * ((N : ℝ) - 1) +
                (Nat.choose Ku (t + 1) : ℝ)) ≤ (Nat.choose Ku (t + 1) : ℝ) * (N : ℝ) := by
            have h' : (((Nat.choose Ku t - Nat.choose (Ku - 1) (t - 1)) * (N - 1) +
                Nat.choose Ku (t + 1) : ℕ) : ℝ) ≤
                ((Nat.choose Ku (t + 1) * N : ℕ) : ℝ) := by exact_mod_cast hnum_le_nat
            push_cast at h'
            rwa [Nat.cast_sub (by omega : Nat.choose (Ku - 1) (t - 1) ≤ Nat.choose Ku t),
              cast_sub_one (by omega : 1 ≤ N)] at h'
          push_cast; rw [cast_sub_one (by omega : 1 ≤ N)]
          have hN_ne := hN_pos.ne'; have hN_sub_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
          have hchoose_pos : (0 : ℝ) < (Nat.choose Ku t : ℝ) := by
            exact_mod_cast Nat.choose_pos (by omega : t ≤ Ku)
          have hden : 0 < (Nat.choose Ku t : ℝ) * ((N : ℝ) - 1) + (Nat.choose Ku (1 + t) : ℝ) := by
            positivity
          have hden_ne := hden.ne'
          have hrewrite :
              (1 - (2 * (Nat.choose (Ku - 1) (t - 1) : ℝ) * ((N : ℝ) - 1)) /
                ((Nat.choose Ku t : ℝ) * ((N : ℝ) - 1) + (Nat.choose Ku (1 + t) : ℝ)) / 2) *
                (1 + 1 / (N : ℝ)) =
              (((Nat.choose Ku t : ℝ) - (Nat.choose (Ku - 1) (t - 1) : ℝ)) * ((N : ℝ) - 1) +
                (Nat.choose Ku (1 + t) : ℝ)) * ((N : ℝ) + 1) /
                (((Nat.choose Ku t : ℝ) * ((N : ℝ) - 1) + (Nat.choose Ku (1 + t) : ℝ)) *
                  (N : ℝ)) := by field_simp; ring
          simp only [Nat.add_comm 1 t] at hden hrewrite hnum_le ⊢
          rw [hrewrite, div_le_div_iff₀ (mul_pos hden hN_pos) hden]
          have hmul_pos : 0 < ((N : ℝ) + 1) *
              ((Nat.choose Ku t : ℝ) * ((N : ℝ) - 1) + (Nat.choose Ku (t + 1) : ℝ)) := by
            positivity
          nlinarith
        · dsimp [g]
          have hlt2 : cornerMemory 2 Ku N t < 2 := cornerMemory_lt_two ht.1 (by omega) hN
          have hfrac : 1 + 1 / (N : ℝ) ≤ 2 := by
            linarith [(div_le_one hN_pos).mpr (by linarith : (1 : ℝ) ≤ N)]
          nlinarith
    exact le_proposedLoadCurve Ku hN hconv_g hle_nodes ⟨hM1_pos.le.trans hM1, hM2⟩

/-- Large-memory optimality (general prefetching): for `K = 2`, `Ku ≥ 2`, `N ≥ 2`, and
`M_{Ku - 1} ≤ M ≤ 2`, `proposedLoadCurve Ku N M` is optimal among all schemes (coded or uncoded). -/
theorem corollary_large_memory_optimal_general {Ku N : ℕ} (hKu : 2 ≤ Ku) (hN : 2 ≤ N)
    {M : ℝ} (hM1 : cornerMemory 2 Ku N (Ku - 1) ≤ M) (hM2 : M ≤ 2)
    {demandPMF : PMF (Fin Ku → Fin 2)} (hsupp : ∀ θ, demandPMF θ ≠ 0)
    {R : ℝ} (hach : IsGeneralAchievableFor 2 Ku N demandPMF M R) :
    proposedLoadCurve Ku N M ≤ R := by
  rw [proposedLoadCurve_large_memory_eq hKu hN hM1 hM2]
  exact singleUser_converse_of_isGeneralAchievableFor (by omega) (by omega) hsupp hach

/-- Large-memory optimality: for `K = 2`, `Ku ≥ 2`, `N ≥ 2`, and `M_{Ku - 1} ≤ M ≤ 2`,
`proposedLoadCurve Ku N M` is optimal for every full-support demand distribution. -/
theorem corollary_large_memory_optimal {Ku N : ℕ} (hKu : 2 ≤ Ku) (hN : 2 ≤ N)
    {M : ℝ} (hM1 : cornerMemory 2 Ku N (Ku - 1) ≤ M) (hM2 : M ≤ 2)
    {demandPMF : PMF (Fin Ku → Fin 2)} (hsupp : ∀ θ, demandPMF θ ≠ 0)
    {R : ℝ} (hach : IsAchievableFor 2 Ku N demandPMF M R) :
    proposedLoadCurve Ku N M ≤ R :=
  corollary_large_memory_optimal_general hKu hN hM1 hM2 hsupp hach.isGeneralAchievableFor

/-- Joint achievability (under uncoded prefetching) and optimality (against arbitrary coded or
uncoded prefetching) of `proposedLoadCurve Ku N M` on the uniform demand distribution in the
large-memory regime `M_{Ku - 1} ≤ M ≤ 2` (`Ku ≥ 2`, `N ≥ 2`). -/
theorem large_memory_tight_on_uniformDemand {Ku N : ℕ} (hKu : 2 ≤ Ku) (hN : 2 ≤ N)
    {M : ℝ} (hM1 : cornerMemory 2 Ku N (Ku - 1) ≤ M) (hM2 : M ≤ 2) :
    IsAchievableFor 2 Ku N (uniformDemandPMF 2 Ku) M (proposedLoadCurve Ku N M) ∧
      ∀ R : ℝ, IsGeneralAchievableFor 2 Ku N (uniformDemandPMF 2 Ku) M R →
        proposedLoadCurve Ku N M ≤ R := by
  have hpos : 0 < cornerMemory 2 Ku N (Ku - 1) :=
    cornerMemory_pos (by omega) (by omega) hN
  exact ⟨theorem_1_achievableFor Ku hN uniformDemandPMF_apply_ne_zero ⟨hpos.le.trans hM1, hM2⟩,
    fun _ hach ↦
      corollary_large_memory_optimal_general hKu hN hM1 hM2 uniformDemandPMF_apply_ne_zero hach⟩

/-! ### 3. Multiplicative Order Optimality on `[0, 2]` -/

/-- Closure version of `corollary_factor_two_optimal` under `IsGeneralAchievableFor`. -/
theorem corollary_factor_two_optimal_of_isGeneralAchievableFor {Ku N : ℕ} (hKu : 2 ≤ Ku)
    (hN : 2 ≤ N) {M : ℝ} (hM : M ∈ Set.Icc (0 : ℝ) 2)
    {demandPMF : PMF (Fin Ku → Fin 2)} (hsupp : ∀ θ, demandPMF θ ≠ 0)
    {R : ℝ} (hach : IsGeneralAchievableFor 2 Ku N demandPMF M R) :
    proposedLoadCurve Ku N M ≤ 2 * R := by
  have hub := proposedLoadCurve_le_two_sub Ku hN hM
  have hlb := singleUser_converse_of_isGeneralAchievableFor (by omega) (by omega) hsupp hach
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1m : 0 ≤ 1 - M / 2 := by linarith [hM.2]
  have h1N : 1 ≤ 1 + 1 / (N : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
  nlinarith

/-- Sharp factor-2 order optimality: for `K = 2`, `Ku ≥ 2`, `N ≥ 2`, and `M ∈ [0, 2]`,
`proposedLoadCurve Ku N M` is within a multiplicative factor of `2` of the load of any decodable
and private scheme (even with coded prefetching). -/
theorem corollary_factor_two_optimal {Ku N : ℕ} (hKu : 2 ≤ Ku) (hN : 2 ≤ N)
    {M : ℝ} (hM : M ∈ Set.Icc (0 : ℝ) 2)
    (S : PrivateRetrievalScheme 2 Ku N) (hL : 0 < S.msgLen)
    (hmem : S.HasMemoryAtMost M) {demandPMF : PMF (Fin Ku → Fin 2)}
    (hsupp : ∀ θ, demandPMF θ ≠ 0) (hdec : S.IsDecodable demandPMF)
    (hpriv : S.IsPrivate demandPMF) :
    proposedLoadCurve Ku N M ≤ 2 * S.load demandPMF :=
  corollary_factor_two_optimal_of_isGeneralAchievableFor hKu hN hM hsupp
    (isGeneralAchievableFor_of_scheme S hL hmem hdec hpriv)

/-- Closure version of `corollary_factor_two_optimal` under `IsAchievableFor`. -/
theorem corollary_factor_two_optimal_of_isAchievableFor {Ku N : ℕ} (hKu : 2 ≤ Ku)
    (hN : 2 ≤ N) {M : ℝ} (hM : M ∈ Set.Icc (0 : ℝ) 2)
    {demandPMF : PMF (Fin Ku → Fin 2)} (hsupp : ∀ θ, demandPMF θ ≠ 0)
    {R : ℝ} (hach : IsAchievableFor 2 Ku N demandPMF M R) :
    proposedLoadCurve Ku N M ≤ 2 * R :=
  corollary_factor_two_optimal_of_isGeneralAchievableFor hKu hN hM hsupp hach.isGeneralAchievableFor

/-- Closure version of `corollary_factor_eight_optimal` under `IsGeneralAchievableFor`. -/
theorem corollary_factor_eight_optimal_of_isGeneralAchievableFor {Ku N : ℕ} (hKu : 2 ≤ Ku)
    (hN : 2 ≤ N) {M : ℝ} (hM : M ∈ Set.Icc (0 : ℝ) 2)
    {demandPMF : PMF (Fin Ku → Fin 2)} (hsupp : ∀ θ, demandPMF θ ≠ 0)
    {R : ℝ} (hach : IsGeneralAchievableFor 2 Ku N demandPMF M R) :
    proposedLoadCurve Ku N M ≤ 8 * R := by
  have h2 := corollary_factor_two_optimal_of_isGeneralAchievableFor hKu hN hM hsupp hach
  have hlb := singleUser_converse_of_isGeneralAchievableFor (by omega) (by omega) hsupp hach
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1m : 0 ≤ 1 - M / 2 := by linarith [hM.2]
  have h1N : 0 ≤ 1 + 1 / (N : ℝ) := by positivity
  nlinarith

/-- Factor-8 order optimality: for `K = 2`, `Ku ≥ 2`, `N ≥ 2`, and `M ∈ [0, 2]`,
`proposedLoadCurve Ku N M` is optimal within a multiplicative factor of `8` against any decodable
and private scheme (coded or uncoded). -/
theorem corollary_factor_eight_optimal {Ku N : ℕ} (hKu : 2 ≤ Ku) (hN : 2 ≤ N)
    {M : ℝ} (hM : M ∈ Set.Icc (0 : ℝ) 2)
    (S : PrivateRetrievalScheme 2 Ku N) (hL : 0 < S.msgLen)
    (hmem : S.HasMemoryAtMost M) {demandPMF : PMF (Fin Ku → Fin 2)}
    (hsupp : ∀ θ, demandPMF θ ≠ 0) (hdec : S.IsDecodable demandPMF)
    (hpriv : S.IsPrivate demandPMF) :
    proposedLoadCurve Ku N M ≤ 8 * S.load demandPMF :=
  corollary_factor_eight_optimal_of_isGeneralAchievableFor hKu hN hM hsupp
    (isGeneralAchievableFor_of_scheme S hL hmem hdec hpriv)

/-- Closure version of `corollary_factor_eight_optimal` under `IsAchievableFor`. -/
theorem corollary_factor_eight_optimal_of_isAchievableFor {Ku N : ℕ} (hKu : 2 ≤ Ku)
    (hN : 2 ≤ N) {M : ℝ} (hM : M ∈ Set.Icc (0 : ℝ) 2)
    {demandPMF : PMF (Fin Ku → Fin 2)} (hsupp : ∀ θ, demandPMF θ ≠ 0)
    {R : ℝ} (hach : IsAchievableFor 2 Ku N demandPMF M R) :
    proposedLoadCurve Ku N M ≤ 8 * R :=
  corollary_factor_eight_optimal_of_isGeneralAchievableFor
    hKu hN hM hsupp hach.isGeneralAchievableFor

/-- Unconditional non-degenerate joint-hypothesis witness at `(K, Ku, N) = (2, 3, 2)` and
`M = 1 / 3`: `proposedScheme 3 2 1` has `msgLen = 6 > 0`, uncoded prefetching, memory at most
`1 / 3`, and satisfies decodability, privacy, and optimal load `3 / 2` on `uniformDemandPMF 2 3`. -/
theorem nonvacuity_joint_scheme_witness :
    ∃ (S : PrivateRetrievalScheme 2 3 2) (demandPMF : PMF (Fin 3 → Fin 2)),
      0 < S.msgLen ∧
      S.IsUncodedPrefetching ∧
      S.HasMemoryAtMost (1 / 3) ∧
      (∀ θ, demandPMF θ ≠ 0) ∧
      S.IsDecodable demandPMF ∧
      S.IsPrivate demandPMF ∧
      S.load demandPMF = proposedLoadCurve 3 2 (1 / 3) := by
  have hN : 2 ≤ 2 := le_rfl
  have hKu : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3 := Or.inr rfl
  have hm1 : cornerMemory 2 3 2 1 = 1 / 3 := by rw [cornerMemory_def]; norm_num
  have hr1 : ((Nat.choose 3 (1 + 1) * (2 + 1) : ℕ) : ℝ) /
      ((Nat.choose 3 1 * (2 - 1) + Nat.choose 3 (1 + 1) : ℕ) : ℝ) = 3 / 2 := by
    push_cast; norm_num
  have hcurve : proposedLoadCurve 3 2 (1 / 3) = 3 / 2 := by
    rw [proposedLoadCurve_small_memory_eq hKu hN (by norm_num) hm1.ge]
    norm_num
  let S := proposedScheme 3 2 1 hN
  have hL : 0 < S.msgLen := by rw [proposedScheme_msgLen]; norm_num
  have hunc : S.IsUncodedPrefetching := proposedScheme_isUncodedPrefetching 3 2 1 hN
  have hmem : S.HasMemoryAtMost (1 / 3) := by
    simpa [hm1] using
      proposedScheme_hasMemoryAtMost (Ku := 3) (N := 2) (t := 1) hN le_rfl (by norm_num)
  have hdec : S.IsDecodable (uniformDemandPMF 2 3) :=
    proposedScheme_isDecodable hN (by norm_num) _
  have hpriv : S.IsPrivate (uniformDemandPMF 2 3) := proposedScheme_isPrivate hN _
  refine ⟨S, uniformDemandPMF 2 3, hL, hunc, hmem, uniformDemandPMF_apply_ne_zero,
    hdec, hpriv, ?_⟩
  have hle : S.load (uniformDemandPMF 2 3) ≤ 3 / 2 := by
    have h0 := proposedScheme_load_le (Ku := 3) (N := 2) (t := 1) hN (by norm_num)
      (uniformDemandPMF 2 3)
    linarith
  have hge : 3 / 2 ≤ S.load (uniformDemandPMF 2 3) := by
    have h0 := uncoded_small_memory_converse_bound hKu S hL hunc hmem
      uniformDemandPMF_apply_ne_zero hdec hpriv
    linarith
  linarith [hcurve]

end Papers.arxiv_2102_01643
