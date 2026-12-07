module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiang Zhang, Kai Wan, Hua Sun, Mingyue Ji, and Giuseppe Caire, "A New Design of Cache-aided
Multiuser Private Information Retrieval with Uncoded Prefetching", arXiv:2102.01643 (v2),
https://arxiv.org/abs/2102.01643. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.Convex.NonconvexEnvelope

/-!
# Memory-Load Corner Points and Lower Convex Envelope Curves

Formalization of the memory-load corner pairs `(M_t, R_t)` and lower convex envelope curve
`R(M)` from Theorem 1 (``), as well as the product design corner pairs
`(M_t^{PD}, R_t^{PD})` and lower convex envelope curve `R^{PD}(M)` from Appendix A
(``), of Zhang, Wan, Sun, Ji, and Caire (`arXiv:2102.01643v2`).

## Main declarations

- `Papers.arxiv_2102_01643.cornerMemory`, `Papers.arxiv_2102_01643.cornerLoad`:
  explicit formulas for `M_t` and `R_t`.
- `Papers.arxiv_2102_01643.proposedNodes`, `Papers.arxiv_2102_01643.proposedNodeVal`,
  `Papers.arxiv_2102_01643.proposedLoadCurve`: lower convex envelope `R(M)` on `[0, 2]`,
  convexity, endpoint values, affine upper bound `2 - M`, and 2-point Carathéodory attainment.
- `Papers.arxiv_2102_01643.productDesignMemory`,
  `Papers.arxiv_2102_01643.productDesignLoadPoint`,
  `Papers.arxiv_2102_01643.productDesignNodes`,
  `Papers.arxiv_2102_01643.productDesignNodeVal`,
  `Papers.arxiv_2102_01643.productDesignLoadCurve`: product design memory-load curve
  `R^{PD}(M)` on `[0, 2]`.

## Source correspondence

Corresponds to `Uncoded_MuPIR_ISIT_arXIV_v1.tex` (`arXiv:2102.01643v2`):
- Section III (``, Eqs. (4a)–(4b), ``,
  ``): `cornerMemory`, `cornerLoad`, `proposedLoadCurve`.
- Appendix A (``, Eq. (17)): `productDesignMemory`, `productDesignLoadPoint`,
  `productDesignLoadCurve`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open scoped BigOperators
open Set

namespace Papers.arxiv_2102_01643

/-! ### 1. Proposed Scheme Corner Points and Lower Convex Envelope -/

/-- Corner memory `M_t = K * C(Ku - 1, t - 1) * (N - 1) / (C(Ku, t) * (N - 1) + C(Ku, t + 1))`
for parameter `t ∈ {1, ..., Ku - 1}`. -/
def cornerMemory (K Ku N t : ℕ) : ℝ :=
  ((K * Nat.choose (Ku - 1) (t - 1) * (N - 1) : ℕ) : ℝ) /
    ((Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1) : ℕ) : ℝ)

lemma cornerMemory_def (K Ku N t : ℕ) :
    cornerMemory K Ku N t =
      ((K * Nat.choose (Ku - 1) (t - 1) * (N - 1) : ℕ) : ℝ) /
        ((Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1) : ℕ) : ℝ) := (rfl)

/-- Corner load `R_t = min(C(Ku, t + 1) * (N + 1) / (C(Ku, t) * (N - 1) + C(Ku, t + 1)), K - M_t)`
for parameter `t ∈ {1, ..., Ku - 1}`. -/
def cornerLoad (K Ku N t : ℕ) : ℝ :=
  min
    (((Nat.choose Ku (t + 1) * (N + 1) : ℕ) : ℝ) /
      ((Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1) : ℕ) : ℝ))
    ((K : ℝ) - cornerMemory K Ku N t)

lemma cornerLoad_def (K Ku N t : ℕ) :
    cornerLoad K Ku N t =
      min
        (((Nat.choose Ku (t + 1) * (N + 1) : ℕ) : ℝ) /
          ((Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1) : ℕ) : ℝ))
        ((K : ℝ) - cornerMemory K Ku N t) := (rfl)

/-- Denominator `L_t = C(Ku, t) * (N - 1) + C(Ku, t + 1)` is strictly positive for `t + 1 ≤ Ku`
and `2 ≤ N`. -/
lemma cornerDenom_pos {Ku N t : ℕ} (ht2 : t + 1 ≤ Ku) (hN : 2 ≤ N) :
    0 < Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1) := by
  have h1 : 0 < Nat.choose Ku t := Nat.choose_pos (by omega)
  have h2 : 0 < N - 1 := by omega
  positivity

/-- For `K = 2`, `Ku ≥ 2`, `N ≥ 2`, and `1 ≤ t ≤ Ku - 1`, `0 < cornerMemory 2 Ku N t`. -/
theorem cornerMemory_pos {Ku N t : ℕ} (ht1 : 1 ≤ t) (ht2 : t + 1 ≤ Ku) (hN : 2 ≤ N) :
    0 < cornerMemory 2 Ku N t := by
  rw [cornerMemory_def]
  have hnum : 0 < 2 * Nat.choose (Ku - 1) (t - 1) * (N - 1) := by
    have hc : 0 < Nat.choose (Ku - 1) (t - 1) := Nat.choose_pos (by omega)
    have hN1 : 0 < N - 1 := by omega
    positivity
  have hden : 0 < Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1) :=
    cornerDenom_pos ht2 hN
  exact div_pos (by exact_mod_cast hnum) (by exact_mod_cast hden)

/-- For `K = 2`, `Ku ≥ 2`, `N ≥ 2`, and `1 ≤ t ≤ Ku - 1`, `cornerMemory 2 Ku N t < 2`. -/
theorem cornerMemory_lt_two {Ku N t : ℕ} (ht1 : 1 ≤ t) (ht2 : t + 1 ≤ Ku) (hN : 2 ≤ N) :
    cornerMemory 2 Ku N t < 2 := by
  rw [cornerMemory_def]
  have hden : (0 : ℝ) < ((Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1) : ℕ) : ℝ) := by
    exact_mod_cast cornerDenom_pos ht2 hN
  rw [div_lt_iff₀ hden]
  have hchoose_le : Nat.choose (Ku - 1) (t - 1) ≤ Nat.choose Ku t := by
    rcases Ku with _ | Ku'
    · omega
    · rcases t with _ | t'
      · omega
      · simp only [Nat.succ_sub_one, Nat.choose_succ_succ]
        exact Nat.le_add_right _ _
  have hchoose_pos : 0 < Nat.choose Ku (t + 1) := Nat.choose_pos ht2
  have hnat : 2 * Nat.choose (Ku - 1) (t - 1) * (N - 1) <
      2 * (Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1)) := by
    nlinarith
  exact_mod_cast hnat

/-- `cornerMemory 2 Ku N t` is strictly increasing for `1 ≤ t ≤ Ku - 1`. -/
theorem cornerMemory_strictMono {Ku N t₁ t₂ : ℕ} (ht1 : 1 ≤ t₁) (hlt : t₁ < t₂)
    (ht2 : t₂ + 1 ≤ Ku) (hN : 2 ≤ N) :
    cornerMemory 2 Ku N t₁ < cornerMemory 2 Ku N t₂ := by
  have step : ∀ t : ℕ, 1 ≤ t → t + 2 ≤ Ku →
      cornerMemory 2 Ku N t < cornerMemory 2 Ku N (t + 1) := by
    intro t ht_ge ht_le
    rw [cornerMemory_def, cornerMemory_def]
    have hd1 : (0 : ℝ) < ((Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1) : ℕ) : ℝ) := by
      exact_mod_cast cornerDenom_pos (by omega) hN
    have hd2 : (0 : ℝ) < ((Nat.choose Ku (t + 1) * (N - 1) + Nat.choose Ku (t + 2) : ℕ) : ℝ) := by
      exact_mod_cast cornerDenom_pos ht_le hN
    rw [div_lt_div_iff₀ hd1 hd2]
    have hmul1_nat : Ku * Nat.choose (Ku - 1) (t - 1) = t * Nat.choose Ku t := by
      rcases Ku with _ | Ku'
      · omega
      · rcases t with _ | t'
        · omega
        · simp only [Nat.succ_sub_one]
          linarith [Nat.add_one_mul_choose_eq Ku' t']
    have hmul2_nat : Ku * Nat.choose (Ku - 1) t = (t + 1) * Nat.choose Ku (t + 1) := by
      rcases Ku with _ | Ku'
      · omega
      · simp only [Nat.succ_sub_one]
        linarith [Nat.add_one_mul_choose_eq Ku' t]
    have hsucc1_nat : (t + 1) * Nat.choose Ku (t + 1) = (Ku - t) * Nat.choose Ku t := by
      simpa [Nat.mul_comm] using Nat.choose_succ_right_eq Ku t
    have hsucc2_nat : (t + 2) * Nat.choose Ku (t + 2) = (Ku - (t + 1)) * Nat.choose Ku (t + 1) := by
      simpa [Nat.mul_comm] using Nat.choose_succ_right_eq Ku (t + 1)
    have hKu_pos : (0 : ℝ) < Ku := by exact_mod_cast (by omega : 0 < Ku)
    have ht_pos : (0 : ℝ) < (t : ℝ) + 2 := by positivity
    have ha_pos : (0 : ℝ) < Nat.choose Ku t := by exact_mod_cast Nat.choose_pos (by omega)
    have hb_pos : (0 : ℝ) < Nat.choose Ku (t + 1) := by exact_mod_cast Nat.choose_pos (by omega)
    have hN_real : (0 : ℝ) < (N : ℝ) - 1 := by
      have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hk_sub : (0 : ℝ) < 2 * (Ku : ℝ) - (t : ℝ) := by
      have hle : t ≤ Ku := by omega
      have hleR : (t : ℝ) ≤ Ku := by exact_mod_cast hle
      linarith
    have h1 : ((Nat.choose (Ku - 1) (t - 1) : ℕ) : ℝ) =
        (t : ℝ) * (Nat.choose Ku t : ℝ) / (Ku : ℝ) := by
      have h' : (Ku : ℝ) * (Nat.choose (Ku - 1) (t - 1) : ℝ) = (t : ℝ) * (Nat.choose Ku t : ℝ) := by
        exact_mod_cast hmul1_nat
      exact eq_div_of_mul_eq hKu_pos.ne' (by linarith)
    have h2 : ((Nat.choose (Ku - 1) t : ℕ) : ℝ) =
        ((t : ℝ) + 1) * (Nat.choose Ku (t + 1) : ℝ) / (Ku : ℝ) := by
      have h' : (Ku : ℝ) * (Nat.choose (Ku - 1) t : ℝ) =
          ((t : ℝ) + 1) * (Nat.choose Ku (t + 1) : ℝ) := by
        exact_mod_cast hmul2_nat
      exact eq_div_of_mul_eq hKu_pos.ne' (by linarith)
    have h3 : ((t : ℝ) + 1) * (Nat.choose Ku (t + 1) : ℝ) =
        ((Ku : ℝ) - (t : ℝ)) * (Nat.choose Ku t : ℝ) := by
      have hle : t ≤ Ku := by omega
      have h' : ((t + 1 : ℕ) : ℝ) * (Nat.choose Ku (t + 1) : ℝ) =
          ((Ku - t : ℕ) : ℝ) * (Nat.choose Ku t : ℝ) := by
        exact_mod_cast hsucc1_nat
      rwa [Nat.cast_add, Nat.cast_one, Nat.cast_sub hle] at h'
    have h4 : ((Nat.choose Ku (t + 2) : ℕ) : ℝ) =
        ((Ku : ℝ) - (t : ℝ) - 1) * (Nat.choose Ku (t + 1) : ℝ) / ((t : ℝ) + 2) := by
      have hle : t + 1 ≤ Ku := by omega
      have h' : ((t + 2 : ℕ) : ℝ) * (Nat.choose Ku (t + 2) : ℝ) =
          ((Ku - (t + 1) : ℕ) : ℝ) * (Nat.choose Ku (t + 1) : ℝ) := by
        exact_mod_cast hsucc2_nat
      rw [Nat.cast_add, Nat.cast_ofNat, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one] at h'
      exact eq_div_of_mul_eq ht_pos.ne' (by linarith)
    have hN_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    push_cast
    rw [hN_cast, h1, h2, h4]
    set a : ℝ := (Nat.choose Ku t : ℝ)
    set b : ℝ := (Nat.choose Ku (t + 1) : ℝ)
    have hab_eq : (t : ℝ) * b + b = ((Ku : ℝ) - (t : ℝ)) * a := by linarith [h3]
    have hdiff :
        2 * (((t : ℝ) + 1) * b / (Ku : ℝ)) * ((N : ℝ) - 1) * (a * ((N : ℝ) - 1) + b) -
          2 * ((t : ℝ) * a / (Ku : ℝ)) * ((N : ℝ) - 1) *
            (b * ((N : ℝ) - 1) + ((Ku : ℝ) - (t : ℝ) - 1) * b / ((t : ℝ) + 2)) =
        (2 * ((N : ℝ) - 1) * a * b / (Ku : ℝ)) *
          (((N : ℝ) - 1) + (2 * (Ku : ℝ) - (t : ℝ)) / ((t : ℝ) + 2)) := by
      field_simp
      calc
        ((t : ℝ) + 1) * (((N : ℝ) - 1) * a + b) * ((t : ℝ) + 2) -
            (t : ℝ) * a * (((N : ℝ) - 1) * ((t : ℝ) + 2) + ((Ku : ℝ) - (t : ℝ) - 1))
          = ((t : ℝ) * b + b) * ((t : ℝ) + 2) -
              (t : ℝ) * a * ((Ku : ℝ) - (t : ℝ) - 1) +
              ((N : ℝ) - 1) * a * ((t : ℝ) + 2) := by ring
        _ = (((Ku : ℝ) - (t : ℝ)) * a) * ((t : ℝ) + 2) -
              (t : ℝ) * a * ((Ku : ℝ) - (t : ℝ) - 1) +
              ((N : ℝ) - 1) * a * ((t : ℝ) + 2) := by rw [hab_eq]
        _ = a * (((N : ℝ) - 1) * ((t : ℝ) + 2) + (2 * (Ku : ℝ) - (t : ℝ))) := by ring
    have hpos_rhs :
        0 < (2 * ((N : ℝ) - 1) * a * b / (Ku : ℝ)) *
          (((N : ℝ) - 1) + (2 * (Ku : ℝ) - (t : ℝ)) / ((t : ℝ) + 2)) := by
      positivity
    linarith
  induction t₂ with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hm
    · exact step t₁ ht1 ht2
    · exact (ih hm (by omega)).trans (step m (by omega) ht2)

/-- Injectivity of `t ↦ cornerMemory 2 Ku N t` on `1 ≤ t ≤ Ku - 1`. -/
theorem cornerMemory_injOn {Ku N : ℕ} (hN : 2 ≤ N) :
    Set.InjOn (cornerMemory 2 Ku N) {t : ℕ | 1 ≤ t ∧ t ≤ Ku - 1} := by
  intro t₁ ht₁ t₂ ht₂ heq
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact absurd heq (cornerMemory_strictMono ht₁.1 hlt (by have := ht₂.2; omega) hN).ne
  · rfl
  · exact absurd heq.symm (cornerMemory_strictMono ht₂.1 hgt (by have := ht₁.2; omega) hN).ne

/-- Finite set of memory nodes `{(0, 2), (2, 0)} ∪ {M_t : 1 ≤ t ≤ Ku - 1}` for the proposed
scheme's lower convex envelope. -/
def proposedNodes (Ku N : ℕ) : Finset ℝ :=
  insert (0 : ℝ) (insert (2 : ℝ) ((Finset.Icc 1 (Ku - 1)).image (cornerMemory 2 Ku N)))

lemma proposedNodes_def (Ku N : ℕ) :
    proposedNodes Ku N =
      insert (0 : ℝ) (insert (2 : ℝ) ((Finset.Icc 1 (Ku - 1)).image (cornerMemory 2 Ku N))) :=
  (rfl)

lemma zero_mem_proposedNodes (Ku N : ℕ) : (0 : ℝ) ∈ proposedNodes Ku N := by
  rw [proposedNodes_def]; exact Finset.mem_insert_self 0 _

lemma two_mem_proposedNodes (Ku N : ℕ) : (2 : ℝ) ∈ proposedNodes Ku N := by
  rw [proposedNodes_def]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self 2 _)

lemma cornerMemory_mem_proposedNodes {Ku N t : ℕ} (ht : t ∈ Finset.Icc 1 (Ku - 1)) :
    cornerMemory 2 Ku N t ∈ proposedNodes Ku N := by
  rw [proposedNodes_def]
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht))

/-- Every node in `proposedNodes Ku N` lies in `[0, 2]`. -/
theorem proposedNodes_subset_Icc {Ku N : ℕ} (hN : 2 ≤ N) :
    (proposedNodes Ku N : Set ℝ) ⊆ Set.Icc (0 : ℝ) 2 := by
  intro m hm
  rw [proposedNodes_def] at hm
  simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_Icc,
    Set.mem_insert_iff, Set.mem_image, Set.mem_Icc] at hm
  rcases hm with rfl | rfl | ⟨t, ht, rfl⟩
  · exact ⟨le_rfl, by norm_num⟩
  · exact ⟨by norm_num, le_rfl⟩
  · exact ⟨(cornerMemory_pos ht.1 (by omega) hN).le, (cornerMemory_lt_two ht.1 (by omega) hN).le⟩

/-- The convex hull of `proposedNodes Ku N` is `[0, 2]`. -/
theorem convexHull_proposedNodes_eq {Ku N : ℕ} (hN : 2 ≤ N) :
    convexHull ℝ (proposedNodes Ku N : Set ℝ) = Set.Icc (0 : ℝ) 2 := by
  refine le_antisymm ?_ ?_
  · exact convexHull_min (proposedNodes_subset_Icc hN) (convex_Icc 0 2)
  · rw [← segment_eq_Icc (show (0 : ℝ) ≤ 2 by norm_num), ← convexHull_pair]
    refine convexHull_mono ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact zero_mem_proposedNodes Ku N
    · exact two_mem_proposedNodes Ku N

/-- Load values assigned at the nodes of `proposedNodes Ku N`. -/
def proposedNodeVal (Ku N : ℕ) (m : ℝ) : ℝ := by
  classical
  exact if m = 0 then 2
  else if m = 2 then 0
  else if h : ∃ t ∈ Finset.Icc 1 (Ku - 1), cornerMemory 2 Ku N t = m then
    cornerLoad 2 Ku N h.choose
  else 0

@[simp] theorem proposedNodeVal_zero (Ku N : ℕ) : proposedNodeVal Ku N 0 = 2 := by
  classical simp [proposedNodeVal]

@[simp] theorem proposedNodeVal_two (Ku N : ℕ) : proposedNodeVal Ku N 2 = 0 := by
  classical simp [proposedNodeVal]

@[simp] theorem proposedNodeVal_corner {Ku N t : ℕ} (hN : 2 ≤ N)
    (ht : t ∈ Finset.Icc 1 (Ku - 1)) :
    proposedNodeVal Ku N (cornerMemory 2 Ku N t) = cornerLoad 2 Ku N t := by
  classical
  have ht' : 1 ≤ t ∧ t + 1 ≤ Ku := by
    rw [Finset.mem_Icc] at ht; omega
  have hpos := cornerMemory_pos ht'.1 ht'.2 hN
  have hlt2 := cornerMemory_lt_two ht'.1 ht'.2 hN
  have hex : ∃ t' ∈ Finset.Icc 1 (Ku - 1), cornerMemory 2 Ku N t' = cornerMemory 2 Ku N t :=
    ⟨t, ht, rfl⟩
  rw [proposedNodeVal, ite_eq_right hpos.ne', ite_eq_right hlt2.ne, dite_eq_left hex]
  have hspec := hex.choose_spec
  have heq : hex.choose = t := cornerMemory_injOn hN
    ⟨(Finset.mem_Icc.mp hspec.1).1, (Finset.mem_Icc.mp hspec.1).2⟩
    ⟨ht'.1, (Finset.mem_Icc.mp ht).2⟩ hspec.2
  exact congrArg (cornerLoad 2 Ku N) heq

/-- Lower convex envelope load curve `R(M)` of the proposed MuPIR scheme for `K = 2`, `Ku` users,
and `N` databases on `M ∈ [0, 2]`. -/
def proposedLoadCurve (Ku N : ℕ) (M : ℝ) : ℝ :=
  Convex.convexEnvelopeOf (proposedNodes Ku N : Set ℝ) (proposedNodeVal Ku N) M

lemma proposedLoadCurve_def (Ku N : ℕ) :
    proposedLoadCurve Ku N =
      Convex.convexEnvelopeOf (proposedNodes Ku N : Set ℝ) (proposedNodeVal Ku N) := (rfl)

lemma bddBelow_proposedNodeVal (Ku N : ℕ) :
    BddBelow (proposedNodeVal Ku N '' (proposedNodes Ku N : Set ℝ)) :=
  (proposedNodes Ku N).finite_toSet.image (proposedNodeVal Ku N) |>.bddBelow

/-- `proposedLoadCurve Ku N` is convex on `[0, 2]`. -/
theorem proposedLoadCurve_convexOn (Ku : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 2) (proposedLoadCurve Ku N) := by
  rw [proposedLoadCurve_def, ← convexHull_proposedNodes_eq hN]
  exact Convex.convexOn_convexEnvelopeOf (bddBelow_proposedNodeVal Ku N)

/-- At every node `m ∈ proposedNodes Ku N`, `proposedLoadCurve Ku N m ≤ proposedNodeVal Ku N m`. -/
theorem proposedLoadCurve_le_node {Ku N : ℕ} {m : ℝ} (hm : m ∈ proposedNodes Ku N) :
    proposedLoadCurve Ku N m ≤ proposedNodeVal Ku N m := by
  rw [proposedLoadCurve_def]
  exact Convex.convexEnvelopeOf_le_of_mem (bddBelow_proposedNodeVal Ku N) hm

/-- At corner point `M_t` (`1 ≤ t ≤ Ku - 1`), `proposedLoadCurve Ku N M_t ≤ R_t`. -/
theorem proposedLoadCurve_corner_le {Ku N t : ℕ} (hN : 2 ≤ N) (ht : t ∈ Finset.Icc 1 (Ku - 1)) :
    proposedLoadCurve Ku N (cornerMemory 2 Ku N t) ≤ cornerLoad 2 Ku N t :=
  (proposedLoadCurve_le_node (cornerMemory_mem_proposedNodes ht)).trans_eq
    (proposedNodeVal_corner hN ht)

/-- Every convex minorant below `proposedNodeVal Ku N` on `proposedNodes Ku N` lies below
`proposedLoadCurve Ku N` on `[0, 2]`. -/
theorem le_proposedLoadCurve (Ku : ℕ) {N : ℕ} (hN : 2 ≤ N) {g : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 2) g)
    (hle : ∀ m ∈ proposedNodes Ku N, g m ≤ proposedNodeVal Ku N m)
    {M : ℝ} (hM : M ∈ Set.Icc (0 : ℝ) 2) :
    g M ≤ proposedLoadCurve Ku N M := by
  have hmin : Convex.IsConvexMinorantOf (proposedNodes Ku N : Set ℝ) (proposedNodeVal Ku N) g := by
    rw [Convex.isConvexMinorantOf_def, convexHull_proposedNodes_eq hN]
    exact ⟨hconv, fun m hm ↦ hle m hm⟩
  rw [proposedLoadCurve_def]
  exact Convex.le_convexEnvelopeOf_of_mem hmin ((convexHull_proposedNodes_eq hN).symm ▸ hM)

/-- At `M = 0`, `proposedLoadCurve Ku N 0 = 2`. -/
theorem proposedLoadCurve_zero (Ku : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    proposedLoadCurve Ku N 0 = 2 := by
  refine le_antisymm ((proposedLoadCurve_le_node (zero_mem_proposedNodes Ku N)).trans_eq
    (proposedNodeVal_zero Ku N)) ?_
  let c : ℝ := 1 + ∑ t ∈ Finset.Icc 1 (Ku - 1), (2 : ℝ) / cornerMemory 2 Ku N t
  have hc_ge : 1 ≤ c := by
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun t ht ↦ ?_)
    rw [Finset.mem_Icc] at ht
    exact div_nonneg (by norm_num) (cornerMemory_pos (Ku := Ku) ht.1 (by omega) hN).le
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 2) (fun m : ℝ ↦ 2 - c * m) :=
    (convexOn_const (2 : ℝ) (convex_Icc 0 2)).sub
      ((concaveOn_id (convex_Icc 0 2)).smul (by linarith))
  have hle : ∀ m ∈ proposedNodes Ku N, (2 : ℝ) - c * m ≤ proposedNodeVal Ku N m := by
    intro m hm
    rw [proposedNodes_def] at hm
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc] at hm
    rcases hm with rfl | rfl | ⟨t, ht, rfl⟩
    · simp
    · simp only [proposedNodeVal_two]; linarith
    · rw [proposedNodeVal_corner hN (Finset.mem_Icc.mpr ht)]
      have hpos : 0 < cornerMemory 2 Ku N t := cornerMemory_pos (Ku := Ku) ht.1 (by omega) hN
      have hlt2 : cornerMemory 2 Ku N t < 2 := cornerMemory_lt_two (Ku := Ku) ht.1 (by omega) hN
      have h_le_c : (2 : ℝ) / cornerMemory 2 Ku N t ≤ c := by
        have hmem : t ∈ Finset.Icc 1 (Ku - 1) := Finset.mem_Icc.mpr ht
        have hterm := Finset.single_le_sum
          (f := fun s ↦ (2 : ℝ) / cornerMemory 2 Ku N s)
          (fun s hs ↦ div_nonneg (by norm_num)
            (cornerMemory_pos (Ku := Ku) (Finset.mem_Icc.mp hs).1
              (by have := (Finset.mem_Icc.mp hs).2; omega) hN).le) hmem
        dsimp only [c]
        linarith
      have hcm : 2 ≤ c * cornerMemory 2 Ku N t := by
        calc
          (2 : ℝ) = ((2 : ℝ) / cornerMemory 2 Ku N t) * cornerMemory 2 Ku N t :=
            (div_mul_cancel₀ _ hpos.ne').symm
          _ ≤ c * cornerMemory 2 Ku N t := mul_le_mul_of_nonneg_right h_le_c hpos.le
      have hr_nn : 0 ≤ cornerLoad 2 Ku N t := by
        rw [cornerLoad_def]
        refine le_min (by positivity) ?_
        simp only [Nat.cast_ofNat]
        linarith
      linarith
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  simpa using le_proposedLoadCurve Ku hN hconv hle h0

/-- At `M = 2`, `proposedLoadCurve Ku N 2 = 0`. -/
theorem proposedLoadCurve_two (Ku : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    proposedLoadCurve Ku N 2 = 0 := by
  refine le_antisymm ((proposedLoadCurve_le_node (two_mem_proposedNodes Ku N)).trans_eq
    (proposedNodeVal_two Ku N)) ?_
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 2) (fun _ : ℝ ↦ (0 : ℝ)) :=
    convexOn_const 0 (convex_Icc 0 2)
  have hle : ∀ m ∈ proposedNodes Ku N, (0 : ℝ) ≤ proposedNodeVal Ku N m := by
    intro m hm
    rw [proposedNodes_def] at hm
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc] at hm
    rcases hm with rfl | rfl | ⟨t, ht, rfl⟩
    · norm_num
    · norm_num
    · rw [proposedNodeVal_corner hN (Finset.mem_Icc.mpr ht), cornerLoad_def]
      refine le_min (by positivity) ?_
      have hlt2 := cornerMemory_lt_two (Ku := Ku) ht.1 (by have := ht.2; omega) hN
      simp only [Nat.cast_ofNat]
      linarith
  exact le_proposedLoadCurve Ku hN hconv hle ⟨by norm_num, le_rfl⟩

/-- `proposedLoadCurve Ku N M ≤ 2 - M` for all `M ∈ [0, 2]`. -/
theorem proposedLoadCurve_le_two_sub (Ku : ℕ) {N : ℕ} (hN : 2 ≤ N)
    {M : ℝ} (hM : M ∈ Set.Icc (0 : ℝ) 2) :
    proposedLoadCurve Ku N M ≤ 2 - M := by
  have hcomb : (1 - M / 2) • (0 : ℝ) + (M / 2) • (2 : ℝ) = M := by simp
  have h1 : 0 ≤ 1 - M / 2 := by linarith [hM.2]
  have h2 : 0 ≤ M / 2 := by linarith [hM.1]
  have hsum : (1 - M / 2) + M / 2 = 1 := by ring
  have hc := (proposedLoadCurve_convexOn Ku hN).2
    (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc 0 2)
    (⟨by norm_num, le_rfl⟩ : (2 : ℝ) ∈ Set.Icc 0 2) h1 h2 hsum
  rw [hcomb, proposedLoadCurve_zero Ku hN, proposedLoadCurve_two Ku hN] at hc
  simp only [smul_eq_mul, mul_zero, add_zero] at hc
  linarith

/-- Two-point Carathéodory representation of `proposedLoadCurve Ku N M` for `M ∈ [0, 2]`:
`M` and `proposedLoadCurve Ku N M` are realized as a convex combination of two nodes
`m₁ ≤ m₂` in `proposedNodes Ku N`. -/
theorem proposedLoadCurve_caratheodory (Ku : ℕ) {N : ℕ} (hN : 2 ≤ N)
    {M : ℝ} (hM : M ∈ Set.Icc (0 : ℝ) 2) :
    ∃ (m₁ m₂ : ℝ) (lam : ℝ),
      m₁ ∈ proposedNodes Ku N ∧
      m₂ ∈ proposedNodes Ku N ∧
      m₁ ≤ m₂ ∧
      0 ≤ lam ∧ lam ≤ 1 ∧
      (1 - lam) * m₁ + lam * m₂ = M ∧
      (1 - lam) * proposedNodeVal Ku N m₁ + lam * proposedNodeVal Ku N m₂ =
        proposedLoadCurve Ku N M := by
  classical
  have hS : IsCompact (proposedNodes Ku N : Set ℝ) := (proposedNodes Ku N).finite_toSet.isCompact
  have hf : LowerSemicontinuousOn (proposedNodeVal Ku N) (proposedNodes Ku N : Set ℝ) := by
    intro x _ r hr
    rw [Metric.nhdsWithin_basis_ball.eventually_iff]
    by_cases hne : ((proposedNodes Ku N).erase x).Nonempty
    · obtain ⟨y, hy, hymin⟩ :=
        ((proposedNodes Ku N).erase x).exists_min_image (fun z ↦ dist z x) hne
      refine ⟨dist y x, dist_pos.mpr (Finset.ne_of_mem_erase hy), fun z hz ↦ ?_⟩
      have hzx_eq : z = x := by
        by_contra hne_zx
        have hmem_erase : z ∈ (proposedNodes Ku N).erase x :=
          Finset.mem_erase.mpr ⟨hne_zx, Finset.mem_coe.mp hz.2⟩
        exact absurd (Metric.mem_ball.mp hz.1) (not_lt.mpr (hymin z hmem_erase))
      exact hzx_eq.symm ▸ hr
    · refine ⟨1, one_pos, fun z hz ↦ ?_⟩
      have hzx_eq : z = x := by
        by_contra hne_zx
        exact hne ⟨z, Finset.mem_erase.mpr ⟨hne_zx, Finset.mem_coe.mp hz.2⟩⟩
      exact hzx_eq.symm ▸ hr
  have hx : M ∈ convexHull ℝ (proposedNodes Ku N : Set ℝ) :=
    (convexHull_proposedNodes_eq hN).symm ▸ hM
  obtain ⟨w, p, hw0, hw1, hpS, hcomb, hval⟩ :=
    Convex.exists_caratheodory_convexEnvelopeOf hS hf hx
  have hfin : 2 = Module.finrank ℝ ℝ + 1 := by simp [Module.finrank_self]
  let e : Fin 2 ≃ Fin (Module.finrank ℝ ℝ + 1) := finCongr hfin
  let w₂ : Fin 2 → ℝ := fun i ↦ w (e i)
  let p₂ : Fin 2 → ℝ := fun i ↦ p (e i)
  have hw01 : w₂ 0 + w₂ 1 = 1 := by
    rw [← Fin.sum_univ_two w₂]
    exact (Fintype.sum_equiv e w₂ w fun _ ↦ rfl).trans hw1
  have hcomb01 : w₂ 0 * p₂ 0 + w₂ 1 * p₂ 1 = M := by
    rw [← Fin.sum_univ_two (fun i ↦ w₂ i * p₂ i)]
    refine (Fintype.sum_equiv e (fun i ↦ w₂ i * p₂ i) (fun j ↦ w j * p j) fun _ ↦ rfl).trans ?_
    simpa [smul_eq_mul] using hcomb
  have hval01 : w₂ 0 * proposedNodeVal Ku N (p₂ 0) + w₂ 1 * proposedNodeVal Ku N (p₂ 1) =
      proposedLoadCurve Ku N M := by
    rw [proposedLoadCurve_def, ← Fin.sum_univ_two (fun i ↦ w₂ i * proposedNodeVal Ku N (p₂ i))]
    exact (Fintype.sum_equiv e (fun i ↦ w₂ i * proposedNodeVal Ku N (p₂ i))
      (fun j ↦ w j * proposedNodeVal Ku N (p j)) fun _ ↦ rfl).trans hval
  rcases le_total (p₂ 0) (p₂ 1) with hp | hp
  · refine ⟨p₂ 0, p₂ 1, w₂ 1, hpS (e 0), hpS (e 1), hp, hw0 (e 1), ?_, ?_, ?_⟩
    · linarith [hw0 (e 0)]
    · have hw0_eq : 1 - w₂ 1 = w₂ 0 := by linarith
      rw [hw0_eq]; exact hcomb01
    · have hw0_eq : 1 - w₂ 1 = w₂ 0 := by linarith
      rw [hw0_eq]; exact hval01
  · refine ⟨p₂ 1, p₂ 0, w₂ 0, hpS (e 1), hpS (e 0), hp, hw0 (e 0), ?_, ?_, ?_⟩
    · linarith [hw0 (e 1)]
    · have hw1_eq : 1 - w₂ 0 = w₂ 1 := by linarith
      rw [hw1_eq]; linarith
    · have hw1_eq : 1 - w₂ 0 = w₂ 1 := by linarith
      rw [hw1_eq]; linarith

/-! ### 2. Product Design Load Curve (Appendix A) -/

/-- Product design corner memory `M_t^{PD} = t * K / Ku` for `t ∈ {1, ..., Ku}`. -/
def productDesignMemory (K Ku t : ℕ) : ℝ :=
  ((t * K : ℕ) : ℝ) / (Ku : ℝ)

lemma productDesignMemory_def (K Ku t : ℕ) :
    productDesignMemory K Ku t = ((t * K : ℕ) : ℝ) / (Ku : ℝ) := (rfl)

/-- Product design corner load `R_t^{PD} = min((Ku - t)/(t + 1) * (1 + 1/N), K - M_t^{PD})`
for `t ∈ {1, ..., Ku}`. -/
def productDesignLoadPoint (K Ku N t : ℕ) : ℝ :=
  min
    (((Ku - t : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ) * (1 + 1 / (N : ℝ)))
    ((K : ℝ) - productDesignMemory K Ku t)

lemma productDesignLoadPoint_def (K Ku N t : ℕ) :
    productDesignLoadPoint K Ku N t =
      min
        (((Ku - t : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ) * (1 + 1 / (N : ℝ)))
        ((K : ℝ) - productDesignMemory K Ku t) := (rfl)

/-- Finite set of memory nodes `{0} ∪ {M_t^{PD} : 1 ≤ t ≤ Ku}` for the product design. -/
def productDesignNodes (Ku : ℕ) : Finset ℝ :=
  insert (0 : ℝ) ((Finset.Icc 1 Ku).image (productDesignMemory 2 Ku))

lemma productDesignNodes_def (Ku : ℕ) :
    productDesignNodes Ku =
      insert (0 : ℝ) ((Finset.Icc 1 Ku).image (productDesignMemory 2 Ku)) := (rfl)

lemma zero_mem_productDesignNodes (Ku : ℕ) : (0 : ℝ) ∈ productDesignNodes Ku := by
  rw [productDesignNodes_def]; exact Finset.mem_insert_self 0 _

lemma productDesignMemory_mem_productDesignNodes {Ku t : ℕ} (ht : t ∈ Finset.Icc 1 Ku) :
    productDesignMemory 2 Ku t ∈ productDesignNodes Ku := by
  rw [productDesignNodes_def]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht)

lemma two_mem_productDesignNodes {Ku : ℕ} (hKu : 1 ≤ Ku) : (2 : ℝ) ∈ productDesignNodes Ku := by
  have hmem := productDesignMemory_mem_productDesignNodes (Finset.mem_Icc.mpr ⟨hKu, le_rfl⟩)
  have heq : productDesignMemory 2 Ku Ku = 2 := by
    rw [productDesignMemory_def]
    have hKu_pos : (0 : ℝ) < Ku := by exact_mod_cast hKu
    push_cast
    field_simp
  rwa [heq] at hmem

/-- Every node in `productDesignNodes Ku` lies in `[0, 2]`. -/
theorem productDesignNodes_subset_Icc {Ku : ℕ} (hKu : 1 ≤ Ku) :
    (productDesignNodes Ku : Set ℝ) ⊆ Set.Icc (0 : ℝ) 2 := by
  intro m hm
  rw [productDesignNodes_def] at hm
  simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_Icc,
    Set.mem_insert_iff, Set.mem_image, Set.mem_Icc] at hm
  rcases hm with rfl | ⟨t, ht, rfl⟩
  · exact ⟨le_rfl, by norm_num⟩
  · rw [productDesignMemory_def]
    have hKu_pos : (0 : ℝ) < Ku := by exact_mod_cast hKu
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hKu_pos]
    have ht_le : (t : ℝ) ≤ Ku := by exact_mod_cast ht.2
    push_cast; linarith

/-- The convex hull of `productDesignNodes Ku` is `[0, 2]`. -/
theorem convexHull_productDesignNodes_eq {Ku : ℕ} (hKu : 1 ≤ Ku) :
    convexHull ℝ (productDesignNodes Ku : Set ℝ) = Set.Icc (0 : ℝ) 2 := by
  refine le_antisymm ?_ ?_
  · exact convexHull_min (productDesignNodes_subset_Icc hKu) (convex_Icc 0 2)
  · rw [← segment_eq_Icc (show (0 : ℝ) ≤ 2 by norm_num), ← convexHull_pair]
    refine convexHull_mono ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact zero_mem_productDesignNodes Ku
    · exact two_mem_productDesignNodes hKu

/-- Load values assigned at the nodes of `productDesignNodes Ku`. -/
def productDesignNodeVal (Ku N : ℕ) (m : ℝ) : ℝ := by
  classical
  exact if m = 0 then 2
  else if h : ∃ t ∈ Finset.Icc 1 Ku, productDesignMemory 2 Ku t = m then
    productDesignLoadPoint 2 Ku N h.choose
  else 0

@[simp] theorem productDesignNodeVal_zero (Ku N : ℕ) : productDesignNodeVal Ku N 0 = 2 := by
  classical simp [productDesignNodeVal]

@[simp] theorem productDesignNodeVal_point {Ku N t : ℕ} (hKu : 1 ≤ Ku)
    (ht : t ∈ Finset.Icc 1 Ku) :
    productDesignNodeVal Ku N (productDesignMemory 2 Ku t) = productDesignLoadPoint 2 Ku N t := by
  classical
  have ht_ge : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have hKu_pos : (0 : ℝ) < Ku := by exact_mod_cast hKu
  have hpos : 0 < productDesignMemory 2 Ku t := by
    rw [productDesignMemory_def]
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht_ge
    positivity
  have hex : ∃ t' ∈ Finset.Icc 1 Ku, productDesignMemory 2 Ku t' = productDesignMemory 2 Ku t :=
    ⟨t, ht, rfl⟩
  rw [productDesignNodeVal, ite_eq_right hpos.ne', dite_eq_left hex]
  have hspec := hex.choose_spec
  have hinj : hex.choose = t := by
    have heq : (hex.choose : ℝ) * 2 / Ku = (t : ℝ) * 2 / Ku := by
      simpa [productDesignMemory] using hspec.2
    have hKu_ne : (Ku : ℝ) ≠ 0 := hKu_pos.ne'
    field_simp at heq
    have hcast : (hex.choose : ℝ) = t := by linarith
    exact_mod_cast hcast
  exact congrArg (productDesignLoadPoint 2 Ku N) hinj

/-- Lower convex envelope load curve `R^{PD}(M)` of the product design for `K = 2` on `[0, 2]`. -/
def productDesignLoadCurve (Ku N : ℕ) (M : ℝ) : ℝ :=
  Convex.convexEnvelopeOf (productDesignNodes Ku : Set ℝ) (productDesignNodeVal Ku N) M

lemma productDesignLoadCurve_def (Ku N : ℕ) :
    productDesignLoadCurve Ku N =
      Convex.convexEnvelopeOf (productDesignNodes Ku : Set ℝ) (productDesignNodeVal Ku N) := (rfl)

lemma bddBelow_productDesignNodeVal (Ku N : ℕ) :
    BddBelow (productDesignNodeVal Ku N '' (productDesignNodes Ku : Set ℝ)) :=
  (productDesignNodes Ku).finite_toSet.image (productDesignNodeVal Ku N) |>.bddBelow

/-- If `g` is convex on `[0, 2]` and `g m ≤ productDesignNodeVal Ku N m` for all
`m ∈ productDesignNodes Ku`, then `g M ≤ productDesignLoadCurve Ku N M` for all `M ∈ [0, 2]`. -/
theorem le_productDesignLoadCurve {Ku : ℕ} (N : ℕ) (hKu : 1 ≤ Ku) {g : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 2) g)
    (hle : ∀ m ∈ productDesignNodes Ku, g m ≤ productDesignNodeVal Ku N m)
    {M : ℝ} (hM : M ∈ Set.Icc (0 : ℝ) 2) :
    g M ≤ productDesignLoadCurve Ku N M := by
  have hmin : Convex.IsConvexMinorantOf (productDesignNodes Ku : Set ℝ)
      (productDesignNodeVal Ku N) g := by
    rw [Convex.isConvexMinorantOf_def, convexHull_productDesignNodes_eq hKu]
    exact ⟨hconv, fun m hm ↦ hle m hm⟩
  rw [productDesignLoadCurve_def]
  exact Convex.le_convexEnvelopeOf_of_mem hmin ((convexHull_productDesignNodes_eq hKu).symm ▸ hM)

end Papers.arxiv_2102_01643
