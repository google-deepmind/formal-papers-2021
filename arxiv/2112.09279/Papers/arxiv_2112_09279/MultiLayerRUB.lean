module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Xavier Boix, Kimberly
   Villalobos Carballo, Dick den Hertog, "Robust Upper Bounds for Adversarial Training",
   arXiv:2112.09279 (v1), https://arxiv.org/abs/2112.09279. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09279.Defs
public import Papers.arxiv_2112_09279.LossBounds

import Papers.arxiv_2112_09279.ConjugateLemmas

/-!
# Multi-Layer Robust Upper Bounds via Backward Dual Weights and Forward Propagation

Formalizes the arbitrary-depth (`L + 2 ≥ 2` layers) Robust Upper Bound (RUB) decomposition,
`L_p`–`L_q` conjugate reduction, and closed-form `L_1` propagation bound of `arXiv:2112.09279v2`
(Appendix B) under standard Lean axioms.

## Main declarations

* `GateTuple`, `multiUnitBox`, `dualWeightPQ`, `dualWeightP`, `dualWeightQ`, `biasSumR`,
  `biasSumROne`.
* `layerBoxSaddle`, `iteratedBoxSaddle`, `theorem3InnerObj`,
  `theorem3_multilayer_decomposition`, `theorem3_twoLayer_eq`.
* `corollary2DualObj`, `corollary2_multilayer_lp`, `corollary2_twoLayer_eq`.
* `propNetG`, `propNetGFinal`, `lemma4_solving_supremum`, `iteratedBoxSaddle_le_sInf_sSup`,
  `sSup_multiUnitBox_corollary2DualObj_eq`, `theorem4_multilayer_l1_ub`,
  `theorem4_multilayer_l1_ub_of_mem_multiUnitBox`, `nominalSignGate`,
  `sSup_crossEntropyLoss_le_multilayerRub`.

## Source correspondence

Corresponds to `robustness.tex` (`arXiv:2112.09279v2`), Appendix B
(`sec:appendixB`, lines 826–1006: Theorem `general-decomposition`, Corollary `cor:p-norm`, the
Appendix B dual-weight definition on lines 912–925, Theorem `last_general`, and Lemma
`lemma:solving-supremum`).

## Formalization Notes

Theorem 3 (`\label{general-decomposition}`, lines 829–891) and Corollary 2 (`\label{cor:p-norm}`,
lines 892–911) state equality (`=`) for all depths, whereas for depth `≥ 3` intermediate ReLU
images `z^{l-1}(θ, x + U)` are generally nonconvex even when `U` is an interval, so concave
conjugate duality yields an upper bound (`≤`) rather than equality; this upper bound suffices
verbatim for Theorem 4 (`\label{last_general}`, line 977). Also, Eq. 834 writes `z^ℓ` instead of
`z^L` and lines 917–918 write `W^2` instead of `W^L`; see `README.md#formalization-notes`
Item 2.
-/

public section

namespace Papers.arxiv_2112_09279

open scoped ENNReal NNReal
open Matrix

/-! ### Internal norm, supremum, and infimum helpers -/

private theorem dotProduct_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (W : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) :
    dotProduct (W.transpose *ᵥ u) v = dotProduct u (W *ᵥ v) := by
  rw [dotProduct_mulVec, mulVec_transpose]

private theorem abs_dotProduct_le_card_mul_norm {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |dotProduct u v| ≤ Fintype.card ι * ‖u‖ * ‖v‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i : ι, |u i * v i| ≤ ‖u‖ * ‖v‖ := fun i ↦ by
    rw [abs_mul]
    exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u i)
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i) (abs_nonneg _) (norm_nonneg u)
  simpa [mul_assoc] using Finset.sum_le_card_nsmul Finset.univ _ (‖u‖ * ‖v‖) fun i _ ↦ hterm i

private theorem norm_mulVec_le {m n : Type*} [Fintype m] [Fintype n]
    (W : Matrix m n ℝ) (v : n → ℝ) : ‖W *ᵥ v‖ ≤ (∑ i : m, ∑ j : n, |W i j|) * ‖v‖ := by
  let S : ℝ := ∑ i : m, ∑ j : n, |W i j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  change ‖W *ᵥ v‖ ≤ S * ‖v‖
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hS (norm_nonneg v))]
  intro i
  rw [Real.norm_eq_abs]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans ?_).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (W i' j)) (Finset.mem_univ i))
      (norm_nonneg v))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j)
    (abs_nonneg _)

private theorem norm_reluVec_le {ι : Type*} [Fintype ι] (v : ι → ℝ) : ‖reluVec v‖ ≤ ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (reluVec_nonneg v i), reluVec_apply]
  exact max_le ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i))
    (norm_nonneg v)

private theorem norm_hadamard_unitBox_le {ι : Type*} [Fintype ι] (u : ι → ℝ) {s : ι → ℝ}
    (hs : s ∈ unitBox ι) : ‖hadamard u s‖ ≤ ‖u‖ := by
  rw [mem_unitBox_iff] at hs
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg u)]
  intro i
  rw [Real.norm_eq_abs, hadamard_apply, abs_mul, abs_of_nonneg (hs i).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hs i).2).trans
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u i)

private theorem sSup_image_add_const {α : Type*} {S : Set α} (hS : S.Nonempty) {f : α → ℝ}
    (hf : BddAbove (f '' S)) (c : ℝ) :
    sSup ((fun a ↦ f a + c) '' S) = sSup (f '' S) + c := by
  obtain ⟨B, hB⟩ := hf
  have hf_add : BddAbove ((fun a ↦ f a + c) '' S) :=
    ⟨B + c, fun _ ⟨a, ha, h⟩ ↦ h ▸ add_le_add_left (hB ⟨a, ha, rfl⟩) c⟩
  refine le_antisymm (csSup_le (Set.Nonempty.image _ hS) fun _ ⟨a, ha, h⟩ ↦
      h ▸ add_le_add_left (le_csSup ⟨B, hB⟩ ⟨a, ha, rfl⟩) c)
    (le_sub_iff_add_le.mp (csSup_le (Set.Nonempty.image _ hS) fun _ ⟨a, ha, h⟩ ↦
      h ▸ by linarith [le_csSup hf_add ⟨a, ha, rfl⟩]))

private theorem sInf_image_add_const {α : Type*} {S : Set α} (hS : S.Nonempty) {f : α → ℝ}
    (hf : BddBelow (f '' S)) (c : ℝ) :
    sInf ((fun a ↦ f a + c) '' S) = sInf (f '' S) + c := by
  obtain ⟨B, hB⟩ := hf
  have hf_add : BddBelow ((fun a ↦ f a + c) '' S) :=
    ⟨B + c, fun _ ⟨a, ha, h⟩ ↦ h ▸ add_le_add_left (hB ⟨a, ha, rfl⟩) c⟩
  refine le_antisymm (sub_le_iff_le_add.mp (le_csInf (Set.Nonempty.image _ hS) fun _ ⟨a, ha, h⟩ ↦
      h ▸ by linarith [csInf_le hf_add ⟨a, ha, rfl⟩]))
    (le_csInf (Set.Nonempty.image _ hS) fun _ ⟨a, ha, h⟩ ↦
      h ▸ add_le_add_left (csInf_le ⟨B, hB⟩ ⟨a, ha, rfl⟩) c)

private theorem sSup_dotProduct_hadamard_add_const {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (z : ι → ℝ) (c : ℝ) :
    sSup ((fun s : ι → ℝ ↦ dotProduct (hadamard p s) z + c) '' unitBox ι) =
      dotProduct p (reluVec z) + c := by
  have hbdd : BddAbove ((fun s : ι → ℝ ↦ dotProduct (hadamard p s) z) '' unitBox ι) :=
    ⟨Fintype.card ι * ‖p‖ * ‖z‖, fun _ ⟨s, hs, h⟩ ↦ h ▸ (le_abs_self _).trans
      ((abs_dotProduct_le_card_mul_norm _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_hadamard_unitBox_le p hs) (Nat.cast_nonneg _))
        (norm_nonneg _)))⟩
  rw [sSup_image_add_const (nonempty_unitBox ι) hbdd c, sSup_dotProduct_hadamard_unitBox hp z]

private theorem sSup_image_max {α : Type*} {S : Set α} (hS : S.Nonempty) {f g : α → ℝ}
    (hf : BddAbove (f '' S)) (hg : BddAbove (g '' S)) :
    sSup ((fun a ↦ max (f a) (g a)) '' S) = max (sSup (f '' S)) (sSup (g '' S)) := by
  obtain ⟨Bf, hBf⟩ := hf; obtain ⟨Bg, hBg⟩ := hg
  have hfg : BddAbove ((fun a ↦ max (f a) (g a)) '' S) :=
    ⟨max Bf Bg, fun _ ⟨a, ha, h⟩ ↦ h ▸ max_le_max (hBf ⟨a, ha, rfl⟩) (hBg ⟨a, ha, rfl⟩)⟩
  refine le_antisymm (csSup_le (Set.Nonempty.image _ hS) fun _ ⟨a, ha, h⟩ ↦
      h ▸ max_le_max (le_csSup ⟨Bf, hBf⟩ ⟨a, ha, rfl⟩) (le_csSup ⟨Bg, hBg⟩ ⟨a, ha, rfl⟩))
    (max_le (csSup_le (Set.Nonempty.image _ hS) fun _ ⟨a, ha, h⟩ ↦
        h ▸ (le_max_left (f a) (g a)).trans (le_csSup hfg ⟨a, ha, rfl⟩))
      (csSup_le (Set.Nonempty.image _ hS) fun _ ⟨a, ha, h⟩ ↦
        h ▸ (le_max_right (f a) (g a)).trans (le_csSup hfg ⟨a, ha, rfl⟩)))

private theorem sSup_image_finset_sup' {α β : Type*} {S : Set α} (hS : S.Nonempty)
    (I : Finset β) (hI : I.Nonempty) {F : β → α → ℝ} {B : ℝ}
    (hB : ∀ m ∈ I, ∀ a ∈ S, F m a ≤ B) :
    sSup ((fun a ↦ I.sup' hI (fun m ↦ F m a)) '' S) =
      I.sup' hI (fun m ↦ sSup ((fun a ↦ F m a) '' S)) := by
  have hbdd_m : ∀ m ∈ I, BddAbove ((fun a ↦ F m a) '' S) :=
    fun m hm ↦ ⟨B, fun _ ⟨a, ha, h⟩ ↦ h ▸ hB m hm a ha⟩
  have hbdd_sup : BddAbove ((fun a ↦ I.sup' hI (fun m ↦ F m a)) '' S) :=
    ⟨B, fun _ ⟨a, ha, h⟩ ↦ h ▸ Finset.sup'_le hI _ fun m hm ↦ hB m hm a ha⟩
  refine le_antisymm (csSup_le (Set.Nonempty.image _ hS) fun _ ⟨a, ha, h⟩ ↦
      h ▸ Finset.sup'_le hI _ fun m hm ↦ (le_csSup (hbdd_m m hm) ⟨a, ha, rfl⟩).trans
        (Finset.le_sup' (fun m' ↦ sSup ((fun a' ↦ F m' a') '' S)) hm))
    (Finset.sup'_le hI _ fun m hm ↦ csSup_le (Set.Nonempty.image _ hS) fun _ ⟨a, ha, h⟩ ↦
      h ▸ (Finset.le_sup' (fun m' ↦ F m' a) hm).trans (le_csSup hbdd_sup ⟨a, ha, rfl⟩))

private theorem finset_sup'_add_const {β : Type*} (I : Finset β) (hI : I.Nonempty)
    (f : β → ℝ) (c : ℝ) : I.sup' hI f + c = I.sup' hI (fun m ↦ f m + c) := by
  refine le_antisymm ?_ (Finset.sup'_le hI _ fun m hm ↦ add_le_add_left (Finset.le_sup' f hm) c)
  rw [← le_sub_iff_add_le]
  exact Finset.sup'_le hI _ fun m hm ↦ by linarith [Finset.le_sup' (fun m' ↦ f m' + c) hm]

private theorem bddAbove_reluDiff_of_isBounded {α ι : Type*} [Fintype ι]
    (wPos wNeg : ι → ℝ) {U : Set α} {z : α → (ι → ℝ)} (hz_bdd : Bornology.IsBounded (z '' U)) :
    BddAbove
      ((fun δ ↦ dotProduct wPos (reluVec (z δ)) - dotProduct wNeg (reluVec (z δ))) '' U) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hz_bdd
  refine ⟨Fintype.card ι * ‖wPos - wNeg‖ * max R 0, ?_⟩
  rintro _ ⟨δ, hδ, rfl⟩
  dsimp only; rw [← sub_dotProduct]
  exact (le_abs_self _).trans ((abs_dotProduct_le_card_mul_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((norm_reluVec_le (z δ)).trans
      ((hR _ ⟨δ, hδ, rfl⟩).trans (le_max_left R 0))) (by positivity)))

/-! ### Multi-layer unit-box gates, backward dual weights, and cumulative bias sums -/

/-- Type of hidden-layer gate tuples `s = (s_2, …, s_{L+2})` for an `(L + 2)`-layer ReLU network. -/
abbrev GateTuple {L : ℕ} (r : Fin (L + 3) → ℕ) : Type :=
  ∀ j : Fin (L + 1), Fin (r j.castSucc.succ) → ℝ

/-- Product of hidden-layer unit hypercubes `[0, 1]^{r_1} × ⋯ × [0, 1]^{r_{L+1}}`. -/
def multiUnitBox {L : ℕ} (r : Fin (L + 3) → ℕ) : Set (GateTuple r) :=
  {s | ∀ j, s j ∈ unitBox (Fin (r j.castSucc.succ))}

/-- Definition of `multiUnitBox`. -/
theorem multiUnitBox_def {L : ℕ} (r : Fin (L + 3) → ℕ) :
    multiUnitBox r = {s | ∀ j, s j ∈ unitBox (Fin (r j.castSucc.succ))} := by rfl

/-- Layerwise `unitBox` membership characterization for `multiUnitBox`. -/
@[simp, grind =]
theorem mem_multiUnitBox_iff {L : ℕ} {r : Fin (L + 3) → ℕ} {s : GateTuple r} :
    s ∈ multiUnitBox r ↔ ∀ j, s j ∈ unitBox (Fin (r j.castSucc.succ)) := by rfl

/-- The zero gate tuple belongs to `multiUnitBox r`. -/
theorem zero_mem_multiUnitBox {L : ℕ} (r : Fin (L + 3) → ℕ) : (0 : GateTuple r) ∈ multiUnitBox r :=
  fun j ↦ zero_mem_unitBox (Fin (r j.castSucc.succ))

/-- `multiUnitBox r` is nonempty. -/
theorem nonempty_multiUnitBox {L : ℕ} (r : Fin (L + 3) → ℕ) : (multiUnitBox r).Nonempty :=
  ⟨0, zero_mem_multiUnitBox r⟩

/-- Updating `s ∈ multiUnitBox r` at layer `j` with `s_j ∈ unitBox _` stays in `multiUnitBox r`. -/
theorem update_mem_multiUnitBox {L : ℕ} {r : Fin (L + 3) → ℕ} {s : GateTuple r}
    (hs : s ∈ multiUnitBox r) (j : Fin (L + 1)) {s_j : Fin (r j.castSucc.succ) → ℝ}
    (hs_j : s_j ∈ unitBox (Fin (r j.castSucc.succ))) :
    Function.update s j s_j ∈ multiUnitBox r := by
  rw [mem_multiUnitBox_iff] at hs ⊢
  intro i; by_cases hij : i = j
  · subst hij; simpa using hs_j
  · rw [Function.update_of_ne hij]; exact hs i

/-- Simultaneous backward dual-weight recursion `(p_ℓ(s, t), q_ℓ(s, t))` across hidden layers
`j : Fin (L + 1)` (`ℓ = j.val + 2 ∈ {2, …, L + 2}`). -/
def dualWeightPQ {L : ℕ} (r : Fin (L + 3) → ℕ) (y k : Fin (r (Fin.last (L + 2))))
    (θ : (reluMLPSpec r).Parameters) (s t : GateTuple r)
    (j : Fin (L + 1)) : (Fin (r j.castSucc.succ) → ℝ) × (Fin (r j.castSucc.succ) → ℝ) :=
  Fin.reverseInduction
    (motive := fun j : Fin (L + 1) ↦
      (Fin (r j.castSucc.succ) → ℝ) × (Fin (r j.castSucc.succ) → ℝ))
    (hadamard (reluVec (((θ (Fin.last (L + 1))).1).transpose *ᵥ classContrast y k))
        (s (Fin.last L)),
      hadamard (reluVec (-(((θ (Fin.last (L + 1))).1).transpose *ᵥ classContrast y k)))
        (t (Fin.last L)))
    (fun j pq ↦
      (hadamard ((posPartMatrix (θ j.castSucc.succ).1).transpose *ᵥ pq.1 +
          (negPartMatrix (θ j.castSucc.succ).1).transpose *ᵥ pq.2) (s j.castSucc),
        hadamard ((negPartMatrix (θ j.castSucc.succ).1).transpose *ᵥ pq.1 +
          (posPartMatrix (θ j.castSucc.succ).1).transpose *ᵥ pq.2) (t j.castSucc)))
    j

/-- Positive backward dual weight vector `p_ℓ(s, t)` at hidden-layer index `j : Fin (L + 1)`. -/
def dualWeightP {L : ℕ} (r : Fin (L + 3) → ℕ) (y k : Fin (r (Fin.last (L + 2))))
    (θ : (reluMLPSpec r).Parameters) (s t : GateTuple r) (j : Fin (L + 1)) :
    Fin (r j.castSucc.succ) → ℝ := (dualWeightPQ r y k θ s t j).1

/-- Negative backward dual weight vector `q_ℓ(s, t)` at hidden-layer index `j : Fin (L + 1)`. -/
def dualWeightQ {L : ℕ} (r : Fin (L + 3) → ℕ) (y k : Fin (r (Fin.last (L + 2))))
    (θ : (reluMLPSpec r).Parameters) (s t : GateTuple r) (j : Fin (L + 1)) :
    Fin (r j.castSucc.succ) → ℝ := (dualWeightPQ r y k θ s t j).2

/-- Output-layer initialization `p_{L+2}(s, t) = [(W^{L+2})ᵀ c_k]^+ ⊙ s_{L+2}`. -/
@[simp]
theorem dualWeightP_last {L : ℕ} (r : Fin (L + 3) → ℕ) (y k : Fin (r (Fin.last (L + 2))))
    (θ : (reluMLPSpec r).Parameters) (s t : GateTuple r) :
    dualWeightP r y k θ s t (Fin.last L) =
      hadamard (reluVec (((θ (Fin.last (L + 1))).1).transpose *ᵥ classContrast y k))
        (s (Fin.last L)) := by simp [dualWeightP, dualWeightPQ]

/-- Output-layer initialization `q_{L+2}(s, t) = [-(W^{L+2})ᵀ c_k]^+ ⊙ t_{L+2}`. -/
@[simp]
theorem dualWeightQ_last {L : ℕ} (r : Fin (L + 3) → ℕ) (y k : Fin (r (Fin.last (L + 2))))
    (θ : (reluMLPSpec r).Parameters) (s t : GateTuple r) :
    dualWeightQ r y k θ s t (Fin.last L) =
      hadamard (reluVec (-(((θ (Fin.last (L + 1))).1).transpose *ᵥ classContrast y k)))
        (t (Fin.last L)) := by simp [dualWeightQ, dualWeightPQ]

/-- Backward recurrence for `dualWeightP` from `j.succ` to `j.castSucc`. -/
@[simp]
theorem dualWeightP_castSucc {L : ℕ} (r : Fin (L + 3) → ℕ) (y k : Fin (r (Fin.last (L + 2))))
    (θ : (reluMLPSpec r).Parameters) (s t : GateTuple r) (j : Fin L) :
    dualWeightP r y k θ s t j.castSucc =
      hadamard
        ((posPartMatrix (θ j.castSucc.succ).1).transpose *ᵥ dualWeightP r y k θ s t j.succ +
          (negPartMatrix (θ j.castSucc.succ).1).transpose *ᵥ dualWeightQ r y k θ s t j.succ)
        (s j.castSucc) := by simp [dualWeightP, dualWeightQ, dualWeightPQ]

/-- Backward recurrence for `dualWeightQ` from `j.succ` to `j.castSucc`. -/
@[simp]
theorem dualWeightQ_castSucc {L : ℕ} (r : Fin (L + 3) → ℕ) (y k : Fin (r (Fin.last (L + 2))))
    (θ : (reluMLPSpec r).Parameters) (s t : GateTuple r) (j : Fin L) :
    dualWeightQ r y k θ s t j.castSucc =
      hadamard
        ((negPartMatrix (θ j.castSucc.succ).1).transpose *ᵥ dualWeightP r y k θ s t j.succ +
          (posPartMatrix (θ j.castSucc.succ).1).transpose *ᵥ dualWeightQ r y k θ s t j.succ)
        (t j.castSucc) := by simp [dualWeightP, dualWeightQ, dualWeightPQ]

private theorem dualWeightPQ_congr_ge {L : ℕ} (r : Fin (L + 3) → ℕ)
    (y k : Fin (r (Fin.last (L + 2)))) (θ : (reluMLPSpec r).Parameters)
    {s₁ s₂ t₁ t₂ : GateTuple r} {l : Fin (L + 1)}
    (hs : ∀ i, l ≤ i → s₁ i = s₂ i) (ht : ∀ i, l ≤ i → t₁ i = t₂ i) :
    ∀ j : Fin (L + 1), l ≤ j →
      dualWeightPQ r y k θ s₁ t₁ j = dualWeightPQ r y k θ s₂ t₂ j := by
  intro j; refine Fin.reverseInduction ?_ ?_ j
  · intro hlast
    refine Prod.ext ?_ ?_
    · change dualWeightP r y k θ s₁ t₁ (Fin.last L) = dualWeightP r y k θ s₂ t₂ (Fin.last L)
      rw [dualWeightP_last, dualWeightP_last, hs (Fin.last L) hlast]
    · change dualWeightQ r y k θ s₁ t₁ (Fin.last L) = dualWeightQ r y k θ s₂ t₂ (Fin.last L)
      rw [dualWeightQ_last, dualWeightQ_last, ht (Fin.last L) hlast]
  · intro i ih hle
    have hih := ih (hle.trans i.castSucc_le_succ)
    have hp : dualWeightP r y k θ s₁ t₁ i.succ = dualWeightP r y k θ s₂ t₂ i.succ :=
      congrArg Prod.fst hih
    have hq : dualWeightQ r y k θ s₁ t₁ i.succ = dualWeightQ r y k θ s₂ t₂ i.succ :=
      congrArg Prod.snd hih
    refine Prod.ext ?_ ?_
    · change dualWeightP r y k θ s₁ t₁ i.castSucc = dualWeightP r y k θ s₂ t₂ i.castSucc
      rw [dualWeightP_castSucc, dualWeightP_castSucc, hp, hq, hs i.castSucc hle]
    · change dualWeightQ r y k θ s₁ t₁ i.castSucc = dualWeightQ r y k θ s₂ t₂ i.castSucc
      rw [dualWeightQ_castSucc, dualWeightQ_castSucc, hp, hq, ht i.castSucc hle]

/-- Upper-tail gate independence of `dualWeightP`. -/
theorem dualWeightP_congr_ge {L : ℕ} (r : Fin (L + 3) → ℕ)
    (y k : Fin (r (Fin.last (L + 2)))) (θ : (reluMLPSpec r).Parameters)
    {s₁ s₂ t₁ t₂ : GateTuple r} {l j : Fin (L + 1)}
    (hs : ∀ i, l ≤ i → s₁ i = s₂ i) (ht : ∀ i, l ≤ i → t₁ i = t₂ i) (hlj : l ≤ j) :
    dualWeightP r y k θ s₁ t₁ j = dualWeightP r y k θ s₂ t₂ j :=
  congrArg Prod.fst (dualWeightPQ_congr_ge r y k θ hs ht j hlj)

/-- Upper-tail gate independence of `dualWeightQ`. -/
theorem dualWeightQ_congr_ge {L : ℕ} (r : Fin (L + 3) → ℕ)
    (y k : Fin (r (Fin.last (L + 2)))) (θ : (reluMLPSpec r).Parameters)
    {s₁ s₂ t₁ t₂ : GateTuple r} {l j : Fin (L + 1)}
    (hs : ∀ i, l ≤ i → s₁ i = s₂ i) (ht : ∀ i, l ≤ i → t₁ i = t₂ i) (hlj : l ≤ j) :
    dualWeightQ r y k θ s₁ t₁ j = dualWeightQ r y k θ s₂ t₂ j :=
  congrArg Prod.snd (dualWeightPQ_congr_ge r y k θ hs ht j hlj)

/-- Updating `s` and `t` at `j₀ < j` leaves `dualWeightP ... j` unchanged. -/
theorem dualWeightP_update_of_lt {L : ℕ} (r : Fin (L + 3) → ℕ)
    (y k : Fin (r (Fin.last (L + 2)))) (θ : (reluMLPSpec r).Parameters) (s t : GateTuple r)
    {j₀ j : Fin (L + 1)} (hlt : j₀ < j) (s₀ t₀ : Fin (r j₀.castSucc.succ) → ℝ) :
    dualWeightP r y k θ (Function.update s j₀ s₀) (Function.update t j₀ t₀) j =
      dualWeightP r y k θ s t j :=
  dualWeightP_congr_ge r y k θ (fun _ hi ↦ Function.update_of_ne (hlt.trans_le hi).ne' _ _)
    (fun _ hi ↦ Function.update_of_ne (hlt.trans_le hi).ne' _ _) le_rfl

/-- Updating `s` and `t` at `j₀ < j` leaves `dualWeightQ ... j` unchanged. -/
theorem dualWeightQ_update_of_lt {L : ℕ} (r : Fin (L + 3) → ℕ)
    (y k : Fin (r (Fin.last (L + 2)))) (θ : (reluMLPSpec r).Parameters) (s t : GateTuple r)
    {j₀ j : Fin (L + 1)} (hlt : j₀ < j) (s₀ t₀ : Fin (r j₀.castSucc.succ) → ℝ) :
    dualWeightQ r y k θ (Function.update s j₀ s₀) (Function.update t j₀ t₀) j =
      dualWeightQ r y k θ s t j :=
  dualWeightQ_congr_ge r y k θ (fun _ hi ↦ Function.update_of_ne (hlt.trans_le hi).ne' _ _)
    (fun _ hi ↦ Function.update_of_ne (hlt.trans_le hi).ne' _ _) le_rfl

private theorem dualWeightPQ_nonneg_ge {L : ℕ} (r : Fin (L + 3) → ℕ)
    (y k : Fin (r (Fin.last (L + 2)))) (θ : (reluMLPSpec r).Parameters)
    {s t : GateTuple r} {l : Fin (L + 1)}
    (hst : ∀ i, l ≤ i →
      s i ∈ unitBox (Fin (r i.castSucc.succ)) ∧ t i ∈ unitBox (Fin (r i.castSucc.succ))) :
    ∀ j : Fin (L + 1), l ≤ j → ∀ m : Fin (r j.castSucc.succ),
      0 ≤ dualWeightP r y k θ s t j m ∧ 0 ≤ dualWeightQ r y k θ s t j m := by
  intro j; refine Fin.reverseInduction ?_ ?_ j
  · intro hlast m
    obtain ⟨hsL, htL⟩ := hst (Fin.last L) hlast
    rw [mem_unitBox_iff] at hsL htL
    rw [dualWeightP_last, dualWeightQ_last, hadamard_apply, hadamard_apply]
    exact ⟨mul_nonneg (reluVec_nonneg _ m) (hsL m).1, mul_nonneg (reluVec_nonneg _ m) (htL m).1⟩
  · intro i ih hle m
    have hih := ih (hle.trans i.castSucc_le_succ)
    obtain ⟨hsi, hti⟩ := hst i.castSucc hle
    rw [mem_unitBox_iff] at hsi hti
    rw [dualWeightP_castSucc, dualWeightQ_castSucc, hadamard_apply, hadamard_apply]
    have hmul_nn : ∀ (M : Matrix (Fin (r i.succ.castSucc.succ))
        (Fin (r i.castSucc.castSucc.succ)) ℝ), (∀ a b, 0 ≤ M a b) →
        ∀ (v : Fin (r i.succ.castSucc.succ) → ℝ), (∀ a, 0 ≤ v a) → 0 ≤ (M.transpose *ᵥ v) m := by
      intro M hM v hv; simp only [mulVec, dotProduct, transpose_apply]
      exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hM a m) (hv a)
    exact ⟨mul_nonneg (add_nonneg (hmul_nn _ (posPartMatrix_nonneg _) _ fun a ↦ (hih a).1)
        (hmul_nn _ (negPartMatrix_nonneg _) _ fun a ↦ (hih a).2)) (hsi m).1,
      mul_nonneg (add_nonneg (hmul_nn _ (negPartMatrix_nonneg _) _ fun a ↦ (hih a).1)
        (hmul_nn _ (posPartMatrix_nonneg _) _ fun a ↦ (hih a).2)) (hti m).1⟩

/-- Nonnegativity of `dualWeightP` at layer `j ≥ l` when gates at layers `≥ l` lie in `unitBox`. -/
theorem dualWeightP_nonneg {L : ℕ} (r : Fin (L + 3) → ℕ)
    (y k : Fin (r (Fin.last (L + 2)))) (θ : (reluMLPSpec r).Parameters)
    {s t : GateTuple r} {l j : Fin (L + 1)}
    (hst : ∀ i, l ≤ i →
      s i ∈ unitBox (Fin (r i.castSucc.succ)) ∧ t i ∈ unitBox (Fin (r i.castSucc.succ)))
    (hlj : l ≤ j) (m : Fin (r j.castSucc.succ)) :
    0 ≤ dualWeightP r y k θ s t j m := (dualWeightPQ_nonneg_ge r y k θ hst j hlj m).1

/-- Nonnegativity of `dualWeightQ` at layer `j ≥ l` when gates at layers `≥ l` lie in `unitBox`. -/
theorem dualWeightQ_nonneg {L : ℕ} (r : Fin (L + 3) → ℕ)
    (y k : Fin (r (Fin.last (L + 2)))) (θ : (reluMLPSpec r).Parameters)
    {s t : GateTuple r} {l j : Fin (L + 1)}
    (hst : ∀ i, l ≤ i →
      s i ∈ unitBox (Fin (r i.castSucc.succ)) ∧ t i ∈ unitBox (Fin (r i.castSucc.succ)))
    (hlj : l ≤ j) (m : Fin (r j.castSucc.succ)) :
    0 ≤ dualWeightQ r y k θ s t j m := (dualWeightPQ_nonneg_ge r y k θ hst j hlj m).2

/-- Cumulative upper-tail bias sum `R_ℓ(s, t) = ∑_{ℓ' = ℓ}^{L+1} (p_{ℓ'+1} - q_{ℓ'+1})ᵀ b^{ℓ'}`
for `ℓ = l.val + 2` (`l : Fin (L + 1)`). -/
def biasSumR {L : ℕ} (r : Fin (L + 3) → ℕ) (y k : Fin (r (Fin.last (L + 2))))
    (θ : (reluMLPSpec r).Parameters) (s t : GateTuple r) (l : Fin (L + 1)) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ l ≤ j.castSucc),
    dotProduct (dualWeightP r y k θ s t j.succ - dualWeightQ r y k θ s t j.succ)
      (θ j.castSucc.succ).2

/-- At `Fin.last L`, `biasSumR` has empty summation range and vanishes. -/
@[simp]
theorem biasSumR_last {L : ℕ} (r : Fin (L + 3) → ℕ) (y k : Fin (r (Fin.last (L + 2))))
    (θ : (reluMLPSpec r).Parameters) (s t : GateTuple r) :
    biasSumR r y k θ s t (Fin.last L) = 0 := by
  dsimp only [biasSumR]; convert Finset.sum_empty; ext j; simp

/-- Stepwise backward recurrence `R_{j+2}(s, t) = (p_{j+3} - q_{j+3})ᵀ b^{j+2} + R_{j+3}(s, t)`. -/
theorem biasSumR_castSucc {L : ℕ} (r : Fin (L + 3) → ℕ) (y k : Fin (r (Fin.last (L + 2))))
    (θ : (reluMLPSpec r).Parameters) (s t : GateTuple r) (j₀ : Fin L) :
    biasSumR r y k θ s t j₀.castSucc =
      dotProduct (dualWeightP r y k θ s t j₀.succ - dualWeightQ r y k θ s t j₀.succ)
        (θ j₀.castSucc.succ).2 + biasSumR r y k θ s t j₀.succ := by
  dsimp only [biasSumR]
  have hset : Finset.univ.filter (fun j : Fin L ↦ j₀.castSucc ≤ j.castSucc) =
      insert j₀ (Finset.univ.filter (fun j : Fin L ↦ j₀.succ ≤ j.castSucc)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
      Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert (by simp [Fin.le_def])]

/-- `biasSumR r y k θ s t l` depends only on gate coordinates strictly above `l` (`l < i`). -/
theorem biasSumR_congr_gt {L : ℕ} (r : Fin (L + 3) → ℕ) (y k : Fin (r (Fin.last (L + 2))))
    (θ : (reluMLPSpec r).Parameters) {s₁ s₂ t₁ t₂ : GateTuple r} {l : Fin (L + 1)}
    (hs : ∀ i, l < i → s₁ i = s₂ i) (ht : ∀ i, l < i → t₁ i = t₂ i) :
    biasSumR r y k θ s₁ t₁ l = biasSumR r y k θ s₂ t₂ l := by
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hlt : l < j.succ := lt_of_le_of_lt (Finset.mem_filter.mp hj).2 j.castSucc_lt_succ
  rw [dualWeightP_congr_ge r y k θ (l := j.succ) (fun i hi ↦ hs i (hlt.trans_le hi))
      (fun i hi ↦ ht i (hlt.trans_le hi)) le_rfl,
    dualWeightQ_congr_ge r y k θ (l := j.succ) (fun i hi ↦ hs i (hlt.trans_le hi))
      (fun i hi ↦ ht i (hlt.trans_le hi)) le_rfl]

/-- Full hidden-bias sum `R_1(s, t) = ∑_{ℓ'=1}^{L+1} (p_{ℓ'+1}(s, t) - q_{ℓ'+1}(s, t))ᵀ b^{ℓ'}`. -/
def biasSumROne {L : ℕ} (r : Fin (L + 3) → ℕ) (y k : Fin (r (Fin.last (L + 2))))
    (θ : (reluMLPSpec r).Parameters) (s t : GateTuple r) : ℝ :=
  ∑ j : Fin (L + 1),
    dotProduct (dualWeightP r y k θ s t j - dualWeightQ r y k θ s t j) (θ j.castSucc).2

/-- Decomposition `R_1(s, t) = (p_2(s, t) - q_2(s, t))ᵀ b^1 + R_2(s, t)`. -/
theorem biasSumROne_eq {L : ℕ} (r : Fin (L + 3) → ℕ) (y k : Fin (r (Fin.last (L + 2))))
    (θ : (reluMLPSpec r).Parameters) (s t : GateTuple r) :
    biasSumROne r y k θ s t =
      dotProduct (dualWeightP r y k θ s t 0 - dualWeightQ r y k θ s t 0) (θ 0).2 +
        biasSumR r y k θ s t 0 := by
  dsimp only [biasSumROne, biasSumR]; rw [Fin.sum_univ_succ]
  have huniv : Finset.univ.filter (fun j : Fin L ↦ (0 : Fin (L + 1)) ≤ j.castSucc) =
      Finset.univ := by ext j; simp
  rw [huniv]; rfl

/-! ### Iterated unit-box saddle operator and multi-layer decomposition -/

/-- Single-layer unit-box saddle operator `sup_{s_j ∈ [0, 1]} inf_{t_j ∈ [0, 1]}`. -/
noncomputable def layerBoxSaddle {L : ℕ} (r : Fin (L + 3) → ℕ) (j : Fin (L + 1))
    (Φ : GateTuple r → GateTuple r → ℝ) (s t : GateTuple r) : ℝ :=
  sSup ((fun s_j ↦ sInf ((fun t_j ↦
    Φ (Function.update s j s_j) (Function.update t j t_j)) ''
      unitBox (Fin (r j.castSucc.succ)))) '' unitBox (Fin (r j.castSucc.succ)))

/-- Evaluation of `layerBoxSaddle`. -/
@[simp, grind =]
theorem layerBoxSaddle_apply {L : ℕ} (r : Fin (L + 3) → ℕ) (j : Fin (L + 1))
    (Φ : GateTuple r → GateTuple r → ℝ) (s t : GateTuple r) :
    layerBoxSaddle r j Φ s t =
      sSup ((fun s_j ↦ sInf ((fun t_j ↦
        Φ (Function.update s j s_j) (Function.update t j t_j)) ''
          unitBox (Fin (r j.castSucc.succ)))) '' unitBox (Fin (r j.castSucc.succ))) := by rfl

/-- Iterated unit-box saddle operator from the output layer down to `l : Fin (L + 1)`. -/
noncomputable def iteratedBoxSaddle {L : ℕ} (r : Fin (L + 3) → ℕ) (l : Fin (L + 1)) :
    (GateTuple r → GateTuple r → ℝ) → GateTuple r → GateTuple r → ℝ :=
  Fin.reverseInduction
    (fun Φ ↦ layerBoxSaddle r (Fin.last L) Φ)
    (fun j S_succ Φ ↦ S_succ (layerBoxSaddle r j.castSucc Φ))
    l

/-- At `Fin.last L`, `iteratedBoxSaddle` applies `layerBoxSaddle` once at the top layer. -/
@[simp]
theorem iteratedBoxSaddle_last {L : ℕ} (r : Fin (L + 3) → ℕ)
    (Φ : GateTuple r → GateTuple r → ℝ) (s t : GateTuple r) :
    iteratedBoxSaddle r (Fin.last L) Φ s t = layerBoxSaddle r (Fin.last L) Φ s t := by
  simp [iteratedBoxSaddle]

/-- Stepwise nesting of `iteratedBoxSaddle` from `j.succ` to `j.castSucc`. -/
@[simp]
theorem iteratedBoxSaddle_castSucc {L : ℕ} (r : Fin (L + 3) → ℕ) (j : Fin L)
    (Φ : GateTuple r → GateTuple r → ℝ) (s t : GateTuple r) :
    iteratedBoxSaddle r j.castSucc Φ s t =
      iteratedBoxSaddle r j.succ (layerBoxSaddle r j.castSucc Φ) s t := by
  simp [iteratedBoxSaddle]

private theorem layerBoxSaddle_abs_le {L : ℕ} (r : Fin (L + 3) → ℕ) (j : Fin (L + 1))
    {Φ : GateTuple r → GateTuple r → ℝ} {B : ℝ}
    (hB : ∀ s ∈ multiUnitBox r, ∀ t ∈ multiUnitBox r, |Φ s t| ≤ B) :
    ∀ s ∈ multiUnitBox r, ∀ t ∈ multiUnitBox r, |layerBoxSaddle r j Φ s t| ≤ B := by
  intro s hs t ht
  have hinf : ∀ s_j ∈ unitBox (Fin (r j.castSucc.succ)),
      -B ≤ sInf ((fun t_j ↦ Φ (Function.update s j s_j) (Function.update t j t_j)) ''
          unitBox (Fin (r j.castSucc.succ))) ∧
        sInf ((fun t_j ↦ Φ (Function.update s j s_j) (Function.update t j t_j)) ''
          unitBox (Fin (r j.castSucc.succ))) ≤ B := by
    intro s_j hs_j
    have hs' := update_mem_multiUnitBox hs j hs_j
    have hlow : BddBelow ((fun t_j ↦ Φ (Function.update s j s_j)
        (Function.update t j t_j)) '' unitBox (Fin (r j.castSucc.succ))) :=
      ⟨-B, fun _ ⟨t_j, ht_j, h⟩ ↦ h ▸ neg_le_of_abs_le
        (hB _ hs' _ (update_mem_multiUnitBox ht j ht_j))⟩
    exact ⟨le_csInf (Set.Nonempty.image _ (nonempty_unitBox _)) fun _ ⟨t_j, ht_j, h⟩ ↦
        h ▸ neg_le_of_abs_le (hB _ hs' _ (update_mem_multiUnitBox ht j ht_j)),
      (csInf_le hlow ⟨0, zero_mem_unitBox _, rfl⟩).trans
        ((le_abs_self _).trans (hB _ hs' _ (update_mem_multiUnitBox ht j (zero_mem_unitBox _))))⟩
  have hup : BddAbove ((fun s_j ↦ sInf ((fun t_j ↦
      Φ (Function.update s j s_j) (Function.update t j t_j)) ''
        unitBox (Fin (r j.castSucc.succ)))) '' unitBox (Fin (r j.castSucc.succ))) :=
    ⟨B, fun _ ⟨s_j, hs_j, h⟩ ↦ h ▸ (hinf s_j hs_j).2⟩
  rw [layerBoxSaddle_apply, abs_le]
  exact ⟨(hinf 0 (zero_mem_unitBox _)).1.trans (le_csSup hup ⟨0, zero_mem_unitBox _, rfl⟩),
    csSup_le (Set.Nonempty.image _ (nonempty_unitBox _)) fun _ ⟨s_j, hs_j, h⟩ ↦
      h ▸ (hinf s_j hs_j).2⟩

private theorem layerBoxSaddle_mono {L : ℕ} (r : Fin (L + 3) → ℕ) (j : Fin (L + 1))
    {Φ₁ Φ₂ : GateTuple r → GateTuple r → ℝ} {B₁ B₂ : ℝ}
    (hB₁ : ∀ s ∈ multiUnitBox r, ∀ t ∈ multiUnitBox r, |Φ₁ s t| ≤ B₁)
    (hB₂ : ∀ s ∈ multiUnitBox r, ∀ t ∈ multiUnitBox r, |Φ₂ s t| ≤ B₂)
    (hle : ∀ s ∈ multiUnitBox r, ∀ t ∈ multiUnitBox r, Φ₁ s t ≤ Φ₂ s t) :
    ∀ s ∈ multiUnitBox r, ∀ t ∈ multiUnitBox r,
      layerBoxSaddle r j Φ₁ s t ≤ layerBoxSaddle r j Φ₂ s t := by
  intro s hs t ht
  have hbdd₂ : BddAbove ((fun s_j ↦ sInf ((fun t_j ↦
      Φ₂ (Function.update s j s_j) (Function.update t j t_j)) ''
        unitBox (Fin (r j.castSucc.succ)))) '' unitBox (Fin (r j.castSucc.succ))) :=
    ⟨B₂, fun _ ⟨s_j, hs_j, h⟩ ↦ h ▸ by
      have hs' := update_mem_multiUnitBox hs j hs_j
      have hlow : BddBelow ((fun t_j ↦ Φ₂ (Function.update s j s_j)
          (Function.update t j t_j)) '' unitBox (Fin (r j.castSucc.succ))) :=
        ⟨-B₂, fun _ ⟨t_j, ht_j, h'⟩ ↦ h' ▸ neg_le_of_abs_le
          (hB₂ _ hs' _ (update_mem_multiUnitBox ht j ht_j))⟩
      exact (csInf_le hlow ⟨0, zero_mem_unitBox _, rfl⟩).trans
        ((le_abs_self _).trans (hB₂ _ hs' _ (update_mem_multiUnitBox ht j (zero_mem_unitBox _))))⟩
  rw [layerBoxSaddle_apply, layerBoxSaddle_apply]
  refine csSup_le (Set.Nonempty.image _ (nonempty_unitBox _)) fun _ ⟨s_j, hs_j, h⟩ ↦ h ▸ ?_
  have hs' := update_mem_multiUnitBox hs j hs_j
  refine (le_csInf (Set.Nonempty.image _ (nonempty_unitBox _)) ?_).trans
    (le_csSup hbdd₂ ⟨s_j, hs_j, rfl⟩)
  rintro _ ⟨t_j, ht_j, rfl⟩
  have hlow₁ : BddBelow ((fun t_j' ↦ Φ₁ (Function.update s j s_j)
      (Function.update t j t_j')) '' unitBox (Fin (r j.castSucc.succ))) :=
    ⟨-B₁, fun _ ⟨t_j', ht_j', h'⟩ ↦ h' ▸ neg_le_of_abs_le
      (hB₁ _ hs' _ (update_mem_multiUnitBox ht j ht_j'))⟩
  exact (csInf_le hlow₁ ⟨t_j, ht_j, rfl⟩).trans (hle _ hs' _ (update_mem_multiUnitBox ht j ht_j))

/-- Monotonicity of `iteratedBoxSaddle` on objectives bounded over `multiUnitBox r`. -/
theorem iteratedBoxSaddle_mono {L : ℕ} (r : Fin (L + 3) → ℕ) (l : Fin (L + 1))
    {Φ₁ Φ₂ : GateTuple r → GateTuple r → ℝ}
    (hB₁ : ∃ B₁ : ℝ, ∀ s ∈ multiUnitBox r, ∀ t ∈ multiUnitBox r, |Φ₁ s t| ≤ B₁)
    (hB₂ : ∃ B₂ : ℝ, ∀ s ∈ multiUnitBox r, ∀ t ∈ multiUnitBox r, |Φ₂ s t| ≤ B₂)
    (hle : ∀ s ∈ multiUnitBox r, ∀ t ∈ multiUnitBox r, Φ₁ s t ≤ Φ₂ s t)
    {s t : GateTuple r} (hs : s ∈ multiUnitBox r) (ht : t ∈ multiUnitBox r) :
    iteratedBoxSaddle r l Φ₁ s t ≤ iteratedBoxSaddle r l Φ₂ s t := by
  induction l using Fin.reverseInduction generalizing Φ₁ Φ₂ s t with
  | last =>
    obtain ⟨B₁, hB₁⟩ := hB₁; obtain ⟨B₂, hB₂⟩ := hB₂
    rw [iteratedBoxSaddle_last, iteratedBoxSaddle_last]
    exact layerBoxSaddle_mono r (Fin.last L) hB₁ hB₂ hle s hs t ht
  | cast j ih =>
    obtain ⟨B₁, hB₁⟩ := hB₁; obtain ⟨B₂, hB₂⟩ := hB₂
    rw [iteratedBoxSaddle_castSucc, iteratedBoxSaddle_castSucc]
    exact ih ⟨B₁, layerBoxSaddle_abs_le r j.castSucc hB₁⟩
      ⟨B₂, layerBoxSaddle_abs_le r j.castSucc hB₂⟩
      (layerBoxSaddle_mono r j.castSucc hB₁ hB₂ hle) hs ht

private theorem isBounded_image_preActivation {L : ℕ} (r : Fin (L + 3) → ℕ)
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ) {U : Set (Fin (r 0) → ℝ)}
    (hU_bdd : Bornology.IsBounded U) (i : Fin (L + 2)) :
    Bornology.IsBounded ((fun δ ↦ preActivation r θ (x + δ) i) '' U) := by
  induction i using Fin.induction with
  | zero =>
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hU_bdd
    let W₀ : Matrix (Fin (r 1)) (Fin (r 0)) ℝ := (θ 0).1
    let b₀ : Fin (r 1) → ℝ := (θ 0).2
    let S₀ : ℝ := ∑ m : Fin (r 1), ∑ n : Fin (r 0), |W₀ m n|
    have hS₀ : 0 ≤ S₀ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [isBounded_iff_forall_norm_le]
    refine ⟨S₀ * (‖x‖ + max R 0) + ‖b₀‖, ?_⟩
    rintro _ ⟨δ, hδ, rfl⟩
    dsimp only; rw [preActivation_zero]
    change ‖W₀ *ᵥ (x + δ) + b₀‖ ≤ S₀ * (‖x‖ + max R 0) + ‖b₀‖
    exact (norm_add_le _ _).trans (add_le_add ((norm_mulVec_le W₀ _).trans
      (mul_le_mul_of_nonneg_left ((norm_add_le x δ).trans
        (add_le_add le_rfl ((hR δ hδ).trans (le_max_left R 0)))) hS₀)) le_rfl)
  | succ j ih =>
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp ih
    let Wⱼ : Matrix (Fin (r j.succ.succ)) (Fin (r j.castSucc.succ)) ℝ := (θ j.succ).1
    let bⱼ : Fin (r j.succ.succ) → ℝ := (θ j.succ).2
    let Sⱼ : ℝ := ∑ m, ∑ n, |Wⱼ m n|
    have hSⱼ : 0 ≤ Sⱼ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [isBounded_iff_forall_norm_le]
    refine ⟨Sⱼ * max C 0 + ‖bⱼ‖, ?_⟩
    rintro _ ⟨δ, hδ, rfl⟩
    dsimp only; rw [preActivation_succ]
    change ‖Wⱼ *ᵥ reluVec (preActivation r θ (x + δ) j.castSucc) + bⱼ‖ ≤ Sⱼ * max C 0 + ‖bⱼ‖
    exact (norm_add_le _ _).trans (add_le_add ((norm_mulVec_le Wⱼ _).trans
      (mul_le_mul_of_nonneg_left ((norm_reluVec_le _).trans
        ((hC _ ⟨δ, hδ, rfl⟩).trans (le_max_left C 0))) hSⱼ)) le_rfl)

private theorem exists_dualWeightPQ_norm_le {L : ℕ} (r : Fin (L + 3) → ℕ)
    (y k : Fin (r (Fin.last (L + 2)))) (θ : (reluMLPSpec r).Parameters) (j : Fin (L + 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ multiUnitBox r, ∀ t ∈ multiUnitBox r,
      ‖dualWeightP r y k θ s t j‖ ≤ M ∧ ‖dualWeightQ r y k θ s t j‖ ≤ M := by
  refine Fin.reverseInduction ?_ ?_ j
  · let u : Fin (r (Fin.last L).castSucc.succ) → ℝ :=
      ((θ (Fin.last (L + 1))).1).transpose *ᵥ classContrast y k
    refine ⟨‖reluVec u‖ + ‖reluVec (-u)‖, by positivity, fun s hs t ht ↦ ?_⟩
    rw [dualWeightP_last, dualWeightQ_last]
    exact ⟨(norm_hadamard_unitBox_le _ (mem_multiUnitBox_iff.mp hs _)).trans
        (le_add_of_nonneg_right (norm_nonneg _)),
      (norm_hadamard_unitBox_le _ (mem_multiUnitBox_iff.mp ht _)).trans
        (le_add_of_nonneg_left (norm_nonneg _))⟩
  · intro i ⟨M₀, hM₀_nn, hM₀⟩
    let W : Matrix (Fin (r i.succ.castSucc.succ)) (Fin (r i.castSucc.castSucc.succ)) ℝ :=
      (θ i.castSucc.succ).1
    let Spos := ∑ m, ∑ n, |(posPartMatrix W).transpose m n|
    let Sneg := ∑ m, ∑ n, |(negPartMatrix W).transpose m n|
    have hSpos : 0 ≤ Spos := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hSneg : 0 ≤ Sneg := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine ⟨(Spos + Sneg) * M₀, mul_nonneg (add_nonneg hSpos hSneg) hM₀_nn, fun s hs t ht ↦ ?_⟩
    obtain ⟨hp, hq⟩ := hM₀ s hs t ht
    rw [dualWeightP_castSucc, dualWeightQ_castSucc]
    refine ⟨(norm_hadamard_unitBox_le _ (mem_multiUnitBox_iff.mp hs _)).trans ?_,
      (norm_hadamard_unitBox_le _ (mem_multiUnitBox_iff.mp ht _)).trans ?_⟩
    · have h1 := (norm_mulVec_le (posPartMatrix W).transpose _).trans
        (mul_le_mul_of_nonneg_left hp hSpos)
      have h2 := (norm_mulVec_le (negPartMatrix W).transpose _).trans
        (mul_le_mul_of_nonneg_left hq hSneg)
      linarith [norm_add_le ((posPartMatrix W).transpose *ᵥ dualWeightP r y k θ s t i.succ)
        ((negPartMatrix W).transpose *ᵥ dualWeightQ r y k θ s t i.succ),
        show Spos * M₀ + Sneg * M₀ = (Spos + Sneg) * M₀ by ring]
    · have h1 := (norm_mulVec_le (negPartMatrix W).transpose _).trans
        (mul_le_mul_of_nonneg_left hp hSneg)
      have h2 := (norm_mulVec_le (posPartMatrix W).transpose _).trans
        (mul_le_mul_of_nonneg_left hq hSpos)
      linarith [norm_add_le ((negPartMatrix W).transpose *ᵥ dualWeightP r y k θ s t i.succ)
        ((posPartMatrix W).transpose *ᵥ dualWeightQ r y k θ s t i.succ),
        show Sneg * M₀ + Spos * M₀ = (Spos + Sneg) * M₀ by ring]

private theorem exists_biasSumR_abs_le {L : ℕ} (r : Fin (L + 3) → ℕ)
    (y k : Fin (r (Fin.last (L + 2)))) (θ : (reluMLPSpec r).Parameters) (l : Fin (L + 1)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ multiUnitBox r, ∀ t ∈ multiUnitBox r,
      |biasSumR r y k θ s t l| ≤ B := by
  choose M hM_nn hM using exists_dualWeightPQ_norm_le r y k θ
  refine ⟨∑ j : Fin L, (r j.succ.castSucc.succ : ℝ) * (2 * M j.succ) *
      ‖(θ j.castSucc.succ).2‖, Finset.sum_nonneg fun j _ ↦ mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (by linarith [hM_nn j.succ])) (norm_nonneg _),
      fun s hs t ht ↦ ?_⟩
  dsimp only [biasSumR]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
  refine (abs_dotProduct_le_card_mul_norm _ _).trans ?_
  rw [Fintype.card_fin]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    (norm_nonneg _)
  linarith [norm_sub_le (dualWeightP r y k θ s t j.succ) (dualWeightQ r y k θ s t j.succ),
    (hM j.succ s hs t ht).1, (hM j.succ s hs t ht).2]

/-- Inner perturbation supremum objective at layer `l : Fin (L + 1)` in the multi-layer saddle
decomposition. -/
noncomputable def theorem3InnerObj {L : ℕ} (r : Fin (L + 3) → ℕ)
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ)
    (y k : Fin (r (Fin.last (L + 2)))) (U : Set (Fin (r 0) → ℝ)) (l : Fin (L + 1))
    (s t : GateTuple r) : ℝ :=
  sSup ((fun δ ↦ dotProduct (dualWeightP r y k θ s t l - dualWeightQ r y k θ s t l)
      (preActivation r θ (x + δ) l.castSucc) +
    biasSumR r y k θ s t l +
    dotProduct (classContrast y k) (θ (Fin.last (L + 1))).2) '' U)

/-- Evaluation of `theorem3InnerObj`. -/
@[simp, grind =]
theorem theorem3InnerObj_apply {L : ℕ} (r : Fin (L + 3) → ℕ)
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ)
    (y k : Fin (r (Fin.last (L + 2)))) (U : Set (Fin (r 0) → ℝ)) (l : Fin (L + 1))
    (s t : GateTuple r) :
    theorem3InnerObj r θ x y k U l s t =
      sSup ((fun δ ↦ dotProduct (dualWeightP r y k θ s t l - dualWeightQ r y k θ s t l)
          (preActivation r θ (x + δ) l.castSucc) +
        biasSumR r y k θ s t l +
        dotProduct (classContrast y k) (θ (Fin.last (L + 1))).2) '' U) := by rfl

private theorem exists_theorem3InnerObj_abs_le {L : ℕ} (r : Fin (L + 3) → ℕ)
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ)
    (y k : Fin (r (Fin.last (L + 2)))) {U : Set (Fin (r 0) → ℝ)}
    (hU_ne : U.Nonempty) (hU_bdd : Bornology.IsBounded U) (l : Fin (L + 1)) :
    ∃ B : ℝ, ∀ s ∈ multiUnitBox r, ∀ t ∈ multiUnitBox r,
      |theorem3InnerObj r θ x y k U l s t| ≤ B := by
  obtain ⟨M, hM_nn, hM⟩ := exists_dualWeightPQ_norm_le r y k θ l
  obtain ⟨BR, _, hBR⟩ := exists_biasSumR_abs_le r y k θ l
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_image_preActivation r θ x hU_bdd l.castSucc)
  let B : ℝ := (r l.castSucc.succ : ℝ) * (2 * M) * max C 0 + BR +
    |dotProduct (classContrast y k) (θ (Fin.last (L + 1))).2|
  refine ⟨B, fun s hs t ht ↦ ?_⟩
  have hpt : ∀ δ ∈ U, |dotProduct (dualWeightP r y k θ s t l - dualWeightQ r y k θ s t l)
      (preActivation r θ (x + δ) l.castSucc) + biasSumR r y k θ s t l +
      dotProduct (classContrast y k) (θ (Fin.last (L + 1))).2| ≤ B := by
    intro δ hδ
    have hd : ‖dualWeightP r y k θ s t l - dualWeightQ r y k θ s t l‖ ≤ 2 * M := by
      linarith [norm_sub_le (dualWeightP r y k θ s t l) (dualWeightQ r y k θ s t l),
        (hM s hs t ht).1, (hM s hs t ht).2]
    have hdot : |dotProduct (dualWeightP r y k θ s t l - dualWeightQ r y k θ s t l)
        (preActivation r θ (x + δ) l.castSucc)| ≤
        (r l.castSucc.succ : ℝ) * (2 * M) * max C 0 := by
      refine (abs_dotProduct_le_card_mul_norm _ _).trans ?_
      rw [Fintype.card_fin]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))
        ((hC _ ⟨δ, hδ, rfl⟩).trans (le_max_left C 0)) (norm_nonneg _) (by positivity)
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add hdot (hBR s hs t ht)) le_rfl)
  have ⟨δ₀, hδ₀⟩ := hU_ne
  have hbdd : BddAbove ((fun δ ↦
      dotProduct (dualWeightP r y k θ s t l - dualWeightQ r y k θ s t l)
        (preActivation r θ (x + δ) l.castSucc) +
      biasSumR r y k θ s t l +
      dotProduct (classContrast y k) (θ (Fin.last (L + 1))).2) '' U) :=
    ⟨B, fun _ ⟨δ, hδ, h⟩ ↦ h ▸ (le_abs_self _).trans (hpt δ hδ)⟩
  rw [theorem3InnerObj_apply, abs_le]
  exact ⟨(neg_le_of_abs_le (hpt δ₀ hδ₀)).trans (le_csSup hbdd ⟨δ₀, hδ₀, rfl⟩),
    csSup_le (Set.Nonempty.image _ hU_ne) fun _ ⟨δ, hδ, h⟩ ↦ h ▸ (le_abs_self _).trans (hpt δ hδ)⟩

private theorem saddle_shift_const {ι α : Type*} [Fintype ι] {U : Set α} (hU_ne : U.Nonempty)
    {z : α → (ι → ℝ)} (hz_bdd : Bornology.IsBounded (z '' U)) (wPos wNeg : ι → ℝ) (c : ℝ) :
    sSup ((fun s_j ↦ sInf ((fun t_j ↦
        sSup ((fun δ ↦ dotProduct (hadamard wPos s_j - hadamard wNeg t_j) (z δ)) '' U)) ''
          unitBox ι)) '' unitBox ι) + c =
      sSup ((fun s_j ↦ sInf ((fun t_j ↦
        sSup ((fun δ ↦ dotProduct (hadamard wPos s_j - hadamard wNeg t_j) (z δ) + c) '' U)) ''
          unitBox ι)) '' unitBox ι) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hz_bdd
  let B : ℝ := Fintype.card ι * (‖wPos‖ + ‖wNeg‖) * max R 0
  have hpt : ∀ s_j ∈ unitBox ι, ∀ t_j ∈ unitBox ι, ∀ δ ∈ U,
      |dotProduct (hadamard wPos s_j - hadamard wNeg t_j) (z δ)| ≤ B := fun s_j hs_j t_j ht_j δ hδ ↦
    (abs_dotProduct_le_card_mul_norm _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (norm_hadamard_unitBox_le wPos hs_j)
        (norm_hadamard_unitBox_le wNeg ht_j))) (Nat.cast_nonneg _))
      ((hR _ ⟨δ, hδ, rfl⟩).trans (le_max_left R 0)) (norm_nonneg _) (by positivity))
  have ⟨δ₀, hδ₀⟩ := hU_ne
  have hF_bdd : ∀ s_j ∈ unitBox ι, ∀ t_j ∈ unitBox ι,
      BddAbove ((fun δ ↦ dotProduct (hadamard wPos s_j - hadamard wNeg t_j) (z δ)) '' U) :=
    fun s_j hs_j t_j ht_j ↦ ⟨B, fun _ ⟨δ, hδ, h⟩ ↦
      h ▸ (le_abs_self _).trans (hpt s_j hs_j t_j ht_j δ hδ)⟩
  have hG_low : ∀ s_j ∈ unitBox ι, BddBelow ((fun t_j ↦
      sSup ((fun δ ↦ dotProduct (hadamard wPos s_j - hadamard wNeg t_j) (z δ)) '' U)) ''
        unitBox ι) :=
    fun s_j hs_j ↦ ⟨-B, fun _ ⟨t_j, ht_j, h⟩ ↦ h ▸ (neg_le_of_abs_le
      (hpt s_j hs_j t_j ht_j δ₀ hδ₀)).trans (le_csSup (hF_bdd s_j hs_j t_j ht_j) ⟨δ₀, hδ₀, rfl⟩)⟩
  have hH_up : BddAbove ((fun s_j ↦ sInf ((fun t_j ↦
      sSup ((fun δ ↦ dotProduct (hadamard wPos s_j - hadamard wNeg t_j) (z δ)) '' U)) ''
        unitBox ι)) '' unitBox ι) :=
    ⟨B, fun _ ⟨s_j, hs_j, h⟩ ↦ h ▸ (csInf_le (hG_low s_j hs_j) ⟨0, zero_mem_unitBox ι, rfl⟩).trans
      (csSup_le (Set.Nonempty.image _ hU_ne) fun _ ⟨δ, hδ, h'⟩ ↦
        h' ▸ (le_abs_self _).trans (hpt s_j hs_j 0 (zero_mem_unitBox ι) δ hδ))⟩
  rw [← sSup_image_add_const (nonempty_unitBox ι) hH_up c]
  refine (Set.image_congr fun s_j hs_j ↦ ?_) ▸ rfl
  rw [← sInf_image_add_const (nonempty_unitBox ι) (hG_low s_j hs_j) c]
  refine (Set.image_congr fun t_j ht_j ↦ ?_) ▸ rfl
  exact (sSup_image_add_const hU_ne (hF_bdd s_j hs_j t_j ht_j) c).symm

/-- Multi-layer class-margin saddle upper bound over any nonempty bounded perturbation set `U` at
any intermediate hidden layer `l : Fin (L + 1)` (`2 ≤ ℓ ≤ L + 2`). -/
theorem theorem3_multilayer_decomposition {L : ℕ} (r : Fin (L + 3) → ℕ)
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ)
    (y k : Fin (r (Fin.last (L + 2)))) {U : Set (Fin (r 0) → ℝ)}
    (hU_ne : U.Nonempty) (hU_bdd : Bornology.IsBounded U) (l : Fin (L + 1)) :
    sSup ((fun δ ↦ dotProduct (classContrast y k) (networkOutput r θ (x + δ))) '' U) ≤
      iteratedBoxSaddle r l (theorem3InnerObj r θ x y k U l) 0 0 := by
  refine Fin.reverseInduction ?_ ?_ l
  · let z : (Fin (r 0) → ℝ) → Fin (r (Fin.last L).castSucc.succ) → ℝ :=
      fun δ ↦ preActivation r θ (x + δ) (Fin.last L).castSucc
    let wPos : Fin (r (Fin.last L).castSucc.succ) → ℝ :=
      reluVec (((θ (Fin.last (L + 1))).1).transpose *ᵥ classContrast y k)
    let wNeg : Fin (r (Fin.last L).castSucc.succ) → ℝ :=
      reluVec (-(((θ (Fin.last (L + 1))).1).transpose *ᵥ classContrast y k))
    let c₀ : ℝ := dotProduct (classContrast y k) (θ (Fin.last (L + 1))).2
    have hwPos_nn : ∀ m, 0 ≤ wPos m := reluVec_nonneg _
    have hwNeg_nn : ∀ m, 0 ≤ wNeg m := reluVec_nonneg _
    have hz_bdd : Bornology.IsBounded (z '' U) :=
      isBounded_image_preActivation r θ x hU_bdd (Fin.last L).castSucc
    have hlhs_fn : (fun δ ↦ dotProduct (classContrast y k) (networkOutput r θ (x + δ))) =
        fun δ ↦ (dotProduct wPos (reluVec (z δ)) - dotProduct wNeg (reluVec (z δ))) + c₀ := by
      ext δ
      rw [networkOutput_eq_preActivation_last (L := L + 1) r θ (x + δ)]
      change dotProduct (classContrast y k) (preActivation r θ (x + δ) (Fin.last L).succ) = _
      rw [preActivation_succ, dotProduct_add, dotProduct_mulVec_reluVec_decomp]; rfl
    rw [hlhs_fn, sSup_image_add_const hU_ne (bddAbove_reluDiff_of_isBounded wPos wNeg hz_bdd) c₀,
      iteratedBoxSaddle_last, layerBoxSaddle_apply]
    have hstep := add_le_add_left (sSup_reluDiff_le_unitBox hwPos_nn hwNeg_nn hU_ne hz_bdd) c₀
    rw [saddle_shift_const hU_ne hz_bdd wPos wNeg c₀] at hstep
    refine hstep.trans (le_of_eq ?_)
    congr 1; congr 1; ext s_L; congr 1; congr 1; ext t_L
    simp [theorem3InnerObj_apply, dualWeightP_last, dualWeightQ_last, biasSumR_last, wPos, wNeg,
      z, c₀]
  · intro j ih
    refine ih.trans ?_
    rw [iteratedBoxSaddle_castSucc]
    obtain ⟨B₁, hB₁⟩ := exists_theorem3InnerObj_abs_le r θ x y k hU_ne hU_bdd j.succ
    obtain ⟨B₂, hB₂⟩ := exists_theorem3InnerObj_abs_le r θ x y k hU_ne hU_bdd j.castSucc
    refine iteratedBoxSaddle_mono r j.succ ⟨B₁, hB₁⟩
      ⟨B₂, layerBoxSaddle_abs_le r j.castSucc hB₂⟩ (fun s hs t ht ↦ ?_)
      (zero_mem_multiUnitBox r) (zero_mem_multiUnitBox r)
    let W := (θ j.castSucc.succ).1; let b := (θ j.castSucc.succ).2
    let p' := dualWeightP r y k θ s t j.succ; let q' := dualWeightQ r y k θ s t j.succ
    let wPos : Fin (r j.castSucc.castSucc.succ) → ℝ :=
      (posPartMatrix W).transpose *ᵥ p' + (negPartMatrix W).transpose *ᵥ q'
    let wNeg : Fin (r j.castSucc.castSucc.succ) → ℝ :=
      (negPartMatrix W).transpose *ᵥ p' + (posPartMatrix W).transpose *ᵥ q'
    let z : (Fin (r 0) → ℝ) → Fin (r j.castSucc.castSucc.succ) → ℝ :=
      fun δ ↦ preActivation r θ (x + δ) j.castSucc.castSucc
    let c_step : ℝ :=
      biasSumR r y k θ s t j.castSucc + dotProduct (classContrast y k) (θ (Fin.last (L + 1))).2
    have hp_nn : ∀ m, 0 ≤ p' m := dualWeightP_nonneg r y k θ (l := 0)
      (fun i _ ↦ ⟨mem_multiUnitBox_iff.mp hs i, mem_multiUnitBox_iff.mp ht i⟩) (Fin.zero_le j.succ)
    have hq_nn : ∀ m, 0 ≤ q' m := dualWeightQ_nonneg r y k θ (l := 0)
      (fun i _ ↦ ⟨mem_multiUnitBox_iff.mp hs i, mem_multiUnitBox_iff.mp ht i⟩) (Fin.zero_le j.succ)
    have hwPos_nn : ∀ m, 0 ≤ wPos m := fun m ↦ by
      simp only [wPos, Pi.add_apply, mulVec, dotProduct, transpose_apply]
      exact add_nonneg (Finset.sum_nonneg fun n _ ↦ mul_nonneg (posPartMatrix_nonneg W n m)
        (hp_nn n)) (Finset.sum_nonneg fun n _ ↦ mul_nonneg (negPartMatrix_nonneg W n m) (hq_nn n))
    have hwNeg_nn : ∀ m, 0 ≤ wNeg m := fun m ↦ by
      simp only [wNeg, Pi.add_apply, mulVec, dotProduct, transpose_apply]
      exact add_nonneg (Finset.sum_nonneg fun n _ ↦ mul_nonneg (negPartMatrix_nonneg W n m)
        (hp_nn n)) (Finset.sum_nonneg fun n _ ↦ mul_nonneg (posPartMatrix_nonneg W n m) (hq_nn n))
    have hz_bdd : Bornology.IsBounded (z '' U) :=
      isBounded_image_preActivation r θ x hU_bdd j.castSucc.castSucc
    have hlhs_eq : (fun δ ↦ dotProduct (p' - q') (preActivation r θ (x + δ) j.succ.castSucc) +
        biasSumR r y k θ s t j.succ +
        dotProduct (classContrast y k) (θ (Fin.last (L + 1))).2) =
        fun δ ↦ (dotProduct wPos (reluVec (z δ)) - dotProduct wNeg (reluVec (z δ))) + c_step := by
      ext δ
      have hpre : preActivation r θ (x + δ) j.succ.castSucc = W *ᵥ reluVec (z δ) + b :=
        preActivation_succ r θ (x + δ) j.castSucc
      have hw_diff : wPos - wNeg = W.transpose *ᵥ (p' - q') := by
        have hW := posPartMatrix_sub_negPartMatrix W
        ext m
        simp only [wPos, wNeg, Pi.sub_apply, Pi.add_apply, mulVec, dotProduct, transpose_apply,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hnm : posPartMatrix W n m - negPartMatrix W n m = W n m := by
          simpa only [Matrix.sub_apply] using congrArg (fun M ↦ M n m) hW
        rw [← hnm]; ring
      rw [hpre, dotProduct_add, ← dotProduct_transpose_mulVec, ← hw_diff, sub_dotProduct]
      dsimp only [c_step]; rw [biasSumR_castSucc]; ring
    rw [theorem3InnerObj_apply]
    change sSup ((fun δ ↦ dotProduct (p' - q') (preActivation r θ (x + δ) j.succ.castSucc) +
        biasSumR r y k θ s t j.succ +
        dotProduct (classContrast y k) (θ (Fin.last (L + 1))).2) '' U) ≤ _
    rw [hlhs_eq, sSup_image_add_const hU_ne
        (bddAbove_reluDiff_of_isBounded wPos wNeg hz_bdd) c_step, layerBoxSaddle_apply]
    have hstep := add_le_add_left (sSup_reluDiff_le_unitBox hwPos_nn hwNeg_nn hU_ne hz_bdd) c_step
    rw [saddle_shift_const hU_ne hz_bdd wPos wNeg c_step] at hstep
    refine hstep.trans (le_of_eq ?_)
    congr 1; congr 1; ext s_j; congr 1; congr 1; ext t_j
    rw [theorem3InnerObj_apply]; congr 1; congr 1; ext δ
    have hp_up := dualWeightP_update_of_lt r y k θ s t j.castSucc_lt_succ s_j t_j
    have hq_up := dualWeightQ_update_of_lt r y k θ s t j.castSucc_lt_succ s_j t_j
    have hR_up : biasSumR r y k θ (Function.update s j.castSucc s_j)
        (Function.update t j.castSucc t_j) j.castSucc = biasSumR r y k θ s t j.castSucc :=
      biasSumR_congr_gt r y k θ (fun _ hi ↦ Function.update_of_ne hi.ne' _ _)
        (fun _ hi ↦ Function.update_of_ne hi.ne' _ _)
    rw [dualWeightP_castSucc, dualWeightQ_castSucc, hp_up, hq_up, Function.update_self,
      Function.update_self, hR_up]
    dsimp only [wPos, wNeg, p', q', W, z, c_step]; ring

/-- Two-layer (`L = 0`) exact saddle equality over a nonempty, convex, bounded uncertainty set
`U`. -/
theorem theorem3_twoLayer_eq (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) (y k : Fin (r (Fin.last 2))) {U : Set (Fin (r 0) → ℝ)}
    (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U) :
    sSup ((fun δ ↦ dotProduct (classContrast y k) (networkOutput r θ (x + δ))) '' U) =
      iteratedBoxSaddle (L := 0) r 0 (theorem3InnerObj (L := 0) r θ x y k U 0) 0 0 := by
  let z : (Fin (r 0) → ℝ) → Fin (r 1) → ℝ := fun δ ↦ preActivation r θ (x + δ) 0
  let wPos : Fin (r 1) → ℝ := reluVec (((θ 1).1).transpose *ᵥ classContrast y k)
  let wNeg : Fin (r 1) → ℝ := reluVec (-(((θ 1).1).transpose *ᵥ classContrast y k))
  let c₀ : ℝ := dotProduct (classContrast y k) (θ 1).2
  have hwPos_nn : ∀ m, 0 ≤ wPos m := reluVec_nonneg _
  have hwNeg_nn : ∀ m, 0 ≤ wNeg m := reluVec_nonneg _
  have hz_bdd : Bornology.IsBounded (z '' U) :=
    isBounded_image_preActivation (L := 0) r θ x hU_bdd 0
  have hz_conv : Convex ℝ (z '' U) := by
    rintro _ ⟨δ₁, hδ₁, rfl⟩ _ ⟨δ₂, hδ₂, rfl⟩ a b ha hb hab
    refine ⟨a • δ₁ + b • δ₂, hU_conv hδ₁ hδ₂ ha hb hab, ?_⟩
    ext m
    simp only [z, preActivation_zero, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    linear_combination (((θ 0).1 *ᵥ x) m + (θ 0).2 m) * hab.symm
  have hlhs_fn : (fun δ ↦ dotProduct (classContrast y k) (networkOutput r θ (x + δ))) =
      fun δ ↦ (dotProduct wPos (reluVec (z δ)) - dotProduct wNeg (reluVec (z δ))) + c₀ := by
    ext δ; rw [networkOutput_two, dotProduct_add, dotProduct_mulVec_reluVec_decomp]
  have h0last : (0 : Fin 1) = Fin.last 0 := rfl
  rw [hlhs_fn, sSup_image_add_const hU_ne (bddAbove_reluDiff_of_isBounded wPos wNeg hz_bdd) c₀,
    h0last, iteratedBoxSaddle_last, layerBoxSaddle_apply,
    sSup_reluDiff_eq_unitBox_of_convex hwPos_nn hwNeg_nn hU_ne hz_conv hz_bdd,
    saddle_shift_const hU_ne hz_bdd wPos wNeg c₀]
  congr 1; congr 1; ext s_L; congr 1; congr 1; ext t_L
  rw [theorem3InnerObj_apply]
  congr 1; congr 1; ext δ
  simp only [dualWeightP_last, dualWeightQ_last, biasSumR_last, add_zero, Function.update_self]
  rfl

/-! ### Multi-layer `L_p`–`L_q` conjugate dual bound -/

/-- Dual saddle objective over `s, t` obtained via the conjugate `L_q` norm. -/
noncomputable def corollary2DualObj {L : ℕ} (r : Fin (L + 3) → ℕ)
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ)
    (y k : Fin (r (Fin.last (L + 2)))) (q : ℝ≥0∞) (ρ : ℝ) (s t : GateTuple r) : ℝ :=
  ρ * lpNorm q (((θ 0).1).transpose *ᵥ (dualWeightP r y k θ s t 0 - dualWeightQ r y k θ s t 0)) +
    dotProduct (dualWeightP r y k θ s t 0 - dualWeightQ r y k θ s t 0) ((θ 0).1 *ᵥ x) +
    biasSumROne r y k θ s t +
    dotProduct (classContrast y k) (θ (Fin.last (L + 1))).2

/-- Evaluation of `corollary2DualObj`. -/
@[simp, grind =]
theorem corollary2DualObj_apply {L : ℕ} (r : Fin (L + 3) → ℕ)
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ)
    (y k : Fin (r (Fin.last (L + 2)))) (q : ℝ≥0∞) (ρ : ℝ) (s t : GateTuple r) :
    corollary2DualObj r θ x y k q ρ s t =
      ρ * lpNorm q
          (((θ 0).1).transpose *ᵥ (dualWeightP r y k θ s t 0 - dualWeightQ r y k θ s t 0)) +
        dotProduct (dualWeightP r y k θ s t 0 - dualWeightQ r y k θ s t 0) ((θ 0).1 *ᵥ x) +
        biasSumROne r y k θ s t +
        dotProduct (classContrast y k) (θ (Fin.last (L + 1))).2 := by rfl

private theorem theorem3InnerObj_lpBall_zero_eq {L : ℕ} (r : Fin (L + 3) → ℕ)
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ)
    (y k : Fin (r (Fin.last (L + 2)))) {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    theorem3InnerObj r θ x y k (lpBall p ρ) 0 = corollary2DualObj r θ x y k q ρ := by
  ext s t
  rw [theorem3InnerObj_apply, corollary2DualObj_apply]
  let W₀ : Matrix (Fin (r 1)) (Fin (r 0)) ℝ := (θ 0).1
  let b₀ : Fin (r 1) → ℝ := (θ 0).2
  let d : Fin (r 1) → ℝ := dualWeightP r y k θ s t 0 - dualWeightQ r y k θ s t 0
  let a : ℝ := dotProduct d (W₀ *ᵥ x) + biasSumROne r y k θ s t +
    dotProduct (classContrast y k) (θ (Fin.last (L + 1))).2
  have hfn : (fun δ : Fin (r 0) → ℝ ↦
        dotProduct d (preActivation r θ (x + δ) 0) + biasSumR r y k θ s t 0 +
          dotProduct (classContrast y k) (θ (Fin.last (L + 1))).2) =
      fun δ ↦ a + dotProduct (W₀.transpose *ᵥ d) δ := by
    ext δ; rw [preActivation_zero]
    change dotProduct d (W₀ *ᵥ (x + δ) + b₀) + biasSumR r y k θ s t 0 +
        dotProduct (classContrast y k) (θ (Fin.last (L + 1))).2 =
      a + dotProduct (W₀.transpose *ᵥ d) δ
    rw [mulVec_add, dotProduct_add, dotProduct_add, ← dotProduct_transpose_mulVec W₀ d δ]
    have hR1 : biasSumROne r y k θ s t = dotProduct d b₀ + biasSumR r y k θ s t 0 :=
      biasSumROne_eq r y k θ s t
    dsimp only [a]; rw [hR1]; ring
  change sSup ((fun δ ↦ dotProduct d (preActivation r θ (x + δ) 0) + biasSumR r y k θ s t 0 +
      dotProduct (classContrast y k) (θ (Fin.last (L + 1))).2) '' lpBall p ρ) =
    ρ * lpNorm q (W₀.transpose *ᵥ d) + dotProduct d (W₀ *ᵥ x) + biasSumROne r y k θ s t +
      dotProduct (classContrast y k) (θ (Fin.last (L + 1))).2
  rw [hfn, sSup_add_dotProduct_lpBall hpq hρ]; dsimp only [a]; ring

/-- Multi-layer `L_p`–`L_q` conjugate saddle upper bound for Hölder-conjugate `p, q` and `0 ≤ ρ`. -/
theorem corollary2_multilayer_lp {L : ℕ} (r : Fin (L + 3) → ℕ)
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ)
    (y k : Fin (r (Fin.last (L + 2)))) {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    sSup ((fun δ ↦ dotProduct (classContrast y k) (networkOutput r θ (x + δ))) '' lpBall p ρ) ≤
      iteratedBoxSaddle r 0 (corollary2DualObj r θ x y k q ρ) 0 0 := by
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  rw [← theorem3InnerObj_lpBall_zero_eq r θ x y k hpq hρ]
  exact theorem3_multilayer_decomposition r θ x y k (nonempty_lpBall p hρ)
    (isBounded_lpBall hp1 ρ) 0

/-- Exact `L_p`–`L_q` conjugate saddle equality for two-layer (`L = 0`) ReLU networks. -/
theorem corollary2_twoLayer_eq (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) (y k : Fin (r (Fin.last 2))) {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    sSup ((fun δ ↦ dotProduct (classContrast y k) (networkOutput r θ (x + δ))) '' lpBall p ρ) =
      iteratedBoxSaddle (L := 0) r 0 (corollary2DualObj (L := 0) r θ x y k q ρ) 0 0 := by
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  rw [← theorem3InnerObj_lpBall_zero_eq (L := 0) r θ x y k hpq hρ]
  exact theorem3_twoLayer_eq r θ x y k (nonempty_lpBall p hρ) (convex_lpBall hp1 ρ)
    (isBounded_lpBall hp1 ρ)

/-! ### Forward signed propagation network, Lemma 4, and `L_1` Robust Upper Bound -/

/-- Forward signed propagation network `g^{i+1}_m(θ, x, t, a, sgn)` across hidden layers
`i : Fin (L + 1)`. -/
def propNetG {L : ℕ} (r : Fin (L + 3) → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) (t : GateTuple r)
    (m : Fin (r 0)) (a : ℝ) (i : Fin (L + 1)) (sgn : ℝ) : Fin (r i.castSucc.succ) → ℝ :=
  Fin.induction
    (motive := fun i : Fin (L + 1) ↦ ℝ → (Fin (r i.castSucc.succ) → ℝ))
    (fun sgn ↦ sgn • (a • ((θ 0).1 *ᵥ Pi.single m 1) + ((θ 0).1 *ᵥ x + (θ 0).2)))
    (fun j prev sgn ↦
      posPartMatrix (sgn • (θ j.castSucc.succ).1) *ᵥ reluVec (prev 1) +
        posPartMatrix ((-sgn) • (θ j.castSucc.succ).1) *ᵥ
          hadamard (prev (-1)) (t j.castSucc) +
        sgn • (θ j.castSucc.succ).2)
    i sgn

/-- First-layer initialization `g^1_m(θ, x, t, a, sgn) = sgn • (a W^1 e_m + W^1 x + b^1)`. -/
@[simp]
theorem propNetG_zero {L : ℕ} (r : Fin (L + 3) → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) (t : GateTuple r) (m : Fin (r 0)) (a sgn : ℝ) :
    propNetG r θ x t m a 0 sgn =
      sgn • (a • ((θ 0).1 *ᵥ Pi.single m 1) + ((θ 0).1 *ᵥ x + (θ 0).2)) := by rfl

/-- Hidden-layer forward recurrence of `propNetG` from `j.castSucc` to `j.succ`. -/
@[simp]
theorem propNetG_succ {L : ℕ} (r : Fin (L + 3) → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) (t : GateTuple r) (m : Fin (r 0)) (a : ℝ) (j : Fin L) (sgn : ℝ) :
    propNetG r θ x t m a j.succ sgn =
      posPartMatrix (sgn • (θ j.castSucc.succ).1) *ᵥ
          reluVec (propNetG r θ x t m a j.castSucc 1) +
        posPartMatrix ((-sgn) • (θ j.castSucc.succ).1) *ᵥ
          hadamard (propNetG r θ x t m a j.castSucc (-1)) (t j.castSucc) +
        sgn • (θ j.castSucc.succ).2 := by rfl

/-- Final output scalar `g^{L+2}_{k,m}(θ, x, t, a)` of the propagation network `g`. -/
def propNetGFinal {L : ℕ} (r : Fin (L + 3) → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) (y k : Fin (r (Fin.last (L + 2))))
    (t : GateTuple r) (a : ℝ) (m : Fin (r 0)) : ℝ :=
  dotProduct (reluVec (((θ (Fin.last (L + 1))).1).transpose *ᵥ classContrast y k))
      (reluVec (propNetG r θ x t m a (Fin.last L) 1)) +
    dotProduct (reluVec (-(((θ (Fin.last (L + 1))).1).transpose *ᵥ classContrast y k)))
      (hadamard (propNetG r θ x t m a (Fin.last L) (-1)) (t (Fin.last L))) +
    dotProduct (classContrast y k) (θ (Fin.last (L + 1))).2

/-- Unapplied definition of `propNetGFinal`. -/
theorem propNetGFinal_def {L : ℕ} (r : Fin (L + 3) → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) (y k : Fin (r (Fin.last (L + 2)))) (t : GateTuple r) (a : ℝ) :
    propNetGFinal r θ x y k t a = fun m ↦
      dotProduct (reluVec (((θ (Fin.last (L + 1))).1).transpose *ᵥ classContrast y k))
          (reluVec (propNetG r θ x t m a (Fin.last L) 1)) +
        dotProduct (reluVec (-(((θ (Fin.last (L + 1))).1).transpose *ᵥ classContrast y k)))
          (hadamard (propNetG r θ x t m a (Fin.last L) (-1)) (t (Fin.last L))) +
        dotProduct (classContrast y k) (θ (Fin.last (L + 1))).2 := by rfl

/-- Evaluation of `propNetGFinal`. -/
@[grind =]
theorem propNetGFinal_apply {L : ℕ} (r : Fin (L + 3) → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) (y k : Fin (r (Fin.last (L + 2))))
    (t : GateTuple r) (a : ℝ) (m : Fin (r 0)) :
    propNetGFinal r θ x y k t a m =
      dotProduct (reluVec (((θ (Fin.last (L + 1))).1).transpose *ᵥ classContrast y k))
          (reluVec (propNetG r θ x t m a (Fin.last L) 1)) +
        dotProduct (reluVec (-(((θ (Fin.last (L + 1))).1).transpose *ᵥ classContrast y k)))
          (hadamard (propNetG r θ x t m a (Fin.last L) (-1)) (t (Fin.last L))) +
        dotProduct (classContrast y k) (θ (Fin.last (L + 1))).2 := by rfl

/-- At the true class `k = y`, `propNetGFinal` vanishes identically. -/
@[simp]
theorem propNetGFinal_self {L : ℕ} (r : Fin (L + 3) → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) (y : Fin (r (Fin.last (L + 2))))
    (t : GateTuple r) (a : ℝ) (m : Fin (r 0)) :
    propNetGFinal r θ x y y t a m = 0 := by
  have h0 : reluVec (0 : Fin (r (Fin.last L).castSucc.succ) → ℝ) = 0 := by ext; simp
  simp [propNetGFinal_apply, h0]

/-- Exact closed-form evaluation of the single-layer `s_ℓ ∈ [0, 1]` supremum in terms of the
next layer of `propNetG`. -/
theorem lemma4_solving_supremum {L : ℕ} (r : Fin (L + 3) → ℕ)
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ)
    (y k : Fin (r (Fin.last (L + 2)))) (j : Fin L)
    {s t : GateTuple r} (hs : s ∈ multiUnitBox r) (ht : t ∈ multiUnitBox r)
    (m : Fin (r 0)) (a : ℝ) :
    sSup ((fun s_j ↦
        dotProduct (dualWeightP r y k θ (Function.update s j.castSucc s_j) t j.castSucc)
          (propNetG r θ x t m a j.castSucc 1) +
        dotProduct (dualWeightQ r y k θ (Function.update s j.castSucc s_j) t j.castSucc)
          (propNetG r θ x t m a j.castSucc (-1))) ''
        unitBox (Fin (r j.castSucc.castSucc.succ))) =
      dotProduct (dualWeightP r y k θ s t j.succ) (propNetG r θ x t m a j.succ 1) +
        dotProduct (dualWeightQ r y k θ s t j.succ) (propNetG r θ x t m a j.succ (-1)) -
        dotProduct (dualWeightP r y k θ s t j.succ - dualWeightQ r y k θ s t j.succ)
          (θ j.castSucc.succ).2 := by
  let W := (θ j.castSucc.succ).1; let b := (θ j.castSucc.succ).2
  let p' := dualWeightP r y k θ s t j.succ; let q' := dualWeightQ r y k θ s t j.succ
  let wPos : Fin (r j.castSucc.castSucc.succ) → ℝ :=
    (posPartMatrix W).transpose *ᵥ p' + (negPartMatrix W).transpose *ᵥ q'
  let wNeg : Fin (r j.castSucc.castSucc.succ) → ℝ :=
    (negPartMatrix W).transpose *ᵥ p' + (posPartMatrix W).transpose *ᵥ q'
  let gPos := propNetG r θ x t m a j.castSucc 1
  let gNeg := propNetG r θ x t m a j.castSucc (-1)
  have hp_nn : ∀ n, 0 ≤ p' n := dualWeightP_nonneg r y k θ (l := 0)
    (fun i _ ↦ ⟨mem_multiUnitBox_iff.mp hs i, mem_multiUnitBox_iff.mp ht i⟩) (Fin.zero_le j.succ)
  have hq_nn : ∀ n, 0 ≤ q' n := dualWeightQ_nonneg r y k θ (l := 0)
    (fun i _ ↦ ⟨mem_multiUnitBox_iff.mp hs i, mem_multiUnitBox_iff.mp ht i⟩) (Fin.zero_le j.succ)
  have hwPos_nn : ∀ n, 0 ≤ wPos n := fun n ↦ by
    simp only [wPos, Pi.add_apply, mulVec, dotProduct, transpose_apply]
    exact add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (posPartMatrix_nonneg W i n)
      (hp_nn i)) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (negPartMatrix_nonneg W i n) (hq_nn i))
  have hfn : (fun s_j ↦
        dotProduct (dualWeightP r y k θ (Function.update s j.castSucc s_j) t j.castSucc) gPos +
        dotProduct (dualWeightQ r y k θ (Function.update s j.castSucc s_j) t j.castSucc) gNeg) =
      fun s_j ↦ dotProduct (hadamard wPos s_j) gPos +
        dotProduct (hadamard wNeg (t j.castSucc)) gNeg := by
    ext s_j
    have hp_up : dualWeightP r y k θ (Function.update s j.castSucc s_j) t j.succ = p' :=
      dualWeightP_congr_ge r y k θ
        (fun _ hi ↦ Function.update_of_ne (j.castSucc_lt_succ.trans_le hi).ne' _ _)
        (fun _ _ ↦ rfl) le_rfl
    have hq_up : dualWeightQ r y k θ (Function.update s j.castSucc s_j) t j.succ = q' :=
      dualWeightQ_congr_ge r y k θ
        (fun _ hi ↦ Function.update_of_ne (j.castSucc_lt_succ.trans_le hi).ne' _ _)
        (fun _ _ ↦ rfl) le_rfl
    rw [dualWeightP_castSucc, dualWeightQ_castSucc, hp_up, hq_up, Function.update_self]
  change sSup ((fun s_j ↦
      dotProduct (dualWeightP r y k θ (Function.update s j.castSucc s_j) t j.castSucc) gPos +
      dotProduct (dualWeightQ r y k θ (Function.update s j.castSucc s_j) t j.castSucc) gNeg) ''
      unitBox (Fin (r j.castSucc.castSucc.succ))) = _
  rw [hfn, sSup_dotProduct_hadamard_add_const hwPos_nn gPos, dotProduct_hadamard_comm,
    @hadamard_comm (Fin (r j.castSucc.castSucc.succ)) (t j.castSucc) gNeg, propNetG_succ,
    propNetG_succ]
  change dotProduct wPos (reluVec gPos) + dotProduct wNeg (hadamard gNeg (t j.castSucc)) =
    dotProduct p' (posPartMatrix ((1 : ℝ) • W) *ᵥ reluVec gPos +
        posPartMatrix ((-(1 : ℝ)) • W) *ᵥ hadamard gNeg (t j.castSucc) + (1 : ℝ) • b) +
      dotProduct q' (posPartMatrix ((-1 : ℝ) • W) *ᵥ reluVec gPos +
        posPartMatrix ((-(-1 : ℝ)) • W) *ᵥ hadamard gNeg (t j.castSucc) + (-1 : ℝ) • b) -
      dotProduct (p' - q') b
  have hneg1 : (-(1 : ℝ)) • W = -W := neg_one_smul ℝ W
  have hneg2 : (-(-1 : ℝ)) • W = W := by rw [neg_neg, one_smul]
  rw [one_smul, hneg1, one_smul, hneg2, neg_one_smul, posPartMatrix_neg]
  simp only [wPos, wNeg, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_neg,
    dotProduct_transpose_mulVec]
  ring

private theorem layerBoxSaddle_le_of_forall_update {L : ℕ} (r : Fin (L + 3) → ℕ)
    (j : Fin (L + 1)) {Ψ : GateTuple r → GateTuple r → ℝ} {B C : ℝ}
    (hΨ : ∀ s ∈ multiUnitBox r, ∀ t ∈ multiUnitBox r, |Ψ s t| ≤ B)
    {s t : GateTuple r} (hs : s ∈ multiUnitBox r) (ht : t ∈ multiUnitBox r)
    {t_j : Fin (r j.castSucc.succ) → ℝ} (ht_j : t_j ∈ unitBox (Fin (r j.castSucc.succ)))
    (hC : ∀ s_j ∈ unitBox (Fin (r j.castSucc.succ)),
      Ψ (Function.update s j s_j) (Function.update t j t_j) ≤ C) :
    layerBoxSaddle r j Ψ s t ≤ C := by
  rw [layerBoxSaddle_apply]
  refine csSup_le (Set.Nonempty.image _ (nonempty_unitBox _)) fun _ ⟨s_j, hs_j, h⟩ ↦ h ▸ ?_
  have hs' := update_mem_multiUnitBox hs j hs_j
  have hlow : BddBelow ((fun t_j' ↦ Ψ (Function.update s j s_j)
      (Function.update t j t_j')) '' unitBox (Fin (r j.castSucc.succ))) :=
    ⟨-B, fun _ ⟨t_j', ht_j', h'⟩ ↦ h' ▸ neg_le_of_abs_le
      (hΨ _ hs' _ (update_mem_multiUnitBox ht j ht_j'))⟩
  exact (csInf_le hlow ⟨t_j, ht_j, rfl⟩).trans (hC s_j hs_j)

private theorem iteratedBoxSaddle_le_sSup_of_mem_multiUnitBox {L : ℕ} (r : Fin (L + 3) → ℕ)
    {Φ : GateTuple r → GateTuple r → ℝ} {B : ℝ}
    (hB : ∀ s ∈ multiUnitBox r, ∀ t ∈ multiUnitBox r, |Φ s t| ≤ B)
    {tStar : GateTuple r} (htStar : tStar ∈ multiUnitBox r) :
    iteratedBoxSaddle r 0 Φ 0 0 ≤ sSup ((fun s ↦ Φ s tStar) '' multiUnitBox r) := by
  suffices ∀ (l : Fin (L + 1)) (Ψ : GateTuple r → GateTuple r → ℝ),
      (∀ s ∈ multiUnitBox r, ∀ t ∈ multiUnitBox r, |Ψ s t| ≤ B) →
      ∀ s ∈ multiUnitBox r, ∀ t ∈ multiUnitBox r,
      iteratedBoxSaddle r l Ψ s t ≤
        sSup ((fun s' ↦ Ψ s' (fun i ↦ if l ≤ i then tStar i else t i)) ''
          {s' ∈ multiUnitBox r | ∀ i, i < l → s' i = s i}) by
    have h0 := this 0 Φ hB 0 (zero_mem_multiUnitBox r) 0 (zero_mem_multiUnitBox r)
    have ht_eq : (fun i : Fin (L + 1) ↦
        if (0 : Fin (L + 1)) ≤ i then tStar i else (0 : GateTuple r) i) = tStar := by ext; simp
    have hs_eq : {s' ∈ multiUnitBox r | ∀ i : Fin (L + 1), i < 0 → s' i = (0 : GateTuple r) i} =
        multiUnitBox r := by ext; simp
    rwa [ht_eq, hs_eq] at h0
  intro l; refine Fin.reverseInduction ?_ ?_ l
  · intro Ψ hΨ s hs t ht
    let t_top : GateTuple r := fun i ↦ if Fin.last L ≤ i then tStar i else t i
    have ht_top : t_top ∈ multiUnitBox r := fun i ↦ by
      dsimp only [t_top]; split_ifs <;>
        [exact mem_multiUnitBox_iff.mp htStar i; exact mem_multiUnitBox_iff.mp ht i]
    have hS_bdd : BddAbove ((fun s' ↦ Ψ s' t_top) ''
        {s' ∈ multiUnitBox r | ∀ i, i < Fin.last L → s' i = s i}) :=
      ⟨B, fun _ ⟨s', hs', h⟩ ↦ h ▸ (le_abs_self _).trans (hΨ s' hs'.1 t_top ht_top)⟩
    have hupd_t : Function.update t (Fin.last L) (tStar (Fin.last L)) = t_top := by
      ext i m; by_cases hi : i = Fin.last L
      · subst hi; simp [t_top]
      · simp [t_top, hi]
    rw [iteratedBoxSaddle_last]
    refine layerBoxSaddle_le_of_forall_update r (Fin.last L) hΨ hs ht
      (mem_multiUnitBox_iff.mp htStar _) fun s_L hs_L ↦ ?_
    rw [hupd_t]
    exact le_csSup hS_bdd ⟨_, ⟨update_mem_multiUnitBox hs (Fin.last L) hs_L,
      fun _ hi ↦ Function.update_of_ne hi.ne _ _⟩, rfl⟩
  · intro j ih Ψ hΨ s hs t ht
    rw [iteratedBoxSaddle_castSucc]
    refine (ih (layerBoxSaddle r j.castSucc Ψ) (layerBoxSaddle_abs_le r j.castSucc hΨ)
      s hs t ht).trans ?_
    let t₁ : GateTuple r := fun i ↦ if j.succ ≤ i then tStar i else t i
    let t₂ : GateTuple r := fun i ↦ if j.castSucc ≤ i then tStar i else t i
    have ht₁ : t₁ ∈ multiUnitBox r := fun i ↦ by
      dsimp only [t₁]; split_ifs <;>
        [exact mem_multiUnitBox_iff.mp htStar i; exact mem_multiUnitBox_iff.mp ht i]
    have ht₂ : t₂ ∈ multiUnitBox r := fun i ↦ by
      dsimp only [t₂]; split_ifs <;>
        [exact mem_multiUnitBox_iff.mp htStar i; exact mem_multiUnitBox_iff.mp ht i]
    have hS₂_bdd : BddAbove ((fun s' ↦ Ψ s' t₂) ''
        {s' ∈ multiUnitBox r | ∀ i, i < j.castSucc → s' i = s i}) :=
      ⟨B, fun _ ⟨s', hs', h⟩ ↦ h ▸ (le_abs_self _).trans (hΨ s' hs'.1 t₂ ht₂)⟩
    have hupd_t : Function.update t₁ j.castSucc (tStar j.castSucc) = t₂ := by
      ext i m; by_cases hi : i = j.castSucc
      · subst hi; simp [t₂]
      · simp only [Function.update_of_ne hi, t₁, t₂]
        have hiff : j.succ ≤ i ↔ j.castSucc ≤ i := by
          simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
          have hne : i.val ≠ j.val := fun h₀ ↦ hi (Fin.ext h₀)
          omega
        simp [hiff]
    refine csSup_le (Set.Nonempty.image _ ⟨s, hs, fun _ _ ↦ rfl⟩) fun _ ⟨s₁, hs₁, h⟩ ↦ h ▸ ?_
    exact layerBoxSaddle_le_of_forall_update r j.castSucc hΨ hs₁.1 ht₁
      (mem_multiUnitBox_iff.mp htStar _) fun s_j hs_j ↦ by
      rw [hupd_t]
      exact le_csSup hS₂_bdd ⟨_, ⟨update_mem_multiUnitBox hs₁.1 j.castSucc hs_j, fun i hi ↦ by
        rw [Function.update_of_ne hi.ne, hs₁.2 i (hi.trans j.castSucc_lt_succ)]⟩, rfl⟩

/-- Iterated minimax upper bound swapping alternating `sup_{s_ℓ} inf_{t_ℓ}` layers below the outer
joint `inf_{t ∈ multiUnitBox r} sup_{s ∈ multiUnitBox r}`. -/
theorem iteratedBoxSaddle_le_sInf_sSup {L : ℕ} (r : Fin (L + 3) → ℕ)
    {Φ : GateTuple r → GateTuple r → ℝ}
    (hB : ∃ B : ℝ, ∀ s ∈ multiUnitBox r, ∀ t ∈ multiUnitBox r, |Φ s t| ≤ B) :
    iteratedBoxSaddle r 0 Φ 0 0 ≤
      sInf ((fun t ↦ sSup ((fun s ↦ Φ s t) '' multiUnitBox r)) '' multiUnitBox r) := by
  obtain ⟨B, hB⟩ := hB
  exact le_csInf (Set.Nonempty.image _ (nonempty_multiUnitBox r)) fun _ ⟨_, ht, h⟩ ↦
    h ▸ iteratedBoxSaddle_le_sSup_of_mem_multiUnitBox r hB ht

private theorem sSup_multiUnitBox_eq_sSup_update {L : ℕ} (r : Fin (L + 3) → ℕ)
    (j₀ : Fin (L + 1)) {F : GateTuple r → ℝ} {B : ℝ} (hB : ∀ s ∈ multiUnitBox r, F s ≤ B) :
    sSup (F '' multiUnitBox r) =
      sSup ((fun s ↦ sSup ((fun s_j ↦ F (Function.update s j₀ s_j)) ''
        unitBox (Fin (r j₀.castSucc.succ)))) '' multiUnitBox r) := by
  have hbdd_in : ∀ s ∈ multiUnitBox r, BddAbove ((fun s_j ↦ F (Function.update s j₀ s_j)) ''
      unitBox (Fin (r j₀.castSucc.succ))) :=
    fun s hs ↦ ⟨B, fun _ ⟨s_j, hs_j, h⟩ ↦ h ▸ hB _ (update_mem_multiUnitBox hs j₀ hs_j)⟩
  have hbdd_out : BddAbove ((fun s ↦ sSup ((fun s_j ↦ F (Function.update s j₀ s_j)) ''
      unitBox (Fin (r j₀.castSucc.succ)))) '' multiUnitBox r) :=
    ⟨B, fun _ ⟨s, hs, h⟩ ↦ h ▸ csSup_le (Set.Nonempty.image _ (nonempty_unitBox _))
      fun _ ⟨s_j, hs_j, h'⟩ ↦ h' ▸ hB _ (update_mem_multiUnitBox hs j₀ hs_j)⟩
  have hbdd_F : BddAbove (F '' multiUnitBox r) := ⟨B, fun _ ⟨s, hs, h⟩ ↦ h ▸ hB s hs⟩
  refine le_antisymm (csSup_le (Set.Nonempty.image _ (nonempty_multiUnitBox r))
      fun _ ⟨s, hs, h⟩ ↦ h ▸ ?_)
    (csSup_le (Set.Nonempty.image _ (nonempty_multiUnitBox r)) fun _ ⟨s, hs, h⟩ ↦ h ▸
      csSup_le (Set.Nonempty.image _ (nonempty_unitBox _)) fun _ ⟨s_j, hs_j, h'⟩ ↦
        h' ▸ le_csSup hbdd_F ⟨_, update_mem_multiUnitBox hs j₀ hs_j, rfl⟩)
  have hself : F s = F (Function.update s j₀ (s j₀)) := by rw [Function.update_eq_self]
  exact (hself.trans_le (le_csSup (hbdd_in s hs)
    ⟨s j₀, mem_multiUnitBox_iff.mp hs j₀, rfl⟩)).trans (le_csSup hbdd_out ⟨s, hs, rfl⟩)

private def propNetPsi {L : ℕ} (r : Fin (L + 3) → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) (y k : Fin (r (Fin.last (L + 2)))) (t : GateTuple r)
    (m : Fin (r 0)) (a : ℝ) (l : Fin (L + 1)) (s : GateTuple r) : ℝ :=
  dotProduct (dualWeightP r y k θ s t l) (propNetG r θ x t m a l 1) +
    dotProduct (dualWeightQ r y k θ s t l) (propNetG r θ x t m a l (-1)) +
    biasSumR r y k θ s t l + dotProduct (classContrast y k) (θ (Fin.last (L + 1))).2

private theorem exists_propNetPsi_le {L : ℕ} (r : Fin (L + 3) → ℕ)
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ) (y k : Fin (r (Fin.last (L + 2))))
    {t : GateTuple r} (ht : t ∈ multiUnitBox r) (m : Fin (r 0)) (a : ℝ) (l : Fin (L + 1)) :
    ∃ B : ℝ, ∀ s ∈ multiUnitBox r, propNetPsi r θ x y k t m a l s ≤ B := by
  obtain ⟨M, _, hM⟩ := exists_dualWeightPQ_norm_le r y k θ l
  obtain ⟨BR, _, hBR⟩ := exists_biasSumR_abs_le r y k θ l
  let g₁ := propNetG r θ x t m a l 1; let g₂ := propNetG r θ x t m a l (-1)
  refine ⟨(r l.castSucc.succ : ℝ) * M * (‖g₁‖ + ‖g₂‖) + BR +
    |dotProduct (classContrast y k) (θ (Fin.last (L + 1))).2|, fun s hs ↦ ?_⟩
  have hd₁ : dotProduct (dualWeightP r y k θ s t l) g₁ ≤ (r l.castSucc.succ : ℝ) * M * ‖g₁‖ :=
    (le_abs_self _).trans ((abs_dotProduct_le_card_mul_norm _ _).trans (by
      rw [Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hM s hs t ht).1 (Nat.cast_nonneg _)) (norm_nonneg _)))
  have hd₂ : dotProduct (dualWeightQ r y k θ s t l) g₂ ≤ (r l.castSucc.succ : ℝ) * M * ‖g₂‖ :=
    (le_abs_self _).trans ((abs_dotProduct_le_card_mul_norm _ _).trans (by
      rw [Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hM s hs t ht).2 (Nat.cast_nonneg _)) (norm_nonneg _)))
  dsimp only [propNetPsi]
  linarith [(le_abs_self _).trans (hBR s hs t ht),
    le_abs_self (dotProduct (classContrast y k) (θ (Fin.last (L + 1))).2)]

private theorem sSup_multiUnitBox_propNetG_eq {L : ℕ} (r : Fin (L + 3) → ℕ)
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ) (y k : Fin (r (Fin.last (L + 2))))
    {t : GateTuple r} (ht : t ∈ multiUnitBox r) (m : Fin (r 0)) (a : ℝ) (l : Fin (L + 1)) :
    sSup (propNetPsi r θ x y k t m a l '' multiUnitBox r) = propNetGFinal r θ x y k t a m := by
  refine Fin.reverseInduction ?_ ?_ l
  · obtain ⟨B, hB⟩ := exists_propNetPsi_le r θ x y k ht m a (Fin.last L)
    rw [sSup_multiUnitBox_eq_sSup_update r (Fin.last L) hB]
    have hconst : ∀ s : GateTuple r, sSup ((fun s_L ↦
        propNetPsi r θ x y k t m a (Fin.last L) (Function.update s (Fin.last L) s_L)) ''
          unitBox (Fin (r (Fin.last L).castSucc.succ))) = propNetGFinal r θ x y k t a m := by
      intro s
      let wPos : Fin (r (Fin.last L).castSucc.succ) → ℝ :=
        reluVec (((θ (Fin.last (L + 1))).1).transpose *ᵥ classContrast y k)
      let wNeg : Fin (r (Fin.last L).castSucc.succ) → ℝ :=
        reluVec (-(((θ (Fin.last (L + 1))).1).transpose *ᵥ classContrast y k))
      let g₁ := propNetG r θ x t m a (Fin.last L) 1
      let g₂ := propNetG r θ x t m a (Fin.last L) (-1)
      let c_top := dotProduct wNeg (hadamard g₂ (t (Fin.last L))) +
        dotProduct (classContrast y k) (θ (Fin.last (L + 1))).2
      have hfn : (fun s_L ↦ propNetPsi r θ x y k t m a (Fin.last L)
            (Function.update s (Fin.last L) s_L)) =
          fun s_L ↦ dotProduct (hadamard wPos s_L) g₁ + c_top := by
        ext s_L; dsimp only [propNetPsi, c_top, wPos, wNeg, g₁, g₂]
        rw [dualWeightP_last, dualWeightQ_last, Function.update_self, biasSumR_last, add_zero,
          dotProduct_hadamard_comm wNeg (t (Fin.last L)) g₂, hadamard_comm (t (Fin.last L)) g₂]
        ring
      rw [hfn, sSup_dotProduct_hadamard_add_const (reluVec_nonneg _) g₁ c_top, propNetGFinal_apply]
      dsimp only [wPos, wNeg, g₁, g₂, c_top]; ring
    rw [funext hconst, Set.Nonempty.image_const (nonempty_multiUnitBox r), csSup_singleton]
  · intro j ih
    obtain ⟨B, hB⟩ := exists_propNetPsi_le r θ x y k ht m a j.castSucc
    rw [sSup_multiUnitBox_eq_sSup_update r j.castSucc hB, ← ih]
    refine (Set.image_congr fun s hs ↦ ?_) ▸ rfl
    let c_j := biasSumR r y k θ s t j.castSucc +
      dotProduct (classContrast y k) (θ (Fin.last (L + 1))).2
    have hfn : (fun s_j ↦ propNetPsi r θ x y k t m a j.castSucc
          (Function.update s j.castSucc s_j)) = fun s_j ↦
        (dotProduct (dualWeightP r y k θ (Function.update s j.castSucc s_j) t j.castSucc)
            (propNetG r θ x t m a j.castSucc 1) +
          dotProduct (dualWeightQ r y k θ (Function.update s j.castSucc s_j) t j.castSucc)
            (propNetG r θ x t m a j.castSucc (-1))) + c_j := by
      ext s_j; dsimp only [propNetPsi, c_j]
      rw [biasSumR_congr_gt r y k θ (s₁ := Function.update s j.castSucc s_j) (s₂ := s)
        (t₁ := t) (t₂ := t) (fun _ hi ↦ Function.update_of_ne hi.ne' _ _) (fun _ _ ↦ rfl)]
      ring
    have hbdd_in : BddAbove ((fun s_j ↦
        dotProduct (dualWeightP r y k θ (Function.update s j.castSucc s_j) t j.castSucc)
            (propNetG r θ x t m a j.castSucc 1) +
          dotProduct (dualWeightQ r y k θ (Function.update s j.castSucc s_j) t j.castSucc)
            (propNetG r θ x t m a j.castSucc (-1))) ''
        unitBox (Fin (r j.castSucc.castSucc.succ))) :=
      ⟨B - c_j, fun _ ⟨s_j, hs_j, h⟩ ↦ h ▸ by
        have hle := hB _ (update_mem_multiUnitBox hs j.castSucc hs_j)
        dsimp only [propNetPsi] at hle
        rw [biasSumR_congr_gt r y k θ (s₁ := Function.update s j.castSucc s_j) (s₂ := s)
          (t₁ := t) (t₂ := t) (fun _ hi ↦ Function.update_of_ne hi.ne' _ _)
          (fun _ _ ↦ rfl)] at hle
        dsimp only [c_j]; linarith⟩
    rw [hfn, sSup_image_add_const (nonempty_unitBox _) hbdd_in c_j,
      lemma4_solving_supremum r θ x y k j hs ht m a]
    dsimp only [c_j, propNetPsi]; rw [biasSumR_castSucc]; ring

/-- Closed-form joint `s ∈ multiUnitBox r` maximization of `corollary2DualObj` at `q = ∞` for any
fixed `t ∈ multiUnitBox r`. -/
theorem sSup_multiUnitBox_corollary2DualObj_eq {L : ℕ} (r : Fin (L + 3) → ℕ) [NeZero (r 0)]
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ)
    (y k : Fin (r (Fin.last (L + 2)))) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {t : GateTuple r} (ht : t ∈ multiUnitBox r) :
    sSup ((fun s ↦ corollary2DualObj r θ x y k ∞ ρ s t) '' multiUnitBox r) =
      Finset.univ.sup' Finset.univ_nonempty fun m : Fin (r 0) ↦
        max (propNetGFinal r θ x y k t ρ m) (propNetGFinal r θ x y k t (-ρ) m) := by
  have hdual_eq : ∀ s : GateTuple r, corollary2DualObj r θ x y k ∞ ρ s t =
      Finset.univ.sup' Finset.univ_nonempty (fun m : Fin (r 0) ↦
        max (propNetPsi r θ x y k t m ρ 0 s) (propNetPsi r θ x y k t m (-ρ) 0 s)) := by
    intro s
    let W₀ : Matrix (Fin (r 1)) (Fin (r 0)) ℝ := (θ 0).1
    let b₀ : Fin (r 1) → ℝ := (θ 0).2
    let p₀ : Fin (r 1) → ℝ := dualWeightP r y k θ s t 0
    let q₀ : Fin (r 1) → ℝ := dualWeightQ r y k θ s t 0
    let d : Fin (r 1) → ℝ := p₀ - q₀
    let c : Fin (r 0) → ℝ := W₀.transpose *ᵥ d
    let K : ℝ := dotProduct d (W₀ *ᵥ x) + biasSumROne r y k θ s t +
      dotProduct (classContrast y k) (θ (Fin.last (L + 1))).2
    have hnorm : ρ * lpNorm ∞ c = Finset.univ.sup' Finset.univ_nonempty fun m : Fin (r 0) ↦
        max (ρ * c m) ((-ρ) * c m) := by
      rw [lpNorm_top_eq_sup']
      refine le_antisymm ?_ (Finset.sup'_le _ _ fun m hm ↦ ?_)
      · obtain ⟨m₀, hm₀, hsup⟩ :=
          Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin (r 0) ↦ |c i|)
        rw [hsup, show ρ * |c m₀| = max (ρ * c m₀) ((-ρ) * c m₀) by
          rw [neg_mul, ← abs_eq_max_neg, abs_mul, abs_of_nonneg hρ]]
        exact Finset.le_sup' (fun m ↦ max (ρ * c m) ((-ρ) * c m)) hm₀
      · rw [show max (ρ * c m) ((-ρ) * c m) = ρ * |c m| by
          rw [neg_mul, ← abs_eq_max_neg, abs_mul, abs_of_nonneg hρ]]
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i : Fin (r 0) ↦ |c i|) hm) hρ
    have hψ_a : ∀ (a : ℝ) (m : Fin (r 0)), a * c m + K = propNetPsi r θ x y k t m a 0 s := by
      intro a m
      have hcol : c m = dotProduct d (W₀ *ᵥ Pi.single m 1) := by
        have h1 : c m = dotProduct c (Pi.single m 1) := by simp
        rw [h1, dotProduct_transpose_mulVec]
      have hR1 : biasSumROne r y k θ s t = dotProduct d b₀ + biasSumR r y k θ s t 0 :=
        biasSumROne_eq r y k θ s t
      have hRHS : propNetPsi r θ x y k t m a 0 s =
          dotProduct p₀ ((1 : ℝ) • (a • (W₀ *ᵥ Pi.single m 1) + (W₀ *ᵥ x + b₀))) +
          dotProduct q₀ ((-1 : ℝ) • (a • (W₀ *ᵥ Pi.single m 1) + (W₀ *ᵥ x + b₀))) +
          biasSumR r y k θ s t 0 + dotProduct (classContrast y k) (θ (Fin.last (L + 1))).2 := rfl
      rw [hRHS, hcol, one_smul, neg_one_smul, dotProduct_neg]
      dsimp only [K]; rw [hR1]; dsimp only [d]
      simp only [dotProduct_add, dotProduct_smul, sub_dotProduct, smul_eq_mul]; ring
    have hcor_eq : corollary2DualObj r θ x y k ∞ ρ s t = ρ * lpNorm ∞ c + K := by
      rw [corollary2DualObj_apply]
      change ρ * lpNorm ∞ c + dotProduct d (W₀ *ᵥ x) + biasSumROne r y k θ s t +
        dotProduct (classContrast y k) (θ (Fin.last (L + 1))).2 = ρ * lpNorm ∞ c + K
      dsimp only [K]; ring
    rw [hcor_eq, hnorm, finset_sup'_add_const]
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun m _ ↦ ?_
    rw [← max_add_add_right, hψ_a ρ m, hψ_a (-ρ) m]
  choose Bpos hBpos using fun m ↦ exists_propNetPsi_le r θ x y k ht m ρ 0
  choose Bneg hBneg using fun m ↦ exists_propNetPsi_le r θ x y k ht m (-ρ) 0
  let Bmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun m ↦ max (Bpos m) (Bneg m))
  rw [funext hdual_eq, sSup_image_finset_sup' (nonempty_multiUnitBox r) Finset.univ
    Finset.univ_nonempty (B := Bmax) (fun m hm s hs ↦ (max_le_max (hBpos m s hs)
      (hBneg m s hs)).trans (Finset.le_sup' (fun m' ↦ max (Bpos m') (Bneg m')) hm))]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun m _ ↦ ?_
  rw [sSup_image_max (nonempty_multiUnitBox r) ⟨Bpos m, fun _ ⟨s, hs, h⟩ ↦ h ▸ hBpos m s hs⟩
      ⟨Bneg m, fun _ ⟨s, hs, h⟩ ↦ h ▸ hBneg m s hs⟩,
    sSup_multiUnitBox_propNetG_eq r θ x y k ht m ρ 0,
    sSup_multiUnitBox_propNetG_eq r θ x y k ht m (-ρ) 0]

/-- Multi-layer `L_1` class-margin Robust Upper Bound at any fixed `t ∈ multiUnitBox r`. -/
theorem theorem4_multilayer_l1_ub_of_mem_multiUnitBox {L : ℕ} (r : Fin (L + 3) → ℕ) [NeZero (r 0)]
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ)
    (y k : Fin (r (Fin.last (L + 2)))) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {t : GateTuple r} (ht : t ∈ multiUnitBox r) :
    sSup ((fun δ ↦ dotProduct (classContrast y k) (networkOutput r θ (x + δ))) '' lpBall 1 ρ) ≤
      Finset.univ.sup' Finset.univ_nonempty fun m : Fin (r 0) ↦
        max (propNetGFinal r θ x y k t ρ m) (propNetGFinal r θ x y k t (-ρ) m) := by
  have hcor := corollary2_multilayer_lp r θ x y k (p := 1) (q := ∞) inferInstance hρ
  obtain ⟨B, hB⟩ := exists_theorem3InnerObj_abs_le r θ x y k
    (nonempty_lpBall 1 hρ) (isBounded_lpBall le_rfl ρ) 0
  rw [theorem3InnerObj_lpBall_zero_eq r θ x y k (p := 1) (q := ∞) inferInstance hρ] at hB
  exact hcor.trans ((iteratedBoxSaddle_le_sSup_of_mem_multiUnitBox r hB ht).trans
    (sSup_multiUnitBox_corollary2DualObj_eq r θ x y k hρ ht).le)

/-- Multi-layer `L_1` class-margin Robust Upper Bound taking the infimum over
`t ∈ multiUnitBox r`. -/
theorem theorem4_multilayer_l1_ub {L : ℕ} (r : Fin (L + 3) → ℕ) [NeZero (r 0)]
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ)
    (y k : Fin (r (Fin.last (L + 2)))) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    sSup ((fun δ ↦ dotProduct (classContrast y k) (networkOutput r θ (x + δ))) '' lpBall 1 ρ) ≤
      sInf ((fun t ↦ Finset.univ.sup' Finset.univ_nonempty fun m : Fin (r 0) ↦
        max (propNetGFinal r θ x y k t ρ m) (propNetGFinal r θ x y k t (-ρ) m)) ''
          multiUnitBox r) :=
  le_csInf (Set.Nonempty.image _ (nonempty_multiUnitBox r)) fun _ ⟨_, ht, h⟩ ↦
    h ▸ theorem4_multilayer_l1_ub_of_mem_multiUnitBox r θ x y k hρ ht

/-- Nominal hidden-layer sign-gate tuple `t_ℓ = [sign(z^{ℓ-1}(θ, x))]^+` in `multiUnitBox r`. -/
noncomputable def nominalSignGate {L : ℕ} (r : Fin (L + 3) → ℕ)
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ) : GateTuple r :=
  fun j ↦ signGate (preActivation r θ x j.castSucc)

/-- Evaluation of `nominalSignGate`. -/
@[simp, grind =]
theorem nominalSignGate_apply {L : ℕ} (r : Fin (L + 3) → ℕ)
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ) (j : Fin (L + 1)) :
    nominalSignGate r θ x j = signGate (preActivation r θ x j.castSucc) := by rfl

/-- `nominalSignGate r θ x` belongs to `multiUnitBox r`. -/
theorem nominalSignGate_mem_multiUnitBox {L : ℕ} (r : Fin (L + 3) → ℕ)
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ) :
    nominalSignGate r θ x ∈ multiUnitBox r :=
  fun j ↦ signGate_mem_unitBox (preActivation r θ x j.castSucc)

/-- Worst-case softmax cross-entropy loss upper bound over `lpBall 1 ρ` via `propNetGFinal`. -/
theorem sSup_crossEntropyLoss_le_multilayerRub {L : ℕ} (r : Fin (L + 3) → ℕ) [NeZero (r 0)]
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ)
    (y : Fin (r (Fin.last (L + 2)))) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {t : GateTuple r} (ht : t ∈ multiUnitBox r) :
    sSup ((fun δ ↦ crossEntropyLoss y (networkOutput r θ (x + δ))) '' lpBall 1 ρ) ≤
      Real.log (∑ k : Fin (r (Fin.last (L + 2))),
        Real.exp (Finset.univ.sup' Finset.univ_nonempty fun m : Fin (r 0) ↦
          max (propNetGFinal r θ x y k t ρ m) (propNetGFinal r θ x y k t (-ρ) m))) := by
  refine (sSup_crossEntropyLoss_networkOutput_lpBall_le r θ x y le_rfl hρ).trans ?_
  have hy0 : sSup ((fun δ ↦ dotProduct (classContrast y y) (networkOutput r θ (x + δ))) ''
      lpBall 1 ρ) = 0 := by
    have himg : ((fun δ ↦ dotProduct (classContrast y y) (networkOutput r θ (x + δ))) ''
        lpBall 1 ρ) = {0} := by ext v; simp [nonempty_lpBall 1 hρ]
    rw [himg, csSup_singleton]
  refine crossEntropyLoss_le_log_sum_exp_of_sub_le y fun k ↦ ?_
  rw [hy0, sub_zero]
  exact theorem4_multilayer_l1_ub_of_mem_multiUnitBox r θ x y k hρ ht

end Papers.arxiv_2112_09279
