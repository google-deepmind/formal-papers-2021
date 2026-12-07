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

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finsupp.Defs
public import Papers.arxiv_2106_09920.Defs
public import Papers.arxiv_2106_09920.CPELosses

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Finsupp.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# `PilBoost` Algorithm, `κ`-Denseness Lemma, and General Boosting Convergence (`genBOOST`)

Formalizes `PilBoost`, assumptions `(R)`, `(WLA)`, `(O1, O2)`, weight `κ`-denseness (`lemKd`),
and general surrogate risk and margin convergence (`genBOOST`) from Sypherd, Nock, and Sankar,
*Being Properly Improper* (`arXiv:2106.09920v2`, Section 5 and Appendix A.7), under standard Lean
axioms.
-/

public section
namespace Papers.arxiv_2106_09920
open Set

/-! ### Section 1: Algorithm `PilBoost` (`main.tex:629–633, 687–703`) -/

/-- State of `PilBoost` (`main.tex:629–633, 687–703`): coefficients `β` and classifier `H_β`. -/
@[ext] structure PilBoostState (X : Type*) where
  /-- Coefficient vector `β` indexed by weak-classifier indices `j : ℕ`. -/
  coeffs : ℕ →₀ ℝ
  /-- Running combined real-valued classifier `H_β = ∑ j, β_j h_j`. -/
  classifier : X → ℝ
@[simp] lemma pilBoostState_coeffs {X : Type*} (c : ℕ →₀ ℝ) (H : X → ℝ) :
    (PilBoostState.mk c H).coeffs = c := by rfl
@[simp] lemma pilBoostState_classifier {X : Type*} (c : ℕ →₀ ℝ) (H : X → ℝ) :
    (PilBoostState.mk c H).classifier = H := by rfl

/-- Initial state `(0, 0)` of `PilBoost` (`main.tex:691`). -/
noncomputable def pilBoostInit (X : Type*) : PilBoostState X := ⟨0, fun _ ↦ 0⟩
lemma pilBoostInit_def (X : Type*) : pilBoostInit X = ⟨0, fun _ ↦ 0⟩ := by rfl
@[simp] lemma pilBoostInit_coeffs (X : Type*) : (pilBoostInit X).coeffs = 0 := by rfl
@[simp] lemma pilBoostInit_classifier (X : Type*) :
    (pilBoostInit X).classifier = fun _ ↦ 0 := by rfl

/-- Example weights `w_i = f̃⁻¹(-y_i H(x_i))` in Step 2.1 of `PilBoost` (`main.tex:693`). -/
noncomputable def pilBoostWeights {X : Type*} {m : ℕ} (fInv : ℝ → ℝ) (x : Fin m → X)
    (y : Fin m → Bool) (H : X → ℝ) : Fin m → ℝ := fun i ↦ fInv (-labelSign (y i) * H (x i))
lemma pilBoostWeights_def {X : Type*} {m : ℕ} (fInv : ℝ → ℝ) (x : Fin m → X) (y : Fin m → Bool)
    (H : X → ℝ) : pilBoostWeights fInv x y H =
      fun i ↦ fInv (-labelSign (y i) * H (x i)) := by rfl
@[simp] lemma pilBoostWeights_apply {X : Type*} {m : ℕ} (fInv : ℝ → ℝ) (x : Fin m → X)
    (y : Fin m → Bool) (H : X → ℝ) (i : Fin m) :
    pilBoostWeights fInv x y H i = fInv (-labelSign (y i) * H (x i)) := by rfl

/-- Unnormalized empirical edge `(1 / m) ∑ i, w_i y_i h_j(x_i)` (`main.tex:696–698`). -/
noncomputable def pilBoostUnnormEdge {X : Type*} {m : ℕ} (x : Fin m → X) (w : Fin m → ℝ)
    (y : Fin m → Bool) (h : ℕ → X → ℝ) (j : ℕ) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, w i * labelSign (y i) * h j (x i)
lemma pilBoostUnnormEdge_def {X : Type*} {m : ℕ} (x : Fin m → X) (w : Fin m → ℝ)
    (y : Fin m → Bool) (h : ℕ → X → ℝ) (j : ℕ) : pilBoostUnnormEdge x w y h j =
      (1 / (m : ℝ)) * ∑ i : Fin m, w i * labelSign (y i) * h j (x i) := by rfl

section
variable {X : Type*} {m : ℕ} (x : Fin m → X) (y : Fin m → Bool) (h : ℕ → X → ℝ)
  (WL : (Fin m → ℝ) → ℕ) (a_f : ℝ) (fInv : ℝ → ℝ)

/-- Single iteration of `PilBoost` (`main.tex:693–700`). -/
noncomputable def pilBoostStep (st : PilBoostState X) : PilBoostState X :=
  let w := pilBoostWeights fInv x y st.classifier; let j := WL w
  let η := pilBoostUnnormEdge x w y h j
  ⟨st.coeffs + Finsupp.single j (a_f * η), fun z ↦ st.classifier z + a_f * η * h j z⟩
lemma pilBoostStep_def (st : PilBoostState X) : pilBoostStep x y h WL a_f fInv st =
    let w := pilBoostWeights fInv x y st.classifier; let j := WL w
    let η := pilBoostUnnormEdge x w y h j
    ⟨st.coeffs + Finsupp.single j (a_f * η), fun z ↦ st.classifier z + a_f * η * h j z⟩ := by rfl
@[simp] lemma pilBoostStep_coeffs (st : PilBoostState X) :
    (pilBoostStep x y h WL a_f fInv st).coeffs = st.coeffs + Finsupp.single
      (WL (pilBoostWeights fInv x y st.classifier)) (a_f * pilBoostUnnormEdge x
        (pilBoostWeights fInv x y st.classifier) y h
        (WL (pilBoostWeights fInv x y st.classifier))) := by rfl
lemma pilBoostStep_classifier (st : PilBoostState X) :
    (pilBoostStep x y h WL a_f fInv st).classifier = fun z ↦ st.classifier z +
      a_f * pilBoostUnnormEdge x (pilBoostWeights fInv x y st.classifier) y h
        (WL (pilBoostWeights fInv x y st.classifier)) *
        h (WL (pilBoostWeights fInv x y st.classifier)) z := by rfl
@[simp] lemma pilBoostStep_classifier_apply (st : PilBoostState X) (z : X) :
    (pilBoostStep x y h WL a_f fInv st).classifier z = st.classifier z +
      a_f * pilBoostUnnormEdge x (pilBoostWeights fInv x y st.classifier) y h
        (WL (pilBoostWeights fInv x y st.classifier)) *
        h (WL (pilBoostWeights fInv x y st.classifier)) z := by rfl

/-- State of `PilBoost` after `t` iterations (`main.tex:687–703`). -/
noncomputable def pilBoostRun (t : ℕ) : PilBoostState X :=
  Nat.rec (pilBoostInit X) (fun _ ↦ pilBoostStep x y h WL a_f fInv) t
@[simp] lemma pilBoostRun_zero : pilBoostRun x y h WL a_f fInv 0 = pilBoostInit X := by rfl
@[simp] lemma pilBoostRun_succ (t : ℕ) : pilBoostRun x y h WL a_f fInv (t + 1) =
    pilBoostStep x y h WL a_f fInv (pilBoostRun x y h WL a_f fInv t) := by rfl

/-- At every iteration `t`, `(pilBoostRun ... t).classifier` equals `∑ j, β_j h_j`. -/
theorem pilBoostRun_classifier_eq_sum (t : ℕ) (z : X) :
    (pilBoostRun x y h WL a_f fInv t).classifier z =
      (pilBoostRun x y h WL a_f fInv t).coeffs.sum fun j c ↦ c * h j z := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pilBoostRun_succ, pilBoostStep_classifier_apply, pilBoostStep_coeffs, ih,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      Finsupp.sum_single_index (zero_mul _)]
end

/-! ### Section 2: Assumptions `(R)`, `(WLA)`, `(O1, O2)`, and `κ`-Denseness -/

/-- Assumption `(R)` (`main.tex:714–716`): weak classifiers are uniformly bounded by `M`. -/
def BoundedWeakClassifiers {X : Type*} {m : ℕ} (x : Fin m → X) (h : ℕ → X → ℝ) (M : ℝ) : Prop :=
  ∀ j (i : Fin m), |h j (x i)| ≤ M
lemma boundedWeakClassifiers_iff {X : Type*} {m : ℕ} (x : Fin m → X) (h : ℕ → X → ℝ) (M : ℝ) :
    BoundedWeakClassifiers x h M ↔ ∀ j (i : Fin m), |h j (x i)| ≤ M := by rfl

/-- Average example weight `w̃_t = (1 / m) ∑ i, w_i` (`main.tex:750, 1966`). -/
noncomputable def normalizedWeight {m : ℕ} (w : Fin m → ℝ) : ℝ := (1 / (m : ℝ)) * ∑ i : Fin m, w i
lemma normalizedWeight_def {m : ℕ} (w : Fin m → ℝ) :
    normalizedWeight w = (1 / (m : ℝ)) * ∑ i : Fin m, w i := by rfl

/-- Normalized empirical edge `η̃_j = η_j / w̃` (`main.tex:718, 1968`). -/
noncomputable def normalizedEdge {X : Type*} {m : ℕ} (x : Fin m → X) (w : Fin m → ℝ)
    (y : Fin m → Bool) (h : ℕ → X → ℝ) (j : ℕ) : ℝ :=
  pilBoostUnnormEdge x w y h j / normalizedWeight w
lemma normalizedEdge_def {X : Type*} {m : ℕ} (x : Fin m → X) (w : Fin m → ℝ) (y : Fin m → Bool)
    (h : ℕ → X → ℝ) (j : ℕ) :
    normalizedEdge x w y h j = pilBoostUnnormEdge x w y h j / normalizedWeight w := by rfl

/-- Weak Learning Assumption `(WLA)` (`main.tex:721–723`): `|η̃_{WL(w_t)}| ≥ γ M` for `t < T`. -/
def WeakLearningAssumption {X : Type*} {m : ℕ} (x : Fin m → X) (y : Fin m → Bool)
    (h : ℕ → X → ℝ) (WL : (Fin m → ℝ) → ℕ) (a_f : ℝ) (fInv : ℝ → ℝ) (M γ : ℝ) (T : ℕ) : Prop :=
  ∀ t < T, let w := pilBoostWeights fInv x y (pilBoostRun x y h WL a_f fInv t).classifier
    γ * M ≤ |normalizedEdge x w y h (WL w)|
lemma weakLearningAssumption_iff {X : Type*} {m : ℕ} (x : Fin m → X) (y : Fin m → Bool)
    (h : ℕ → X → ℝ) (WL : (Fin m → ℝ) → ℕ) (a_f : ℝ) (fInv : ℝ → ℝ) (M γ : ℝ) (T : ℕ) :
    WeakLearningAssumption x y h WL a_f fInv M γ T ↔ ∀ t < T,
      let w := pilBoostWeights fInv x y (pilBoostRun x y h WL a_f fInv t).classifier
      γ * M ≤ |normalizedEdge x w y h (WL w)| := by rfl

/-- Corrected edge discrepancy `Δ_j(F) = |η(j, -F', H) - η_j|` (`main.tex:1905–1910`). -/
noncomputable def edgeDiscrepancy {X : Type*} {m : ℕ} (F fInv : ℝ → ℝ) (x : Fin m → X)
    (y : Fin m → Bool) (H : X → ℝ) (h : ℕ → X → ℝ) (j : ℕ) : ℝ :=
  |(1 / (m : ℝ)) * ∑ i : Fin m, labelSign (y i) * h j (x i) * (-deriv F (labelSign (y i) * H (x i)))
    - pilBoostUnnormEdge x (pilBoostWeights fInv x y H) y h j|
lemma edgeDiscrepancy_def {X : Type*} {m : ℕ} (F fInv : ℝ → ℝ) (x : Fin m → X) (y : Fin m → Bool)
    (H : X → ℝ) (h : ℕ → X → ℝ) (j : ℕ) : edgeDiscrepancy F fInv x y H h j =
      |(1 / (m : ℝ)) * ∑ i : Fin m,
          labelSign (y i) * h j (x i) * (-deriv F (labelSign (y i) * H (x i))) -
        pilBoostUnnormEdge x (pilBoostWeights fInv x y H) y h j| := by rfl

/-- Literal display expression from `main.tex:729` (with `+F'` instead of `-F'`). -/
noncomputable def literalEdgeDiscrepancy {X : Type*} {m : ℕ} (F fInv : ℝ → ℝ) (x : Fin m → X)
    (y : Fin m → Bool) (H : X → ℝ) (h : ℕ → X → ℝ) (j : ℕ) : ℝ :=
  |(1 / (m : ℝ)) * ∑ i : Fin m, labelSign (y i) * h j (x i) * deriv F (labelSign (y i) * H (x i))
    - pilBoostUnnormEdge x (pilBoostWeights fInv x y H) y h j|
lemma literalEdgeDiscrepancy_def {X : Type*} {m : ℕ} (F fInv : ℝ → ℝ) (x : Fin m → X)
    (y : Fin m → Bool) (H : X → ℝ) (h : ℕ → X → ℝ) (j : ℕ) :
    literalEdgeDiscrepancy F fInv x y H h j = |(1 / (m : ℝ)) * ∑ i : Fin m,
        labelSign (y i) * h j (x i) * deriv F (labelSign (y i) * H (x i)) -
      pilBoostUnnormEdge x (pilBoostWeights fInv x y H) y h j| := by rfl

/-- Assumption `(O1)` (`main.tex:737, 1909`) over `T` iterations of `PilBoost`. -/
def SatisfiesO1 {X : Type*} {m : ℕ} (F fInv : ℝ → ℝ) (x : Fin m → X) (y : Fin m → Bool)
    (h : ℕ → X → ℝ) (WL : (Fin m → ℝ) → ℕ) (a_f ζ : ℝ) (T : ℕ) : Prop :=
  ∀ t < T, let H := (pilBoostRun x y h WL a_f fInv t).classifier
    let w := pilBoostWeights fInv x y H; let j := WL w
    edgeDiscrepancy F fInv x y H h j ≤ ζ * |pilBoostUnnormEdge x w y h j|
lemma satisfiesO1_iff {X : Type*} {m : ℕ} (F fInv : ℝ → ℝ) (x : Fin m → X) (y : Fin m → Bool)
    (h : ℕ → X → ℝ) (WL : (Fin m → ℝ) → ℕ) (a_f ζ : ℝ) (T : ℕ) :
    SatisfiesO1 F fInv x y h WL a_f ζ T ↔ ∀ t < T,
      let H := (pilBoostRun x y h WL a_f fInv t).classifier
      let w := pilBoostWeights fInv x y H; let j := WL w
      edgeDiscrepancy F fInv x y H h j ≤ ζ * |pilBoostUnnormEdge x w y h j| := by rfl

/-- Assumption `(O2)` (`main.tex:739, 1964`). -/
def SatisfiesO2 (F : ℝ → ℝ) (FppStar a_f M ζ π : ℝ) : Prop :=
  0 < FppStar ∧ (∀ z : ℝ, deriv^[2] F z ≤ FppStar) ∧
    (1 - ζ) * (1 - π) / (a_f * M ^ 2) ≤ FppStar ∧ FppStar ≤ (1 - ζ) * (1 + π) / (a_f * M ^ 2)
lemma satisfiesO2_iff (F : ℝ → ℝ) (FppStar a_f M ζ π : ℝ) :
    SatisfiesO2 F FppStar a_f M ζ π ↔ 0 < FppStar ∧ (∀ z : ℝ, deriv^[2] F z ≤ FppStar) ∧
      (1 - ζ) * (1 - π) / (a_f * M ^ 2) ≤ FppStar ∧
      FppStar ≤ (1 - ζ) * (1 + π) / (a_f * M ^ 2) := by rfl

/-- One-sided curvature assumption matching the literal display `main.tex:739`. -/
def SatisfiesO2OneSided (F : ℝ → ℝ) (FppStar a_f M ζ π : ℝ) : Prop :=
  (∀ z : ℝ, deriv^[2] F z ≤ FppStar) ∧ FppStar ≤ (1 - ζ) * (1 + π) / (a_f * M ^ 2)
lemma satisfiesO2OneSided_iff (F : ℝ → ℝ) (FppStar a_f M ζ π : ℝ) :
    SatisfiesO2OneSided F FppStar a_f M ζ π ↔
      (∀ z : ℝ, deriv^[2] F z ≤ FppStar) ∧ FppStar ≤ (1 - ζ) * (1 + π) / (a_f * M ^ 2) := by rfl

/-- `κ`-denseness of weight vector `w` (`main.tex:2005–2007`): `w̃ ≥ κ`. -/
def IsKappaDense {m : ℕ} (w : Fin m → ℝ) (κ : ℝ) : Prop := κ ≤ normalizedWeight w
lemma isKappaDense_iff {m : ℕ} (w : Fin m → ℝ) (κ : ℝ) :
    IsKappaDense w κ ↔ κ ≤ normalizedWeight w := by rfl

/-! ### Section 3: Lemma `lemKd` and Theorem `genBOOST` (`main.tex:754–771, 1868–2031`) -/

/-- Empirical surrogate risk `(1 / m) ∑ i, F(y_i H(x_i))` (`main.tex:761`). -/
noncomputable def empiricalSurrogateRisk {X : Type*} {m : ℕ} (F : ℝ → ℝ) (x : Fin m → X)
    (y : Fin m → Bool) (H : X → ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, F (labelSign (y i) * H (x i))
lemma empiricalSurrogateRisk_def {X : Type*} {m : ℕ} (F : ℝ → ℝ) (x : Fin m → X) (y : Fin m → Bool)
    (H : X → ℝ) : empiricalSurrogateRisk F x y H =
      (1 / (m : ℝ)) * ∑ i : Fin m, F (labelSign (y i) * H (x i)) := by rfl

/-- Empirical margin tail probability `Pr_{i ∼ S}[y_i H(x_i) ≤ θ]` (`main.tex:768`). -/
noncomputable def empiricalMarginTailProb {X : Type*} {m : ℕ} (x : Fin m → X) (y : Fin m → Bool)
    (H : X → ℝ) (θ : ℝ) : ℝ :=
  ((Finset.univ.filter fun i : Fin m ↦ labelSign (y i) * H (x i) ≤ θ).card : ℝ) / (m : ℝ)
lemma empiricalMarginTailProb_def {X : Type*} {m : ℕ} (x : Fin m → X) (y : Fin m → Bool)
    (H : X → ℝ) (θ : ℝ) : empiricalMarginTailProb x y H θ = ((Finset.univ.filter fun i : Fin m ↦
      labelSign (y i) * H (x i) ≤ θ).card : ℝ) / (m : ℝ) := by rfl

private lemma lemKd_aux {X : Type*} {m : ℕ} {fInv : ℝ → ℝ} {x : Fin m → X}
    {y : Fin m → Bool} {H : X → ℝ} {θ κ : ℝ} (hm : 0 < m) (hf_mono : Monotone fInv)
    (hf_nonneg : ∀ z, 0 ≤ fInv z) (hf_pos : 0 < fInv (-θ))
    (hnot : ¬ IsKappaDense (pilBoostWeights fInv x y H) κ) :
    empiricalMarginTailProb x y H θ ≤ κ / fInv (-θ) := by
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ labelSign (y i) * H (x i) ≤ θ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsum_ge : (S.card : ℝ) * fInv (-θ) ≤ ∑ i : Fin m, pilBoostWeights fInv x y H i := by
    calc (S.card : ℝ) * fInv (-θ) = ∑ _i ∈ S, fInv (-θ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, pilBoostWeights fInv x y H i := Finset.sum_le_sum fun i hi ↦ by
          rw [pilBoostWeights_apply, neg_mul]
          exact hf_mono (neg_le_neg (Finset.mem_filter.mp hi).2)
      _ ≤ ∑ i : Fin m, pilBoostWeights fInv x y H i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ ↦ hf_nonneg _
  have hnw_ge : empiricalMarginTailProb x y H θ * fInv (-θ) ≤
      normalizedWeight (pilBoostWeights fInv x y H) := by
    rw [empiricalMarginTailProb_def, normalizedWeight_def]
    change ((S.card : ℝ) / (m : ℝ)) * fInv (-θ) ≤ _
    rw [div_mul_eq_mul_div, one_div, inv_mul_eq_div, div_le_div_iff_of_pos_right hm_pos]
    exact hsum_ge
  have hlt : normalizedWeight (pilBoostWeights fInv x y H) < κ := by simpa [IsKappaDense] using hnot
  exact (le_div_iff₀ hf_pos).mpr (hnw_ge.trans hlt.le)

/-- Lemma `lemKd` (`main.tex:2009–2026`): failure of `κ`-denseness bounds the margin tail
probability by `κ / f̃⁻¹(-θ)`. -/
theorem empiricalMarginTailProb_le_of_not_isKappaDense {X : Type*} {m : ℕ}
    {fInv : ℝ → ℝ} {x : Fin m → X} {y : Fin m → Bool} {h : ℕ → X → ℝ}
    {WL : (Fin m → ℝ) → ℕ} {a_f θ κ : ℝ} {t : ℕ} (hm : 0 < m) (hf_mono : Monotone fInv)
    (hf_nonneg : ∀ z, 0 ≤ fInv z) (hf_pos : 0 < fInv (-θ))
    (hnot : ¬ IsKappaDense
      (pilBoostWeights fInv x y (pilBoostRun x y h WL a_f fInv t).classifier) κ) :
    empiricalMarginTailProb x y (pilBoostRun x y h WL a_f fInv t).classifier θ ≤ κ / fInv (-θ) :=
  lemKd_aux hm hf_mono hf_nonneg hf_pos hnot

/-- Boosting convergence constant `Q(F) = 2 F''* / (γ^2 (1 - ζ)^2 (1 - π^2))` (`main.tex:755`). -/
noncomputable def boostingRateConst (FppStar γ ζ π : ℝ) : ℝ :=
  2 * FppStar / (γ ^ 2 * (1 - ζ) ^ 2 * (1 - π ^ 2))
lemma boostingRateConst_def (FppStar γ ζ π : ℝ) : boostingRateConst FppStar γ ζ π =
    2 * FppStar / (γ ^ 2 * (1 - ζ) ^ 2 * (1 - π ^ 2)) := by rfl

private lemma boostingRateConst_pos {FppStar γ ζ π : ℝ} (hF : 0 < FppStar) (hγ : 0 < γ)
    (hζ : ζ ∈ Ico (0 : ℝ) 1) (hπ : π ∈ Ico (0 : ℝ) 1) :
    0 < boostingRateConst FppStar γ ζ π := by
  have h1 : 0 < 1 - ζ := sub_pos.mpr hζ.2; have h2 : 0 < 1 - π ^ 2 := by nlinarith [hπ.1, hπ.2]
  rw [boostingRateConst_def]; positivity

private lemma secondOrder_taylor_upper {F : ℝ → ℝ} {M₂ : ℝ} (hF : ContDiff ℝ 2 F)
    (hF2 : ∀ z : ℝ, deriv^[2] F z ≤ M₂) (a b : ℝ) :
    F b - F a ≤ (b - a) * deriv F a + (1 / 2) * (b - a) ^ 2 * M₂ := by
  have h2_eq : (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 := rfl
  rw [h2_eq, contDiff_succ_iff_deriv] at hF
  have hdF : Differentiable ℝ F := hF.1
  have hdF' : Differentiable ℝ (deriv F) := hF.2.2.differentiable one_ne_zero
  let g : ℝ → ℝ := fun s ↦ F (a + s * (b - a)) - F a - s * (b - a) * deriv F a -
    (1 / 2) * s ^ 2 * (b - a) ^ 2 * M₂
  have hg_deriv : ∀ s : ℝ, HasDerivAt g
      ((b - a) * (deriv F (a + s * (b - a)) - deriv F a - s * (b - a) * M₂)) s := fun s ↦ by
    have hφ : HasDerivAt (fun t ↦ a + t * (b - a)) (b - a) s := by
      simpa using ((hasDerivAt_id s).mul_const (b - a)).const_add a
    have h2 : HasDerivAt (fun t ↦ t * (b - a) * deriv F a) ((b - a) * deriv F a) s := by
      simpa using ((hasDerivAt_id s).mul_const (b - a)).mul_const (deriv F a)
    have h3 : HasDerivAt (fun t ↦ (1 / 2) * t ^ 2 * (b - a) ^ 2 * M₂) (s * (b - a) ^ 2 * M₂) s :=
      ((((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).mul_const
        ((b - a) ^ 2 * M₂)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by ring)).congr_deriv (by ring)
    exact ((((hdF _).hasDerivAt.comp s hφ).sub_const (F a)).sub h2).sub h3 |>.congr_deriv (by ring)
  have hg_nonpos : ∀ s ∈ interior (Icc (0 : ℝ) 1), deriv g s ≤ 0 := fun s hs ↦ by
    rw [interior_Icc] at hs; rw [(hg_deriv s).deriv]
    rcases lt_trichotomy a b with hab | rfl | hab
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (deriv F) (deriv (deriv F))
        (by nlinarith [hs.1, hab] : a < a + s * (b - a)) hdF'.continuous.continuousOn
        fun z _ ↦ (hdF' z).hasDerivAt
      have hdiff : deriv F (a + s * (b - a)) - deriv F a ≤ s * (b - a) * M₂ := by
        rw [mul_comm (s * (b - a)) M₂, ← div_le_iff₀ (mul_pos hs.1 (sub_pos.mpr hab)),
          show (deriv F (a + s * (b - a)) - deriv F a) / (s * (b - a)) =
            deriv (deriv F) c by rw [hc, add_sub_cancel_left]]
        exact hF2 c
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    · simp
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (deriv F) (deriv (deriv F))
        (by nlinarith [hs.1, hab] : a + s * (b - a) < a) hdF'.continuous.continuousOn
        fun z _ ↦ (hdF' z).hasDerivAt
      have hpos : 0 < -(s * (b - a)) := neg_pos.mpr (mul_neg_of_pos_of_neg hs.1 (sub_neg.mpr hab))
      have hdiff : deriv F a - deriv F (a + s * (b - a)) ≤ -(s * (b - a)) * M₂ := by
        rw [mul_comm (-(s * (b - a))) M₂, ← div_le_iff₀ hpos,
          show (deriv F a - deriv F (a + s * (b - a))) / (-(s * (b - a))) =
            deriv (deriv F) c by rw [hc]; ring_nf]
        exact hF2 c
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have h10 := (antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (continuous_iff_continuousAt.mpr fun s ↦ (hg_deriv s).continuousAt).continuousOn
    (fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt) hg_nonpos)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  dsimp only [g] at h10; simp only [zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, one_mul, one_pow, add_sub_cancel, add_zero] at h10
  linarith

private lemma empiricalSurrogateRisk_pilBoostRun_zero {X : Type*} {m : ℕ} (F : ℝ → ℝ)
    (x : Fin m → X) (y : Fin m → Bool) (h : ℕ → X → ℝ) (WL : (Fin m → ℝ) → ℕ)
    (a_f : ℝ) (fInv : ℝ → ℝ) (hm : 0 < m) :
    empiricalSurrogateRisk F x y (pilBoostRun x y h WL a_f fInv 0).classifier = F 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  rw [empiricalSurrogateRisk_def, pilBoostRun_zero, pilBoostInit_classifier]
  simp only [mul_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
  field_simp [hm_ne]

private lemma lt_empiricalSurrogateRisk_of_lt_marginTailProb {X : Type*} {m : ℕ}
    {F : ℝ → ℝ} {x : Fin m → X} {y : Fin m → Bool} {H : X → ℝ} {θ ε : ℝ}
    (hm : 0 < m) (hF_anti : Antitone F) (hF_bdd : BddBelow (Set.range F))
    (hF_lt : iInf F < F θ) (hprob : ε < empiricalMarginTailProb x y H θ) :
    (1 - ε) * iInf F + ε * F θ < empiricalSurrogateRisk F x y H := by
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ labelSign (y i) * H (x i) ≤ θ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hS_le : S.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hsum_S : (S.card : ℝ) * F θ ≤ ∑ i ∈ S, F (labelSign (y i) * H (x i)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi ↦ hF_anti (Finset.mem_filter.mp hi).2
  have hsum_Sc : ((m : ℝ) - (S.card : ℝ)) * iInf F ≤
      ∑ i ∈ Finset.univ \ S, F (labelSign (y i) * H (x i)) := by
    rw [← show ((Finset.univ \ S).card : ℝ) = (m : ℝ) - (S.card : ℝ) by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hS_le], ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ ↦ ciInf_le hF_bdd _
  have hrisk_ge : (1 - empiricalMarginTailProb x y H θ) * iInf F +
      empiricalMarginTailProb x y H θ * F θ ≤ empiricalSurrogateRisk F x y H := by
    rw [empiricalSurrogateRisk_def, empiricalMarginTailProb_def]
    change (1 - (S.card : ℝ) / (m : ℝ)) * iInf F + ((S.card : ℝ) / (m : ℝ)) * F θ ≤ _
    rw [show (1 - (S.card : ℝ) / (m : ℝ)) * iInf F + ((S.card : ℝ) / (m : ℝ)) * F θ =
        (1 / (m : ℝ)) * ((S.card : ℝ) * F θ + ((m : ℝ) - (S.card : ℝ)) * iInf F) by
          field_simp [hm_pos.ne']; ring,
      show ∑ i : Fin m, F (labelSign (y i) * H (x i)) = (∑ i ∈ S, F (labelSign (y i) * H (x i))) +
        ∑ i ∈ Finset.univ \ S, F (labelSign (y i) * H (x i)) by
          rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]]
    exact mul_le_mul_of_nonneg_left (add_le_add hsum_S hsum_Sc) (by positivity)
  nlinarith [sub_pos.mpr hF_lt, sub_pos.mpr hprob]

private lemma exists_surrogate_eq_convexComb {F : ℝ → ℝ} {θ ε : ℝ}
    (hF_cont : Continuous F) (hF_anti : Antitone F)
    (hF_lt : iInf F < F θ) (hε : ε ∈ Ioc (0 : ℝ) 1) :
    ∃ zStar : ℝ, F zStar = (1 - ε) * iInf F + ε * F θ := by
  rcases eq_or_lt_of_le hε.2 with rfl | hε1
  · exact ⟨θ, by ring_nf⟩
  · let v := (1 - ε) * iInf F + ε * F θ
    have hv_gt : iInf F < v := by dsimp [v]; nlinarith [hε.1, sub_pos.mpr hF_lt]
    have hv_lt : v < F θ := by dsimp [v]; nlinarith [sub_pos.mpr hε1, sub_pos.mpr hF_lt]
    obtain ⟨z₁, hz₁⟩ := exists_lt_of_ciInf_lt hv_gt
    have hθz₁ : θ ≤ z₁ := by by_contra hnot; have := hF_anti (le_of_not_ge hnot); linarith
    obtain ⟨zStar, _, hzStar⟩ :=
      intermediate_value_Icc' hθz₁ hF_cont.continuousOn ⟨hz₁.le, hv_lt.le⟩
    exact ⟨zStar, hzStar⟩

section
variable {X : Type*} {m : ℕ} {F fInv : ℝ → ℝ} {x : Fin m → X} {y : Fin m → Bool}
  {h : ℕ → X → ℝ} {WL : (Fin m → ℝ) → ℕ} {a_f M γ ζ π FppStar : ℝ} {T : ℕ}

private lemma step_surrogateRisk_sub_ge {t : ℕ}
    (hm : 0 < m) (hF_c2 : ContDiff ℝ 2 F) (hM : 0 < M) (hγ : 0 < γ) (ha_f : 0 < a_f)
    (hπ : π ∈ Ico (0 : ℝ) 1) (hR : BoundedWeakClassifiers x h M)
    (hWLA_t : let w := pilBoostWeights fInv x y (pilBoostRun x y h WL a_f fInv t).classifier
      γ * M ≤ |normalizedEdge x w y h (WL w)|)
    (hO1_t : let H := (pilBoostRun x y h WL a_f fInv t).classifier
      let w := pilBoostWeights fInv x y H
      edgeDiscrepancy F fInv x y H h (WL w) ≤ ζ * |pilBoostUnnormEdge x w y h (WL w)|)
    (hO2 : SatisfiesO2 F FppStar a_f M ζ π) :
    (1 / boostingRateConst FppStar γ ζ π) * (normalizedWeight (pilBoostWeights fInv x y
        (pilBoostRun x y h WL a_f fInv t).classifier)) ^ 2 ≤
      empiricalSurrogateRisk F x y (pilBoostRun x y h WL a_f fInv t).classifier -
        empiricalSurrogateRisk F x y (pilBoostRun x y h WL a_f fInv (t + 1)).classifier := by
  let H := (pilBoostRun x y h WL a_f fInv t).classifier
  let w := pilBoostWeights fInv x y H; let j := WL w; let η := pilBoostUnnormEdge x w y h j
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  obtain ⟨hFpp_pos, hFpp_ub, hO2_lo, hO2_hi⟩ := (satisfiesO2_iff F FppStar a_f M ζ π).mp hO2
  let E_F := (1 / (m : ℝ)) * ∑ i : Fin m,
    labelSign (y i) * h j (x i) * (-deriv F (labelSign (y i) * H (x i)))
  have havg : a_f * (η * E_F) - (1 / 2) * (a_f ^ 2 * η ^ 2 * FppStar) *
        ((1 / (m : ℝ)) * ∑ i : Fin m, (labelSign (y i) * h j (x i)) ^ 2) ≤
      empiricalSurrogateRisk F x y H -
        empiricalSurrogateRisk F x y (pilBoostRun x y h WL a_f fInv (t + 1)).classifier := by
    have hsum : a_f * η * ∑ i : Fin m,
          labelSign (y i) * h j (x i) * (-deriv F (labelSign (y i) * H (x i))) -
        (1 / 2) * (a_f ^ 2 * η ^ 2 * FppStar) * ∑ i : Fin m, (labelSign (y i) * h j (x i)) ^ 2 ≤
        ∑ i : Fin m, F (labelSign (y i) * H (x i)) - ∑ i : Fin m,
          F (labelSign (y i) * (pilBoostRun x y h WL a_f fInv (t + 1)).classifier (x i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have ht := secondOrder_taylor_upper hF_c2 hFpp_ub (labelSign (y i) * H (x i))
        (labelSign (y i) * (pilBoostRun x y h WL a_f fInv (t + 1)).classifier (x i))
      rw [show labelSign (y i) * (pilBoostRun x y h WL a_f fInv (t + 1)).classifier (x i) -
        labelSign (y i) * H (x i) = a_f * η * (labelSign (y i) * h j (x i)) by
        rw [pilBoostRun_succ, pilBoostStep_classifier_apply]
        change labelSign (y i) * (H (x i) + a_f * η * h j (x i)) - labelSign (y i) * H (x i) = _
        ring] at ht
      linarith [show (a_f * η * (labelSign (y i) * h j (x i))) ^ 2 * FppStar =
        (a_f ^ 2 * η ^ 2 * FppStar) * (labelSign (y i) * h j (x i)) ^ 2 by ring]
    have h1 := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
    rw [mul_sub] at h1; rw [empiricalSurrogateRisk_def, empiricalSurrogateRisk_def]
    dsimp only [E_F]; linarith
  have hEF_lb : (1 - ζ) * η ^ 2 ≤ η * E_F := by
    have hdisc : |E_F - η| ≤ ζ * |η| := hO1_t
    have hneg : -(|η| * |E_F - η|) ≤ η * (E_F - η) := by rw [← abs_mul]; exact neg_abs_le _
    calc (1 - ζ) * η ^ 2 = η ^ 2 - ζ * |η| ^ 2 := by rw [sq_abs]; ring
      _ ≤ η ^ 2 - |η| * |E_F - η| := by nlinarith [hdisc, abs_nonneg η]
      _ ≤ η * E_F := by linarith [hneg]
  have hsq_ub : (1 / (m : ℝ)) * ∑ i : Fin m, (labelSign (y i) * h j (x i)) ^ 2 ≤ M ^ 2 := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ show
      (labelSign (y i) * h j (x i)) ^ 2 ≤ M ^ 2 by
      rw [mul_pow, sq_labelSign, one_mul, ← sq_abs (h j (x i))]
      exact pow_le_pow_left₀ (abs_nonneg _) (hR j i) 2
    calc (1 / (m : ℝ)) * ∑ i : Fin m, (labelSign (y i) * h j (x i)) ^ 2
        ≤ (1 / (m : ℝ)) * ∑ _i : Fin m, M ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = M ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
          field_simp [hm_pos.ne']
  have hquad_coeff : (1 - ζ) ^ 2 * (1 - π ^ 2) / (2 * FppStar * M ^ 2) ≤
      a_f * (1 - ζ) - (1 / 2) * a_f ^ 2 * FppStar * M ^ 2 := by
    have hden_pos : 0 < a_f * M ^ 2 := by positivity
    rw [div_le_iff₀ (by positivity : 0 < 2 * FppStar * M ^ 2)]
    nlinarith [mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ hden_pos).mp hO2_lo))
      (sub_nonneg.mpr ((le_div_iff₀ hden_pos).mp hO2_hi))]
  have hnw_ne : normalizedWeight w ≠ 0 := fun h0 ↦ by
    have hwla : γ * M ≤ |normalizedEdge x w y h j| := hWLA_t
    rw [normalizedEdge_def, h0, div_zero, abs_zero] at hwla; linarith [mul_pos hγ hM]
  have hη_sq : (γ * M) ^ 2 * (normalizedWeight w) ^ 2 ≤ η ^ 2 := by
    have hmul : η = normalizedWeight w * normalizedEdge x w y h j := by
      rw [normalizedEdge_def, mul_div_cancel₀ _ hnw_ne]
    have hsq_le : (γ * M) ^ 2 ≤ (normalizedEdge x w y h j) ^ 2 := by
      rw [← sq_abs (normalizedEdge x w y h j)]; exact pow_le_pow_left₀ (mul_pos hγ hM).le hWLA_t 2
    nlinarith [mul_le_mul_of_nonneg_right hsq_le (sq_nonneg (normalizedWeight w)),
      show η ^ 2 = (normalizedEdge x w y h j) ^ 2 * (normalizedWeight w) ^ 2 by rw [hmul]; ring]
  have h1_pi : 0 ≤ 1 - π ^ 2 := by nlinarith [hπ.1, hπ.2]
  have h_a1 := mul_le_mul_of_nonneg_left hEF_lb ha_f.le
  have h_a2 := mul_le_mul_of_nonneg_left hsq_ub (by positivity : 0 ≤
    1 / 2 * (a_f ^ 2 * η ^ 2 * FppStar))
  calc (1 / boostingRateConst FppStar γ ζ π) * (normalizedWeight w) ^ 2
      = ((1 - ζ) ^ 2 * (1 - π ^ 2) / (2 * FppStar * M ^ 2)) *
          ((γ * M) ^ 2 * (normalizedWeight w) ^ 2) := by
        rw [boostingRateConst_def]; field_simp [hM.ne', hγ.ne', hFpp_pos.ne']
    _ ≤ ((1 - ζ) ^ 2 * (1 - π ^ 2) / (2 * FppStar * M ^ 2)) * η ^ 2 :=
        mul_le_mul_of_nonneg_left hη_sq (by positivity)
    _ ≤ (a_f * (1 - ζ) - (1 / 2) * a_f ^ 2 * FppStar * M ^ 2) * η ^ 2 :=
        mul_le_mul_of_nonneg_right hquad_coeff (sq_nonneg _)
    _ ≤ empiricalSurrogateRisk F x y H -
          empiricalSurrogateRisk F x y (pilBoostRun x y h WL a_f fInv (t + 1)).classifier := by
            linarith

/-- Surrogate risk convergence guarantee of `genBOOST` (`main.tex:758–762`). -/
theorem genBOOST_risk {zStar : ℝ}
    (hm : 0 < m) (hF_c2 : ContDiff ℝ 2 F) (_hF_conv : ConvexOn ℝ univ F) (_hF_anti : Antitone F)
    (_hfInv_nonneg : ∀ z, 0 ≤ fInv z) (hM : 0 < M) (hγ : 0 < γ) (ha_f : 0 < a_f)
    (hζ : ζ ∈ Ico (0 : ℝ) 1) (hπ : π ∈ Ico (0 : ℝ) 1) (hR : BoundedWeakClassifiers x h M)
    (hWLA : WeakLearningAssumption x y h WL a_f fInv M γ T)
    (hO1 : SatisfiesO1 F fInv x y h WL a_f ζ T) (hO2 : SatisfiesO2 F FppStar a_f M ζ π)
    (_hT : 0 < T) (hsum : boostingRateConst FppStar γ ζ π * (F 0 - F zStar) ≤
      ∑ t ∈ Finset.range T, (normalizedWeight (pilBoostWeights fInv x y
        (pilBoostRun x y h WL a_f fInv t).classifier)) ^ 2) :
    empiricalSurrogateRisk F x y (pilBoostRun x y h WL a_f fInv T).classifier ≤ F zStar := by
  have hQ_pos := boostingRateConst_pos hO2.1 hγ hζ hπ
  have htele : (1 / boostingRateConst FppStar γ ζ π) * ∑ t ∈ Finset.range T,
      (normalizedWeight (pilBoostWeights fInv x y
        (pilBoostRun x y h WL a_f fInv t).classifier)) ^ 2 ≤
      F 0 - empiricalSurrogateRisk F x y (pilBoostRun x y h WL a_f fInv T).classifier := by
    rw [Finset.mul_sum]
    calc ∑ t ∈ Finset.range T, (1 / boostingRateConst FppStar γ ζ π) *
          (normalizedWeight (pilBoostWeights fInv x y
            (pilBoostRun x y h WL a_f fInv t).classifier)) ^ 2
        ≤ ∑ t ∈ Finset.range T,
          (empiricalSurrogateRisk F x y (pilBoostRun x y h WL a_f fInv t).classifier -
            empiricalSurrogateRisk F x y (pilBoostRun x y h WL a_f fInv (t + 1)).classifier) :=
          Finset.sum_le_sum fun t ht ↦ step_surrogateRisk_sub_ge hm hF_c2 hM hγ ha_f hπ hR
            (hWLA t (Finset.mem_range.mp ht)) (hO1 t (Finset.mem_range.mp ht)) hO2
      _ = F 0 - empiricalSurrogateRisk F x y (pilBoostRun x y h WL a_f fInv T).classifier := by
          rw [Finset.sum_range_sub'
            (fun t ↦ empiricalSurrogateRisk F x y (pilBoostRun x y h WL a_f fInv t).classifier) T,
            empiricalSurrogateRisk_pilBoostRun_zero _ _ _ _ _ _ _ hm]
  have hbound : F 0 - F zStar ≤ (1 / boostingRateConst FppStar γ ζ π) * ∑ t ∈ Finset.range T,
      (normalizedWeight (pilBoostWeights fInv x y
        (pilBoostRun x y h WL a_f fInv t).classifier)) ^ 2 := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hQ_pos]; linarith
  linarith

/-- Fixed-horizon margin tail guarantee of `genBOOST` (`main.tex:765–769, 2027–2030`). -/
theorem genBOOST_margin_of_dense_or_final {θ ε : ℝ}
    (hm : 0 < m) (hF_c2 : ContDiff ℝ 2 F) (hF_conv : ConvexOn ℝ univ F) (hF_anti : Antitone F)
    (hfInv_nonneg : ∀ z, 0 ≤ fInv z) (hM : 0 < M) (hγ : 0 < γ) (ha_f : 0 < a_f)
    (hζ : ζ ∈ Ico (0 : ℝ) 1) (hπ : π ∈ Ico (0 : ℝ) 1) (hR : BoundedWeakClassifiers x h M)
    (hWLA : WeakLearningAssumption x y h WL a_f fInv M γ T)
    (hO1 : SatisfiesO1 F fInv x y h WL a_f ζ T) (hO2 : SatisfiesO2 F FppStar a_f M ζ π)
    (hT : 0 < T) (hfInv_mono : Monotone fInv) (hF_bdd : BddBelow (Set.range F))
    (_hθ : 0 ≤ θ) (hε : ε ∈ Ioc (0 : ℝ) 1) (hfInv_pos : 0 < fInv (-θ)) (hF_lt : iInf F < F θ)
    (hiter : boostingRateConst FppStar γ ζ π *
        (F 0 - ((1 - ε) * iInf F + ε * F θ)) / (ε ^ 2 * (fInv (-θ)) ^ 2) ≤ (T : ℝ))
    (hcase : (∀ t < T, IsKappaDense
        (pilBoostWeights fInv x y (pilBoostRun x y h WL a_f fInv t).classifier) (ε * fInv (-θ))) ∨
      ¬ IsKappaDense
        (pilBoostWeights fInv x y (pilBoostRun x y h WL a_f fInv T).classifier) (ε * fInv (-θ))) :
    empiricalMarginTailProb x y (pilBoostRun x y h WL a_f fInv T).classifier θ ≤ ε := by
  rcases hcase with hdense | hnot
  · obtain ⟨zStar, hzStar⟩ := exists_surrogate_eq_convexComb hF_c2.continuous hF_anti hF_lt hε
    have hden_pos : 0 < ε ^ 2 * (fInv (-θ)) ^ 2 :=
      mul_pos (sq_pos_of_pos hε.1) (sq_pos_of_pos hfInv_pos)
    have hsum_ge : boostingRateConst FppStar γ ζ π * (F 0 - F zStar) ≤ ∑ t ∈ Finset.range T,
        (normalizedWeight (pilBoostWeights fInv x y
          (pilBoostRun x y h WL a_f fInv t).classifier)) ^ 2 := by
      calc boostingRateConst FppStar γ ζ π * (F 0 - F zStar)
          ≤ (T : ℝ) * (ε ^ 2 * (fInv (-θ)) ^ 2) := by
            rw [hzStar]; exact (div_le_iff₀ hden_pos).mp hiter
        _ = ∑ _t ∈ Finset.range T, (ε * fInv (-θ)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ ∑ t ∈ Finset.range T, (normalizedWeight (pilBoostWeights fInv x y
              (pilBoostRun x y h WL a_f fInv t).classifier)) ^ 2 := Finset.sum_le_sum fun t ht ↦
            pow_le_pow_left₀ (mul_nonneg hε.1.le hfInv_pos.le) (hdense t (Finset.mem_range.mp ht)) 2
    have hrisk := genBOOST_risk hm hF_c2 hF_conv hF_anti hfInv_nonneg hM hγ ha_f hζ hπ hR
      hWLA hO1 hO2 hT hsum_ge
    by_contra hnot_le
    linarith [lt_empiricalSurrogateRisk_of_lt_marginTailProb hm hF_anti hF_bdd hF_lt
      (lt_of_not_ge hnot_le)]
  · have hkd := empiricalMarginTailProb_le_of_not_isKappaDense
      hm hfInv_mono hfInv_nonneg hfInv_pos hnot
    rwa [mul_div_cancel_right₀ _ hfInv_pos.ne'] at hkd

/-- Margin distribution guarantee of `genBOOST` (`main.tex:765–769, 2027–2030`). -/
theorem genBOOST_margin_exists_le {θ ε : ℝ}
    (hm : 0 < m) (hF_c2 : ContDiff ℝ 2 F) (hF_conv : ConvexOn ℝ univ F) (hF_anti : Antitone F)
    (hfInv_nonneg : ∀ z, 0 ≤ fInv z) (hM : 0 < M) (hγ : 0 < γ) (ha_f : 0 < a_f)
    (hζ : ζ ∈ Ico (0 : ℝ) 1) (hπ : π ∈ Ico (0 : ℝ) 1) (hR : BoundedWeakClassifiers x h M)
    (hWLA : WeakLearningAssumption x y h WL a_f fInv M γ T)
    (hO1 : SatisfiesO1 F fInv x y h WL a_f ζ T) (hO2 : SatisfiesO2 F FppStar a_f M ζ π)
    (hT : 0 < T) (hfInv_mono : Monotone fInv) (hF_bdd : BddBelow (Set.range F))
    (hθ : 0 ≤ θ) (hε : ε ∈ Ioc (0 : ℝ) 1) (hfInv_pos : 0 < fInv (-θ)) (hF_lt : iInf F < F θ)
    (hiter : boostingRateConst FppStar γ ζ π *
        (F 0 - ((1 - ε) * iInf F + ε * F θ)) / (ε ^ 2 * (fInv (-θ)) ^ 2) ≤ (T : ℝ)) :
    ∃ t ≤ T, empiricalMarginTailProb x y (pilBoostRun x y h WL a_f fInv t).classifier θ ≤ ε := by
  by_cases hdense : ∀ t < T, IsKappaDense
      (pilBoostWeights fInv x y (pilBoostRun x y h WL a_f fInv t).classifier) (ε * fInv (-θ))
  · exact ⟨T, le_rfl, genBOOST_margin_of_dense_or_final hm hF_c2 hF_conv hF_anti hfInv_nonneg
      hM hγ ha_f hζ hπ hR hWLA hO1 hO2 hT hfInv_mono hF_bdd hθ hε hfInv_pos hF_lt hiter
      (Or.inl hdense)⟩
  · push Not at hdense; obtain ⟨t, ht_lt, hnot⟩ := hdense
    have hkd := empiricalMarginTailProb_le_of_not_isKappaDense
      hm hfInv_mono hfInv_nonneg hfInv_pos hnot
    rw [mul_div_cancel_right₀ _ hfInv_pos.ne'] at hkd; exact ⟨t, ht_lt.le, hkd⟩

/-- Combined `genBOOST` convergence theorem (`main.tex:754–771`). -/
theorem genBOOST (hm : 0 < m) (hF_c2 : ContDiff ℝ 2 F) (hF_conv : ConvexOn ℝ univ F)
    (hF_anti : Antitone F) (hfInv_nonneg : ∀ z, 0 ≤ fInv z) (hM : 0 < M) (hγ : 0 < γ)
    (ha_f : 0 < a_f) (hζ : ζ ∈ Ico (0 : ℝ) 1) (hπ : π ∈ Ico (0 : ℝ) 1)
    (hR : BoundedWeakClassifiers x h M) (hWLA : WeakLearningAssumption x y h WL a_f fInv M γ T)
    (hO1 : SatisfiesO1 F fInv x y h WL a_f ζ T) (hO2 : SatisfiesO2 F FppStar a_f M ζ π)
    (hT : 0 < T) :
    (∀ zStar : ℝ, boostingRateConst FppStar γ ζ π * (F 0 - F zStar) ≤ ∑ t ∈ Finset.range T,
        (normalizedWeight (pilBoostWeights fInv x y
          (pilBoostRun x y h WL a_f fInv t).classifier)) ^ 2 →
      empiricalSurrogateRisk F x y (pilBoostRun x y h WL a_f fInv T).classifier ≤ F zStar) ∧
    (Monotone fInv → BddBelow (Set.range F) → ∀ θ ≥ (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1,
      0 < fInv (-θ) → iInf F < F θ → boostingRateConst FppStar γ ζ π *
          (F 0 - ((1 - ε) * iInf F + ε * F θ)) / (ε ^ 2 * (fInv (-θ)) ^ 2) ≤ (T : ℝ) →
        ∃ t ≤ T, empiricalMarginTailProb x y (pilBoostRun x y h WL a_f fInv t).classifier θ ≤ ε) :=
  ⟨fun _ hsum ↦ genBOOST_risk hm hF_c2 hF_conv hF_anti hfInv_nonneg hM hγ ha_f hζ hπ hR hWLA hO1
      hO2 hT hsum,
    fun hfInv_mono hF_bdd _ hθ _ hε hfInv_pos hF_lt hiter ↦
      genBOOST_margin_exists_le hm hF_c2 hF_conv hF_anti hfInv_nonneg hM hγ ha_f hζ hπ hR hWLA hO1
        hO2 hT hfInv_mono hF_bdd hθ hε hfInv_pos hF_lt hiter⟩
end

end Papers.arxiv_2106_09920
