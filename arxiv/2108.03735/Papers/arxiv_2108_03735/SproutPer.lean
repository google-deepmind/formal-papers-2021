module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: León Bohn, Christof Löding, "Constructing
   deterministic $\omega$-automata from examples by an extension of the RPNI algorithm",
   arXiv:2108.03735 (v1), https://arxiv.org/abs/2108.03735. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2108_03735.SproutTerm

/-!
# Reduced forms and periodicity of ultimately periodic words
-/

public section

namespace Papers.arxiv_2108_03735

namespace Sprout
variable {α : Type*}

lemma upWord_periodic (u v : List α) (hv : v ≠ []) {j : ℕ} (hj : u.length ≤ j) :
    upWord u v hv (j + v.length) = upWord u v hv j := by
  have hj' : ¬ j < u.length := by omega
  have hj'' : ¬ j + v.length < u.length := by omega
  simp only [upWord, prepend, cyc, hj', hj'', dite_false]
  congr 1
  rw [show j + v.length - u.length = (j - u.length) + v.length by omega, Nat.add_mod_right]

lemma periodic_iter {w : ℕ → α} {a p : ℕ} (h : ∀ j ≥ a, w (j + p) = w j) :
    ∀ j ≥ a, ∀ k, w (j + k * p) = w j := by
  intro j hj k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← add_assoc, h _ (by omega), ih]

/-- A word with eventual periods `p₁` (from `a₁`) and `p₂` (from `a₂`) has period `p₂` from `a₁`. -/
lemma periodic_from {w : ℕ → α} {a₁ a₂ p₁ p₂ : ℕ} (hp₁ : 0 < p₁)
    (h₁ : ∀ j ≥ a₁, w (j + p₁) = w j) (h₂ : ∀ j ≥ a₂, w (j + p₂) = w j) :
    ∀ j ≥ a₁, w (j + p₂) = w j := by
  intro j hj
  have e1 := periodic_iter h₁ j hj a₂
  have e2 := periodic_iter h₁ (j + p₂) (by omega) a₂
  have e3 := h₂ (j + a₂ * p₁) (by nlinarith)
  calc w (j + p₂) = w (j + p₂ + a₂ * p₁) := e2.symm
    _ = w (j + a₂ * p₁ + p₂) := by rw [add_right_comm]
    _ = w (j + a₂ * p₁) := e3
    _ = w j := e1

variable [LinearOrder α]

omit [LinearOrder α] in
lemma prefLen_spec {w : ℕ → α} (hw : IsUP w) :
    ∃ u v, ∃ hv : v ≠ [], u.length = prefLen w ∧ w = upWord u v hv := by
  obtain ⟨u, v, hv, h⟩ := hw
  exact Nat.sInf_mem (s := {k | ∃ u v, ∃ hv : v ≠ [], u.length = k ∧ w = upWord u v hv})
    ⟨u.length, u, v, hv, rfl, h⟩

omit [LinearOrder α] in
lemma perLen_spec {w : ℕ → α} (hw : IsUP w) :
    ∃ u v, ∃ hv : v ≠ [], v.length = perLen w ∧ w = upWord u v hv := by
  obtain ⟨u, v, hv, h⟩ := hw
  exact Nat.sInf_mem (s := {k | ∃ u v, ∃ hv : v ≠ [], v.length = k ∧ w = upWord u v hv})
    ⟨v.length, u, v, hv, rfl, h⟩

omit [LinearOrder α] in
lemma perLen_pos {w : ℕ → α} (hw : IsUP w) : 0 < perLen w := by
  obtain ⟨u, v, hv, hl, -⟩ := perLen_spec hw
  rw [← hl]; exact List.length_pos_iff.2 hv

omit [LinearOrder α] in
/-- `w` is periodic with period `perLen w` from position `prefLen w` on. -/
lemma periodic_reduced {w : ℕ → α} (hw : IsUP w) :
    ∀ j ≥ prefLen w, w (j + perLen w) = w j := by
  obtain ⟨u₁, v₁, hv₁, hl₁, h₁⟩ := prefLen_spec hw
  obtain ⟨u₂, v₂, hv₂, hl₂, h₂⟩ := perLen_spec hw
  refine periodic_from (a₁ := prefLen w) (a₂ := u₂.length) (p₁ := v₁.length)
    (List.length_pos_iff.2 hv₁) ?_ ?_
  · intro j hj
    rw [h₁]; exact upWord_periodic u₁ v₁ hv₁ (hl₁ ▸ hj)
  · intro j hj
    rw [← hl₂]
    conv_lhs => rw [h₂]
    conv_rhs => rw [h₂]
    exact upWord_periodic u₂ v₂ hv₂ hj

end Sprout

end Papers.arxiv_2108_03735
