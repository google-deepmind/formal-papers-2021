module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yadollah AryaNejad, Nishteman Zandi, "2D
   viscoelastic equation from the perspective of Lie groups", arXiv:2110.06849 (v2),
   https://arxiv.org/abs/2110.06849. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_06849.Foundations

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# On-Shell 3-Jet Parameterization and Prolongation Probe Infrastructure

Reusable on-shell jet parameterization and partial-derivative integration infrastructure for the
determining PDE analysis of `viscoelasticPde a b` in Section 2 of Yadollah AryaNejad and
Nishteman Zandi, *2D viscoelastic equation from the perspective of Lie groups*
(`arXiv:2110.06849v2`, `ViscoelasticEQ.tex`, lines 148–185):

1. **On-shell 3-jets and unit perturbations**: defines the remaining order-2 and order-3 jet
   multi-indices `idxXXX`, `idxYYY`, `idxXXY`, `idxXYY`, `idxXTT`, `idxYTT`, `idxXYT`, `idxXT`,
   `idxYT`, the on-shell family `onShellJet` solving `viscoelasticPde a b w = 0` for `u_{tt}`,
   and unit perturbations `unitJet`.
2. **Differential probes and 1D integration tools**: proves `V_prolongAction_onShellJet`,
   difference formulas `probe_order3_diff` and `probe_totalDeriv_of_order3`, base-only total
   derivative formulas `totalDeriv_liftBase_fst_only` through order 3, and 1D Mean Value Theorem
   integration lemmas along coordinate lines.

## Main declarations

- `Papers.arxiv_2110_06849.onShellJet`, `Papers.arxiv_2110_06849.unitJet`,
  `Papers.arxiv_2110_06849.viscoelasticPde_onShellJet`,
  `Papers.arxiv_2110_06849.V_prolongAction_onShellJet`.
- `Papers.arxiv_2110_06849.probe_order3_diff`,
  `Papers.arxiv_2110_06849.probe_totalDeriv_of_order3`.

## Source correspondence

`ViscoelasticEQ.tex` (`arXiv:2110.06849v2`, staged snapshot `2021-10-13`), lines 148–167:
- On-shell invariance condition `Pr^{(3)} V [...] = 0`: `V_prolongAction_onShellJet`.
- Extraction of individual determining coefficients on `onShellJet`: `probe_order3_diff` and
  `probe_totalDeriv_of_order3`.

## Formalization Notes

See `Papers/arxiv_2110_06849/Foundations.lean` and `README.md#formalization-notes`.
-/

public section

open scoped ContDiff

namespace Papers.arxiv_2110_06849

open Manifold

/-! ### 1. On-shell 3-jets and probe API -/

section OnShellJet

/-- Order-3 jet multi-index for `u_{xxx}`. -/
def idxXXX : JetMultiIndex 3 3 := ((JetMultiIndex.single 0).addSingle 0).addSingle 0

/-- Order-3 jet multi-index for `u_{yyy}`. -/
def idxYYY : JetMultiIndex 3 3 := ((JetMultiIndex.single 1).addSingle 1).addSingle 1

/-- Order-3 jet multi-index for `u_{xxy}`. -/
def idxXXY : JetMultiIndex 3 3 := ((JetMultiIndex.single 0).addSingle 0).addSingle 1

/-- Order-3 jet multi-index for `u_{xyy}`. -/
def idxXYY : JetMultiIndex 3 3 := ((JetMultiIndex.single 0).addSingle 1).addSingle 1

/-- Order-3 jet multi-index for `u_{xtt}`. -/
def idxXTT : JetMultiIndex 3 3 := ((JetMultiIndex.single 0).addSingle 2).addSingle 2

/-- Order-3 jet multi-index for `u_{ytt}`. -/
def idxYTT : JetMultiIndex 3 3 := ((JetMultiIndex.single 1).addSingle 2).addSingle 2

/-- Order-3 jet multi-index for `u_{xyt}`. -/
def idxXYT : JetMultiIndex 3 3 := ((JetMultiIndex.single 0).addSingle 1).addSingle 2

/-- Order-3 jet multi-index cast for `u_{xt}`. -/
def idxXT : JetMultiIndex 3 3 :=
  ((JetMultiIndex.single (m := 3) (r := 0) 0).addSingle 2).castLe (Nat.le_succ 2)

/-- Order-3 jet multi-index cast for `u_{yt}`. -/
def idxYT : JetMultiIndex 3 3 :=
  ((JetMultiIndex.single (m := 3) (r := 0) 1).addSingle 2).castLe (Nat.le_succ 2)

/-- Defining expression for `idxXXX`. -/
theorem idxXXX_eq : idxXXX = ((JetMultiIndex.single 0).addSingle 0).addSingle 0 := by rfl
/-- Defining expression for `idxYYY`. -/
theorem idxYYY_eq : idxYYY = ((JetMultiIndex.single 1).addSingle 1).addSingle 1 := by rfl
/-- Defining expression for `idxXXY`. -/
theorem idxXXY_eq : idxXXY = ((JetMultiIndex.single 0).addSingle 0).addSingle 1 := by rfl
/-- Defining expression for `idxXYY`. -/
theorem idxXYY_eq : idxXYY = ((JetMultiIndex.single 0).addSingle 1).addSingle 1 := by rfl
/-- Defining expression for `idxXTT`. -/
theorem idxXTT_eq : idxXTT = ((JetMultiIndex.single 0).addSingle 2).addSingle 2 := by rfl
/-- Defining expression for `idxYTT`. -/
theorem idxYTT_eq : idxYTT = ((JetMultiIndex.single 1).addSingle 2).addSingle 2 := by rfl
/-- Defining expression for `idxXYT`. -/
theorem idxXYT_eq : idxXYT = ((JetMultiIndex.single 0).addSingle 1).addSingle 2 := by rfl
/-- Defining expression for `idxXT`. -/
theorem idxXT_eq :
    idxXT = ((JetMultiIndex.single (m := 3) (r := 0) 0).addSingle 2).castLe (Nat.le_succ 2) := by
  rfl
/-- Defining expression for `idxYT`. -/
theorem idxYT_eq :
    idxYT = ((JetMultiIndex.single (m := 3) (r := 0) 1).addSingle 2).castLe (Nat.le_succ 2) := by
  rfl

/-- `idxXT` equals `(single 0).addSingle 2` directly in `JetMultiIndex 3 3`. -/
theorem idxXT_eq_addSingle :
    idxXT = (JetMultiIndex.single (m := 3) (r := 1) 0).addSingle 2 := by
  ext i; simp [idxXT_eq]

/-- `idxYT` equals `(single 1).addSingle 2` directly in `JetMultiIndex 3 3`. -/
theorem idxYT_eq_addSingle :
    idxYT = (JetMultiIndex.single (m := 3) (r := 1) 1).addSingle 2 := by
  ext i; simp [idxYT_eq]

/-- Coordinate equality equivalence on `JetMultiIndex 3 3`. -/
theorem jmi_coe_eq_iff (J K : JetMultiIndex 3 3) : (J : Fin 3 → ℕ) = K ↔ J = K :=
  ⟨fun h ↦ JetMultiIndex.ext (congrFun h), congrArg _⟩

/-- Inequality of `JetMultiIndex 3 3` values from coordinate tuple inequality. -/
theorem jmi_ne_of_tuple {J K : JetMultiIndex 3 3}
    (h : (J 0, J 1, J 2) ≠ (K 0, K 1, K 2)) : J ≠ K :=
  fun hJK ↦ h (by subst hJK; rfl)

/-- Function equality equivalence on `Fin 3 → ℕ`. -/
theorem fin3_fun_eq_iff (f g : Fin 3 → ℕ) :
    f = g ↔ f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩,
   fun ⟨h0, h1, h2⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption⟩

/-- On-shell 3-jet parameterization solving `viscoelasticPde a b w = 0` by solving for `u_{tt}`. -/
def onShellJet (a b : ℝ) (p : Fin 3 → ℝ) (uf : Fin 2 → ℝ)
    (g : JetMultiIndex 3 3 → Fin 2 → ℝ) : JetPoint 3 2 3 :=
  (p, fun (J : JetMultiIndex 3 3) (α : Fin 2) ↦ if (J : Fin 3 → ℕ) = 0 then uf α
    else if (J : Fin 3 → ℕ) = mTT ∧ α = 0 then
      uf 1 + a * (g idxXXT 0 + g idxYYT 0) + b * (g idxXX3 0 + g idxYY3 0)
    else g J α)

/-- Defining formula for `onShellJet`. -/
theorem onShellJet_def (a b : ℝ) (p : Fin 3 → ℝ) (uf : Fin 2 → ℝ)
    (g : JetMultiIndex 3 3 → Fin 2 → ℝ) :
    onShellJet a b p uf g =
      (p, fun (J : JetMultiIndex 3 3) (α : Fin 2) ↦ if (J : Fin 3 → ℕ) = 0 then uf α
        else if (J : Fin 3 → ℕ) = mTT ∧ α = 0 then
          uf 1 + a * (g idxXXT 0 + g idxYYT 0) + b * (g idxXX3 0 + g idxYY3 0)
        else g J α) := by rfl

@[simp] theorem onShellJet_fst (a b : ℝ) (p : Fin 3 → ℝ) (uf : Fin 2 → ℝ)
    (g : JetMultiIndex 3 3 → Fin 2 → ℝ) :
    (onShellJet a b p uf g).1 = p := by rfl

@[simp] theorem onShellJet_snd_zero (a b : ℝ) (p : Fin 3 → ℝ) (uf : Fin 2 → ℝ)
    (g : JetMultiIndex 3 3 → Fin 2 → ℝ) :
    (onShellJet a b p uf g).2 0 = uf := by
  ext α
  rw [onShellJet_def]
  simp

/-- Coordinate evaluation of `onShellJet`. -/
theorem onShellJet_snd_apply (a b : ℝ) (p : Fin 3 → ℝ) (uf : Fin 2 → ℝ)
    (g : JetMultiIndex 3 3 → Fin 2 → ℝ) (J : JetMultiIndex 3 3) (α : Fin 2) :
    (onShellJet a b p uf g).2 J α =
      if (J : Fin 3 → ℕ) = 0 then uf α
      else if (J : Fin 3 → ℕ) = mTT ∧ α = 0 then
        uf 1 + a * (g idxXXT 0 + g idxYYT 0) + b * (g idxXX3 0 + g idxYY3 0)
      else g J α := by rfl

@[simp] theorem onShellJet_snd_idxTT (a b : ℝ) (p : Fin 3 → ℝ) (uf : Fin 2 → ℝ)
    (g : JetMultiIndex 3 3 → Fin 2 → ℝ) :
    (onShellJet a b p uf g).2 (idxTT.castLe (by norm_num)) 0 =
      uf 1 + a * (g idxXXT 0 + g idxYYT 0) + b * (g idxXX3 0 + g idxYY3 0) := by
  rw [onShellJet_snd_apply]
  have hmtt : mTT ≠ 0 := fun h ↦ by have h2 := congrFun h 2; simp at h2
  simp [hmtt]

/-- Off-`0` and off-`idxTT` evaluation of `onShellJet`. -/
theorem onShellJet_snd_of_ne (a b : ℝ) (p : Fin 3 → ℝ) (uf : Fin 2 → ℝ)
    (g : JetMultiIndex 3 3 → Fin 2 → ℝ) {J : JetMultiIndex 3 3} {α : Fin 2}
    (h0 : J ≠ 0) (htt : ¬(J = idxTT.castLe (by norm_num) ∧ α = 0)) :
    (onShellJet a b p uf g).2 J α = g J α := by
  have h0' : (J : Fin 3 → ℕ) ≠ 0 := fun h ↦ h0 (JetMultiIndex.ext (congrFun h))
  have htt' : ¬((J : Fin 3 → ℕ) = mTT ∧ α = 0) := fun h ↦ htt
    ⟨JetMultiIndex.ext fun i ↦ by simpa using congrFun h.1 i, h.2⟩
  rw [onShellJet_snd_apply, ite_eq_right_iff.mpr (fun hc ↦ absurd hc h0'),
    ite_eq_right_iff.mpr (fun hc ↦ absurd hc htt')]

/-- Every `onShellJet a b p uf g` solves `viscoelasticPde a b w = 0`. -/
theorem viscoelasticPde_onShellJet (a b : ℝ) (p : Fin 3 → ℝ) (uf : Fin 2 → ℝ)
    (g : JetMultiIndex 3 3 → Fin 2 → ℝ) :
    viscoelasticPde a b (onShellJet a b p uf g) = 0 := by
  rw [viscoelasticPde_apply]
  have h1 : (onShellJet a b p uf g).2 idxXXT 0 = g idxXXT 0 :=
    onShellJet_snd_of_ne a b p uf g (jmi_ne_of_tuple (by simp [idxXXT_eq]))
      (fun h ↦ jmi_ne_of_tuple (by simp [idxXXT_eq, idxTT_eq]) h.1)
  have h2 : (onShellJet a b p uf g).2 idxYYT 0 = g idxYYT 0 :=
    onShellJet_snd_of_ne a b p uf g (jmi_ne_of_tuple (by simp [idxYYT_eq]))
      (fun h ↦ jmi_ne_of_tuple (by simp [idxYYT_eq, idxTT_eq]) h.1)
  have h3 : (onShellJet a b p uf g).2 idxXX3 0 = g idxXX3 0 :=
    onShellJet_snd_of_ne a b p uf g (jmi_ne_of_tuple (by simp [idxXX3_eq, idxXX_eq]))
      (fun h ↦ jmi_ne_of_tuple (by simp [idxXX3_eq, idxXX_eq, idxTT_eq]) h.1)
  have h4 : (onShellJet a b p uf g).2 idxYY3 0 = g idxYY3 0 :=
    onShellJet_snd_of_ne a b p uf g (jmi_ne_of_tuple (by simp [idxYY3_eq, idxYY_eq]))
      (fun h ↦ jmi_ne_of_tuple (by simp [idxYY3_eq, idxYY_eq, idxTT_eq]) h.1)
  simp [h1, h2, h3, h4]; ring

/-- Unit coordinate perturbation on `JetMultiIndex 3 3 → Fin 2 → ℝ`. -/
def unitJet (J : JetMultiIndex 3 3) (α : Fin 2) :
    JetMultiIndex 3 3 → Fin 2 → ℝ :=
  fun (K : JetMultiIndex 3 3) (β : Fin 2) ↦ if (K : Fin 3 → ℕ) = J ∧ β = α then 1 else 0

/-- Defining formula for `unitJet`. -/
theorem unitJet_def (J : JetMultiIndex 3 3) (α : Fin 2) :
    unitJet J α =
      fun (K : JetMultiIndex 3 3) (β : Fin 2) ↦ if (K : Fin 3 → ℕ) = J ∧ β = α then 1 else 0 := by
  rfl

@[simp] theorem unitJet_apply (J : JetMultiIndex 3 3) (α : Fin 2)
    (K : JetMultiIndex 3 3) (β : Fin 2) :
    unitJet J α K β = if (K : Fin 3 → ℕ) = J ∧ β = α then 1 else 0 := by rfl

/-- Diagonal entries of `unitJet J α` equal `1`. -/
theorem unitJet_self (J : JetMultiIndex 3 3) (α : Fin 2) :
    unitJet J α J α = 1 := by simp

/-- Off-diagonal entries of `unitJet J α` vanish. -/
theorem unitJet_eq_zero_of_ne {J K : JetMultiIndex 3 3} {α β : Fin 2}
    (h : K ≠ J ∨ β ≠ α) : unitJet J α K β = 0 := by
  rw [unitJet_apply, ite_eq_right_iff]
  rintro ⟨hKJ, rfl⟩
  rcases h with hne | hne
  · exact absurd (JetMultiIndex.ext (congrFun hKJ)) hne
  · exact absurd rfl hne

/-- Every symmetry `V` of `viscoelasticPde a b` has vanishing prolongation action on every
`onShellJet a b p uf g`. -/
theorem V_prolongAction_onShellJet {a b : ℝ} {V : PdePointVectorField 3 2}
    (hsym : IsPdePointSymmetryOn Set.univ V 3 (viscoelasticPde a b))
    (p : Fin 3 → ℝ) (uf : Fin 2 → ℝ) (g : JetMultiIndex 3 3 → Fin 2 → ℝ) :
    V.prolongAction 3 (viscoelasticPde a b) (onShellJet a b p uf g) = 0 :=
  hsym _ (Set.mem_univ _) (viscoelasticPde_onShellJet a b p uf g)

end OnShellJet

/-! ### 2. Truncation, prolongation probe, and integration helpers -/

section JetProbeTools

private lemma truncJet_onShellJet_add_unitJet_of_ne {a b : ℝ} {p : Fin 3 → ℝ} {uf : Fin 2 → ℝ}
    {g₀ : JetMultiIndex 3 3 → Fin 2 → ℝ} {J₀ : JetMultiIndex 3 3}
    (hord : J₀.order = 3) (hxxt : J₀ ≠ idxXXT) (hyyt : J₀ ≠ idxYYT) :
    truncJet (Nat.le_succ 2) (onShellJet a b p uf (unitJet J₀ 0 + g₀)) =
      truncJet (Nat.le_succ 2) (onShellJet a b p uf g₀) := by
  ext
  · rfl
  · rename_i K β
    simp only [truncJet_snd_apply]
    by_cases h0 : K.castLe (Nat.le_succ 2) = 0
    · simp [h0]
    · by_cases htt : K.castLe (Nat.le_succ 2) = idxTT.castLe (by norm_num) ∧ β = 0
      · rcases htt with ⟨hK, rfl⟩
        rw [hK, onShellJet_snd_idxTT, onShellJet_snd_idxTT]
        have hxx3 : idxXX3 ≠ J₀ := fun h ↦ by
          have := congrArg JetMultiIndex.order h
          simp [idxXX3_eq, idxXX_eq] at this; omega
        have hyy3 : idxYY3 ≠ J₀ := fun h ↦ by
          have := congrArg JetMultiIndex.order h
          simp [idxYY3_eq, idxYY_eq] at this; omega
        simp only [Pi.add_apply, unitJet_eq_zero_of_ne (Or.inl hxxt.symm),
          unitJet_eq_zero_of_ne (Or.inl hyyt.symm),
          unitJet_eq_zero_of_ne (Or.inl hxx3),
          unitJet_eq_zero_of_ne (Or.inl hyy3), zero_add]
      · have hne : K.castLe (Nat.le_succ 2) ≠ J₀ := fun h ↦ by
          have ho := congrArg JetMultiIndex.order h
          rw [JetMultiIndex.order_castLe, hord] at ho
          have := K.order_le; omega
        rw [onShellJet_snd_of_ne _ _ _ _ _ h0 htt, onShellJet_snd_of_ne _ _ _ _ _ h0 htt]
        simp only [Pi.add_apply, unitJet_eq_zero_of_ne (Or.inl hne), zero_add]

private lemma onShellJet_add_unitJet_coord {a b : ℝ} {p : Fin 3 → ℝ} {uf : Fin 2 → ℝ}
    {g₀ : JetMultiIndex 3 3 → Fin 2 → ℝ} {J₀ : JetMultiIndex 3 3}
    (hord : J₀.order = 3) (hxxt : J₀ ≠ idxXXT) (hyyt : J₀ ≠ idxYYT)
    (K : JetMultiIndex 3 3) :
    (onShellJet a b p uf (unitJet J₀ 0 + g₀)).2 K 0 =
      (onShellJet a b p uf g₀).2 K 0 + if (K : Fin 3 → ℕ) = J₀ then 1 else 0 := by
  by_cases h0 : K = 0
  · subst h0
    have hz : (0 : JetMultiIndex 3 3) ≠ J₀ := fun h ↦ by
      have := congrArg JetMultiIndex.order h; simp [hord] at this
    simp only [onShellJet_snd_zero]
    split_ifs with hc
    · exact absurd (JetMultiIndex.ext (congrFun hc)) hz
    · simp
  · by_cases htt : K = idxTT.castLe (by norm_num)
    · subst htt
      have hne1 : idxTT.castLe (by norm_num : 2 ≤ 3) ≠ J₀ := fun h ↦ by
        have := congrArg JetMultiIndex.order h
        simp [idxTT_eq] at this; omega
      have hxx3 : idxXX3 ≠ J₀ := fun h ↦ by
        have := congrArg JetMultiIndex.order h
        simp [idxXX3_eq, idxXX_eq] at this; omega
      have hyy3 : idxYY3 ≠ J₀ := fun h ↦ by
        have := congrArg JetMultiIndex.order h
        simp [idxYY3_eq, idxYY_eq] at this; omega
      simp only [onShellJet_snd_idxTT, Pi.add_apply,
        unitJet_eq_zero_of_ne (Or.inl hxxt.symm),
        unitJet_eq_zero_of_ne (Or.inl hyyt.symm),
        unitJet_eq_zero_of_ne (Or.inl hxx3),
        unitJet_eq_zero_of_ne (Or.inl hyy3),
        zero_add]
      split_ifs with hc
      · exact absurd (JetMultiIndex.ext (congrFun hc)) hne1
      · simp
    · rw [onShellJet_snd_of_ne _ _ _ _ _ h0 (fun h ↦ htt h.1),
        onShellJet_snd_of_ne _ _ _ _ _ h0 (fun h ↦ htt h.1)]
      simp only [Pi.add_apply, unitJet_apply, and_true]
      ring

/-- First-order `totalDeriv` of `liftBase G` depends only on `truncJet (Nat.le_succ 2)`. -/
theorem totalDeriv_liftBase_eq_trunc {i : Fin 3}
    {G : (Fin 3 → ℝ) × (Fin 2 → ℝ) → ℝ} {w₁ w₂ : JetPoint 3 2 3}
    (hG : Differentiable ℝ G) (ht : truncJet (Nat.le_succ 2) w₁ = truncJet (Nat.le_succ 2) w₂) :
    totalDeriv i (liftBase G) w₁ = totalDeriv i (liftBase G) w₂ := by
  have h0 : w₁.1 = w₂.1 := by simpa using congrArg Prod.fst ht
  have hw0 : w₁.2 0 = w₂.2 0 := by
    have := congrArg (fun z : JetPoint 3 2 2 ↦ z.2 0) ht; simpa using this
  have hw1 : w₁.2 (JetMultiIndex.single i) = w₂.2 (JetMultiIndex.single i) := by
    have := congrArg (fun z : JetPoint 3 2 2 ↦ z.2 (JetMultiIndex.single i)) ht
    simpa using this
  rw [totalDeriv_liftBase i (hG _), totalDeriv_liftBase i (hG _), h0, hw0, hw1]

/-- Second-order `totalDeriv` of `liftBase G` depends only on `truncJet (Nat.le_succ 2)`. -/
theorem totalDeriv2_liftBase_eq_trunc {i j : Fin 3}
    {G : (Fin 3 → ℝ) × (Fin 2 → ℝ) → ℝ} {w₁ w₂ : JetPoint 3 2 3}
    (hG : ContDiff ℝ 2 G) (ht : truncJet (Nat.le_succ 2) w₁ = truncJet (Nat.le_succ 2) w₂) :
    totalDeriv i (totalDeriv j (liftBase G)) w₁ =
      totalDeriv i (totalDeriv j (liftBase G)) w₂ := by
  have h0 : w₁.1 = w₂.1 := by simpa using congrArg Prod.fst ht
  have hw0 : w₁.2 0 = w₂.2 0 := by
    have := congrArg (fun z : JetPoint 3 2 2 ↦ z.2 0) ht; simpa using this
  have hwi : w₁.2 (JetMultiIndex.single i) = w₂.2 (JetMultiIndex.single i) := by
    have := congrArg (fun z : JetPoint 3 2 2 ↦ z.2 (JetMultiIndex.single i)) ht
    simpa using this
  have hwj : w₁.2 (JetMultiIndex.single j) = w₂.2 (JetMultiIndex.single j) := by
    have := congrArg (fun z : JetPoint 3 2 2 ↦ z.2 (JetMultiIndex.single j)) ht
    simpa using this
  have hwij : w₁.2 ((JetMultiIndex.single j).addSingle i) =
      w₂.2 ((JetMultiIndex.single j).addSingle i) := by
    have := congrArg (fun z : JetPoint 3 2 2 ↦ z.2 ((JetMultiIndex.single j).addSingle i)) ht
    simpa using this
  rw [totalDeriv_totalDeriv_liftBase i j hG.contDiffAt,
    totalDeriv_totalDeriv_liftBase i j hG.contDiffAt, h0, hw0, hwi, hwj, hwij]

/-- Third-order `totalDeriv` of `liftBase G` agrees on two 3-jets sharing `truncJet 2` and the
matching 3-jet coordinate. -/
theorem totalDeriv3_liftBase_eq_trunc {i j l : Fin 3}
    {G : (Fin 3 → ℝ) × (Fin 2 → ℝ) → ℝ} {w₁ w₂ : JetPoint 3 2 3}
    (hG : ContDiff ℝ 3 G) (ht : truncJet (Nat.le_succ 2) w₁ = truncJet (Nat.le_succ 2) w₂)
    (h3 : w₁.2 (((JetMultiIndex.single l).addSingle j).addSingle i) =
      w₂.2 (((JetMultiIndex.single l).addSingle j).addSingle i)) :
    totalDeriv i (totalDeriv j (totalDeriv l (liftBase G))) w₁ =
      totalDeriv i (totalDeriv j (totalDeriv l (liftBase G))) w₂ := by
  have h0 : w₁.1 = w₂.1 := by simpa using congrArg Prod.fst ht
  have hw0 : w₁.2 0 = w₂.2 0 := by
    have := congrArg (fun z : JetPoint 3 2 2 ↦ z.2 0) ht; simpa using this
  have hws : ∀ c : Fin 3, w₁.2 (JetMultiIndex.single c) = w₂.2 (JetMultiIndex.single c) :=
    fun c ↦ by
      have := congrArg (fun z : JetPoint 3 2 2 ↦ z.2 (JetMultiIndex.single c)) ht
      simpa using this
  have hw2 : ∀ c d : Fin 3,
      w₁.2 ((JetMultiIndex.single c).addSingle d) =
        w₂.2 ((JetMultiIndex.single c).addSingle d) := fun c d ↦ by
    have := congrArg (fun z : JetPoint 3 2 2 ↦ z.2 ((JetMultiIndex.single c).addSingle d)) ht
    simpa using this
  rw [totalDeriv_totalDeriv_totalDeriv_liftBase i j l hG.contDiffAt,
    totalDeriv_totalDeriv_totalDeriv_liftBase i j l hG.contDiffAt,
    h0, hw0, hws i, hws j, hws l, hw2 i j, hw2 i l, hw2 j l, h3]

/-- First-order `totalDeriv` of a base-only function `(x, y, t) ↦ g (x, y, t)`. -/
theorem totalDeriv_liftBase_fst_only {r : ℕ} {g : (Fin 3 → ℝ) → ℝ} (hg : Differentiable ℝ g)
    (i : Fin 3) (w : JetPoint 3 2 (r + 1)) :
    totalDeriv i (liftBase (r := r) (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ g q.1)) w =
      MultiIndex.coordDeriv ℝ i g w.1 := by
  have hg' : DifferentiableAt ℝ (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ g q.1) (w.1, w.2 0) :=
    ((hg w.1).hasFDerivAt.comp (w.1, w.2 0)
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)).hasFDerivAt).differentiableAt
  rw [totalDeriv_liftBase i hg']
  have hcomp : (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ g q.1) =
      g ∘ ⇑(ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)) := rfl
  rw [hcomp, ((hg w.1).hasFDerivAt.comp (w.1, w.2 0)
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)).hasFDerivAt).fderiv]
  simp [MultiIndex.coordDeriv_apply]

/-- Second-order `totalDeriv` of a base-only function `(x, y, t) ↦ g (x, y, t)`. -/
theorem totalDeriv2_liftBase_fst_only {r : ℕ} {g : (Fin 3 → ℝ) → ℝ} (hg : ContDiff ℝ 2 g)
    (i j : Fin 3) (w : JetPoint 3 2 (r + 2)) :
    totalDeriv j (totalDeriv i (liftBase (r := r)
        (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ g q.1))) w =
      MultiIndex.coordDeriv ℝ j (MultiIndex.coordDeriv ℝ i g) w.1 := by
  have h1 : totalDeriv i (liftBase (r := r) (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ g q.1)) =
      fun z : JetPoint 3 2 (r + 1) ↦ MultiIndex.coordDeriv ℝ i g z.1 := funext fun z ↦
    totalDeriv_liftBase_fst_only (hg.differentiable (by norm_num)) i z
  have hcg : ContDiff ℝ 1 (MultiIndex.coordDeriv ℝ i g) := by
    have hfun : MultiIndex.coordDeriv ℝ i g = fun x ↦ fderiv ℝ g x (Pi.single i 1) := rfl
    rw [hfun]; exact (hg.fderiv_right le_rfl).clm_apply contDiff_const
  rw [h1, totalDeriv_def]
  have hcomp : (fun z : JetPoint 3 2 (r + 1) ↦ MultiIndex.coordDeriv ℝ i g z.1) =
      (MultiIndex.coordDeriv ℝ i g) ∘
        ⇑(ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (JetMultiIndex 3 (r + 1) → Fin 2 → ℝ)) := rfl
  have hd := (hcg.differentiable one_ne_zero w.1).hasFDerivAt.comp
    (truncJet (Nat.le_succ (r + 1)) w) (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) _).hasFDerivAt
  rw [hcomp, hd.fderiv]
  simp [MultiIndex.coordDeriv_apply]

/-- Third-order `totalDeriv` of a base-only function `(x, y, t) ↦ g (x, y, t)`. -/
theorem totalDeriv3_liftBase_fst_only {r : ℕ} {g : (Fin 3 → ℝ) → ℝ} (hg : ContDiff ℝ 3 g)
    (i j l : Fin 3) (w : JetPoint 3 2 (r + 3)) :
    totalDeriv l (totalDeriv j (totalDeriv i (liftBase (r := r)
        (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ g q.1)))) w =
      MultiIndex.coordDeriv ℝ l (MultiIndex.coordDeriv ℝ j (MultiIndex.coordDeriv ℝ i g)) w.1 := by
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have h2 : totalDeriv j (totalDeriv i (liftBase (r := r)
        (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ g q.1))) =
      fun z : JetPoint 3 2 (r + 2) ↦
        MultiIndex.coordDeriv ℝ j (MultiIndex.coordDeriv ℝ i g) z.1 :=
    funext fun z ↦ totalDeriv2_liftBase_fst_only hg2 i j z
  have hcg1 : ContDiff ℝ 2 (MultiIndex.coordDeriv ℝ i g) := by
    have hfun : MultiIndex.coordDeriv ℝ i g = fun x ↦ fderiv ℝ g x (Pi.single i 1) := rfl
    rw [hfun]; exact (hg.fderiv_right le_rfl).clm_apply contDiff_const
  have hcg2 : ContDiff ℝ 1 (MultiIndex.coordDeriv ℝ j (MultiIndex.coordDeriv ℝ i g)) := by
    have hfun : MultiIndex.coordDeriv ℝ j (MultiIndex.coordDeriv ℝ i g) =
        fun x ↦ fderiv ℝ (MultiIndex.coordDeriv ℝ i g) x (Pi.single j 1) := rfl
    rw [hfun]; exact (hcg1.fderiv_right le_rfl).clm_apply contDiff_const
  rw [h2, totalDeriv_def]
  have hcomp : (fun z : JetPoint 3 2 (r + 2) ↦
        MultiIndex.coordDeriv ℝ j (MultiIndex.coordDeriv ℝ i g) z.1) =
      (MultiIndex.coordDeriv ℝ j (MultiIndex.coordDeriv ℝ i g)) ∘
        ⇑(ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (JetMultiIndex 3 (r + 2) → Fin 2 → ℝ)) := rfl
  have hd := (hcg2.differentiable one_ne_zero w.1).hasFDerivAt.comp
    (truncJet (Nat.le_succ (r + 2)) w) (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) _).hasFDerivAt
  rw [hcomp, hd.fderiv]
  simp [MultiIndex.coordDeriv_apply]

/-- Difference of `V.prolongAction 3 (viscoelasticPde a b)` across a unit order-3 jet
perturbation `J₀ ∉ {idxXXT, idxYYT}`. -/
theorem probe_order3_diff {a b : ℝ} {V : PdePointVectorField 3 2}
    (hxi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi p.1 p.2))
    (hphi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi p.1 p.2))
    (hsym : IsPdePointSymmetryOn Set.univ V 3 (viscoelasticPde a b))
    (p : Fin 3 → ℝ) (uf : Fin 2 → ℝ) (g₀ : JetMultiIndex 3 3 → Fin 2 → ℝ)
    {J₀ : JetMultiIndex 3 3} (hord : J₀.order = 3) (hxxt : J₀ ≠ idxXXT) (hyyt : J₀ ≠ idxYYT) :
    let w₀ := onShellJet a b p uf g₀
    a * (
      (2 * ∑ k : Fin 3,
          (if ((((JetMultiIndex.single k).addSingle 0).addSingle 2 : JetMultiIndex 3 3) :
              Fin 3 → ℕ) = J₀ then 1 else 0) *
            totalDeriv 0 (liftBase (fun q ↦ V.xi q.1 q.2 k)) w₀ +
        ∑ k : Fin 3,
          (if ((((JetMultiIndex.single 0).addSingle 0).addSingle k : JetMultiIndex 3 3) :
              Fin 3 → ℕ) = J₀ then 1 else 0) *
            totalDeriv 2 (liftBase (fun q ↦ V.xi q.1 q.2 k)) w₀) +
      (2 * ∑ k : Fin 3,
          (if ((((JetMultiIndex.single k).addSingle 1).addSingle 2 : JetMultiIndex 3 3) :
              Fin 3 → ℕ) = J₀ then 1 else 0) *
            totalDeriv 1 (liftBase (fun q ↦ V.xi q.1 q.2 k)) w₀ +
        ∑ k : Fin 3,
          (if ((((JetMultiIndex.single 1).addSingle 1).addSingle k : JetMultiIndex 3 3) :
              Fin 3 → ℕ) = J₀ then 1 else 0) *
            totalDeriv 2 (liftBase (fun q ↦ V.xi q.1 q.2 k)) w₀)) = 0 := by
  let w₀ := onShellJet a b p uf g₀
  let w₁ := onShellJet a b p uf (unitJet J₀ 0 + g₀)
  have ht : truncJet (Nat.le_succ 2) w₁ = truncJet (Nat.le_succ 2) w₀ :=
    truncJet_onShellJet_add_unitJet_of_ne hord hxxt hyyt
  have h1 : w₁.1 = w₀.1 := rfl
  have h0 : w₁.2 0 = w₀.2 0 := by simp [w₁, w₀]
  have hw2 : ∀ K : JetMultiIndex 3 2, w₁.2 (K.castLe (Nat.le_succ 2)) 0 =
      w₀.2 (K.castLe (Nat.le_succ 2)) 0 := fun K ↦ by
    have := congrArg (fun z : JetPoint 3 2 2 ↦ z.2 K 0) ht; simpa using this
  have hphi0_cd : ContDiff ℝ 3 (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi q.1 q.2 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp hphi
  have hxi_cd : ∀ k : Fin 3,
      ContDiff ℝ 3 (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 k) := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).contDiff.comp hxi
  have hxxt_eq : w₁.2 idxXXT = w₀.2 idxXXT := by
    ext β
    have h0' : idxXXT ≠ 0 := jmi_ne_of_tuple (by simp [idxXXT_eq])
    have htt : idxXXT ≠ idxTT.castLe (by norm_num) :=
      jmi_ne_of_tuple (by simp [idxXXT_eq, idxTT_eq])
    rw [onShellJet_snd_of_ne _ _ _ _ _ h0' (fun h ↦ htt h.1),
      onShellJet_snd_of_ne _ _ _ _ _ h0' (fun h ↦ htt h.1)]
    simp only [Pi.add_apply, unitJet_eq_zero_of_ne (Or.inl hxxt.symm), zero_add]
  have hyyt_eq : w₁.2 idxYYT = w₀.2 idxYYT := by
    ext β
    have h0' : idxYYT ≠ 0 := jmi_ne_of_tuple (by simp [idxYYT_eq])
    have htt : idxYYT ≠ idxTT.castLe (by norm_num) :=
      jmi_ne_of_tuple (by simp [idxYYT_eq, idxTT_eq])
    rw [onShellJet_snd_of_ne _ _ _ _ _ h0' (fun h ↦ htt h.1),
      onShellJet_snd_of_ne _ _ _ _ _ h0' (fun h ↦ htt h.1)]
    simp only [Pi.add_apply, unitJet_eq_zero_of_ne (Or.inl hyyt.symm), zero_add]
  have hD1 : ∀ (c k : Fin 3),
      totalDeriv c (liftBase (fun q ↦ V.xi q.1 q.2 k)) w₁ =
        totalDeriv c (liftBase (fun q ↦ V.xi q.1 q.2 k)) w₀ := fun c k ↦
    totalDeriv_liftBase_eq_trunc ((hxi_cd k).differentiable (by norm_num)) ht
  have hD2 : ∀ (c d k : Fin 3),
      totalDeriv c (totalDeriv d (liftBase (fun q ↦ V.xi q.1 q.2 k))) w₁ =
        totalDeriv c (totalDeriv d (liftBase (fun q ↦ V.xi q.1 q.2 k))) w₀ := fun c d k ↦
    totalDeriv2_liftBase_eq_trunc ((hxi_cd k).of_le (by norm_num)) ht
  have hD3p0 :
      totalDeriv 2 (totalDeriv 0 (totalDeriv 0 (liftBase (fun q ↦ V.phi q.1 q.2 0)))) w₁ =
        totalDeriv 2 (totalDeriv 0 (totalDeriv 0 (liftBase (fun q ↦ V.phi q.1 q.2 0)))) w₀ :=
    totalDeriv3_liftBase_eq_trunc hphi0_cd ht hxxt_eq
  have hD3p1 :
      totalDeriv 2 (totalDeriv 1 (totalDeriv 1 (liftBase (fun q ↦ V.phi q.1 q.2 0)))) w₁ =
        totalDeriv 2 (totalDeriv 1 (totalDeriv 1 (liftBase (fun q ↦ V.phi q.1 q.2 0)))) w₀ :=
    totalDeriv3_liftBase_eq_trunc hphi0_cd ht hyyt_eq
  have hD3x0 : ∀ k : Fin 3,
      totalDeriv 2 (totalDeriv 0 (totalDeriv 0 (liftBase (fun q ↦ V.xi q.1 q.2 k)))) w₁ =
        totalDeriv 2 (totalDeriv 0 (totalDeriv 0 (liftBase (fun q ↦ V.xi q.1 q.2 k)))) w₀ :=
    fun k ↦ totalDeriv3_liftBase_eq_trunc (hxi_cd k) ht hxxt_eq
  have hD3x1 : ∀ k : Fin 3,
      totalDeriv 2 (totalDeriv 1 (totalDeriv 1 (liftBase (fun q ↦ V.xi q.1 q.2 k)))) w₁ =
        totalDeriv 2 (totalDeriv 1 (totalDeriv 1 (liftBase (fun q ↦ V.xi q.1 q.2 k)))) w₀ :=
    fun k ↦ totalDeriv3_liftBase_eq_trunc (hxi_cd k) ht hyyt_eq
  have hw_s : ∀ k : Fin 3, w₁.2 (JetMultiIndex.single k) 0 = w₀.2 (JetMultiIndex.single k) 0 :=
    fun k ↦ hw2 (JetMultiIndex.single k)
  have hw_2 : ∀ c d : Fin 3,
      w₁.2 ((JetMultiIndex.single c).addSingle d) 0 =
        w₀.2 ((JetMultiIndex.single c).addSingle d) 0 :=
    fun c d ↦ hw2 ((JetMultiIndex.single c).addSingle d)
  have hcoord : ∀ K : JetMultiIndex 3 3,
      w₁.2 K 0 = w₀.2 K 0 + if (K : Fin 3 → ℕ) = J₀ then 1 else 0 := fun K ↦
    onShellJet_add_unitJet_coord hord hxxt hyyt K
  have hcomm0 : ∀ k : Fin 3,
      ((JetMultiIndex.single (m := 3) (r := 0) 0).addSingle k).addSingle 2 =
        ((JetMultiIndex.single (m := 3) (r := 0) k).addSingle 0).addSingle 2 := fun k ↦ by
    ext i; simp [add_comm]
  have hcomm1 : ∀ k : Fin 3,
      ((JetMultiIndex.single (m := 3) (r := 0) 1).addSingle k).addSingle 2 =
        ((JetMultiIndex.single (m := 3) (r := 0) k).addSingle 1).addSingle 2 := fun k ↦ by
    ext i; simp [add_comm]
  have ha0 : V.prolongAction 3 (viscoelasticPde a b) w₀ = 0 :=
    V_prolongAction_onShellJet hsym p uf g₀
  have ha1 : V.prolongAction 3 (viscoelasticPde a b) w₁ = 0 :=
    V_prolongAction_onShellJet hsym p uf (unitJet J₀ 0 + g₀)
  have hdiff : V.prolongAction 3 (viscoelasticPde a b) w₁ -
      V.prolongAction 3 (viscoelasticPde a b) w₀ = 0 := by rw [ha1, ha0, sub_zero]
  rw [prolongAction_viscoelasticPde_eq a b V hxi hphi w₁,
    prolongAction_viscoelasticPde_eq a b V hxi hphi w₀] at hdiff
  rw [ht, h1, h0, hD3p0, hD3p1] at hdiff
  simp only [hD1, hD2, hD3x0, hD3x1, hw_s, hw_2, hcomm0, hcomm1, hcoord] at hdiff
  have hs_split : ∀ (f g h : Fin 3 → ℝ),
      ∑ k : Fin 3, (f k + g k) * h k = ∑ k : Fin 3, f k * h k + ∑ k : Fin 3, g k * h k :=
    fun f g h ↦ by simp only [add_mul, Finset.sum_add_distrib]
  simp only [hs_split] at hdiff
  linear_combination hdiff

/-- Extracting base, `u`-partial, and `f`-partial vanishing for `V.xi · · k` from vanishing of
`totalDeriv i (liftBase (V.xi · · k))` on all `onShellJet` points. -/
theorem probe_totalDeriv_of_order3 {a b : ℝ} {V : PdePointVectorField 3 2}
    (hxi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi p.1 p.2))
    {i k : Fin 3} (hdir : ∀ (p : Fin 3 → ℝ) (uf : Fin 2 → ℝ) (g₀ : JetMultiIndex 3 3 → Fin 2 → ℝ),
      totalDeriv i (liftBase (fun q ↦ V.xi q.1 q.2 k)) (onShellJet a b p uf g₀) = 0) :
    (∀ p uf, fderiv ℝ (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 k)
        (p, uf) (Pi.single i 1, 0) = 0) ∧
    (∀ p uf, fderiv ℝ (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 k)
        (p, uf) (0, Pi.single 0 1) = 0) ∧
    (∀ p uf, fderiv ℝ (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 k)
        (p, uf) (0, Pi.single 1 1) = 0) := by
  have hxic : Differentiable ℝ (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 k) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).contDiff.comp
      hxi).differentiable (by norm_num)
  have hbase : ∀ p uf g₀,
      fderiv ℝ (fun q ↦ V.xi q.1 q.2 k) (p, uf)
        (Pi.single i 1, (onShellJet a b p uf g₀).2 (JetMultiIndex.single i)) = 0 := by
    intro p uf g₀
    have h0 := hdir p uf g₀
    rw [totalDeriv_liftBase i (hxic _)] at h0
    simpa using h0
  have hne0 : (JetMultiIndex.single (m := 3) (r := 2) i : JetMultiIndex 3 3) ≠ 0 :=
    JetMultiIndex.single_ne_zero i
  have hne_tt : (JetMultiIndex.single (m := 3) (r := 2) i : JetMultiIndex 3 3) ≠
      idxTT.castLe (by norm_num) := fun h ↦ by
    have := congrArg JetMultiIndex.order h
    simp [idxTT_eq] at this
  have hpt : ∀ p uf,
      fderiv ℝ (fun q ↦ V.xi q.1 q.2 k) (p, uf) (Pi.single i 1, 0) = 0 := by
    intro p uf
    have h0 := hbase p uf 0
    have hs : (onShellJet a b p uf 0).2 (JetMultiIndex.single i) = 0 := by
      ext β; rw [onShellJet_snd_of_ne _ _ _ _ _ hne0 (fun h ↦ hne_tt h.1)]; rfl
    rwa [hs] at h0
  refine ⟨hpt, ?_, ?_⟩
  · intro p uf
    have h0 := hbase p uf (unitJet (JetMultiIndex.single i) 0)
    have hs : (onShellJet a b p uf (unitJet (JetMultiIndex.single i) 0)).2
        (JetMultiIndex.single i) = Pi.single (0 : Fin 2) (1 : ℝ) := by
      ext β; rw [onShellJet_snd_of_ne _ _ _ _ _ hne0 (fun h ↦ hne_tt h.1)]
      fin_cases β <;> simp
    have hsum : (Pi.single i (1 : ℝ), Pi.single (0 : Fin 2) (1 : ℝ)) =
        (Pi.single i (1 : ℝ), (0 : Fin 2 → ℝ)) +
          ((0 : Fin 3 → ℝ), Pi.single (0 : Fin 2) (1 : ℝ)) := by
      ext <;> simp
    rw [hs, hsum, map_add, hpt p uf, zero_add] at h0
    exact h0
  · intro p uf
    have h0 := hbase p uf (unitJet (JetMultiIndex.single i) 1)
    have hs : (onShellJet a b p uf (unitJet (JetMultiIndex.single i) 1)).2
        (JetMultiIndex.single i) = Pi.single (1 : Fin 2) (1 : ℝ) := by
      ext β; rw [onShellJet_snd_of_ne _ _ _ _ _ hne0 (fun h ↦ hne_tt h.1)]
      fin_cases β <;> simp
    have hsum : (Pi.single i (1 : ℝ), Pi.single (1 : Fin 2) (1 : ℝ)) =
        (Pi.single i (1 : ℝ), (0 : Fin 2 → ℝ)) +
          ((0 : Fin 3 → ℝ), Pi.single (1 : Fin 2) (1 : ℝ)) := by
      ext <;> simp
    rw [hs, hsum, map_add, hpt p uf, zero_add] at h0
    exact h0

/-- Constancy of a differentiable function along direction `v` when `dF_z(v) = 0`. -/
theorem eq_add_smul_of_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF : Differentiable ℝ F) (v : E)
    (hv : ∀ z : E, fderiv ℝ F z v = 0) (z : E) (s : ℝ) :
    F (z + s • v) = F z := by
  have hline : Differentiable ℝ (fun t : ℝ ↦ F (z + t • v)) :=
    hF.comp ((differentiable_const z).add (differentiable_id.smul_const v))
  have hderiv : ∀ t : ℝ, deriv (fun r : ℝ ↦ F (z + r • v)) t = 0 := fun t ↦ by
    have hγ : HasDerivAt (fun r : ℝ ↦ z + r • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add z
    have hd : deriv (fun r : ℝ ↦ F (z + r • v)) t = fderiv ℝ F (z + t • v) v :=
      ((hF (z + t • v)).hasFDerivAt.comp_hasDerivAt t hγ).deriv
    exact hd.trans (hv (z + t • v))
  simpa using is_const_of_deriv_eq_zero hline hderiv s 0

/-- Independence from `(u, f)` when both dependent partial derivatives vanish everywhere. -/
theorem fun_indep_dep_of_fderiv_eq_zero {F : (Fin 3 → ℝ) × (Fin 2 → ℝ) → ℝ}
    (hF : Differentiable ℝ F)
    (h0 : ∀ p uf, fderiv ℝ F (p, uf) (0, Pi.single 0 1) = 0)
    (h1 : ∀ p uf, fderiv ℝ F (p, uf) (0, Pi.single 1 1) = 0) :
    ∀ p uf, F (p, uf) = F (p, 0) := by
  intro p uf
  let uf0 : Fin 2 → ℝ := Function.update uf 1 0
  have hA : F (p, uf) = F (p, uf0) := by
    have hpt : (p, uf) =
        (p, uf0) + uf 1 • ((0 : Fin 3 → ℝ), Pi.single (1 : Fin 2) (1 : ℝ)) := by
      refine Prod.ext (by simp) (funext fun i ↦ ?_)
      by_cases hi : i = 1 <;> simp [uf0, hi]
    rw [hpt]
    exact eq_add_smul_of_fderiv_eq_zero hF _ (fun z ↦ h1 z.1 z.2) _ _
  have hB : F (p, uf0) = F (p, 0) := by
    have hpt : (p, uf0) =
        (p, (0 : Fin 2 → ℝ)) + uf 0 • ((0 : Fin 3 → ℝ), Pi.single (0 : Fin 2) (1 : ℝ)) := by
      refine Prod.ext (by simp) (funext fun i ↦ ?_)
      fin_cases i <;> simp [uf0]
    rw [hpt]
    exact eq_add_smul_of_fderiv_eq_zero hF _ (fun z ↦ h0 z.1 z.2) _ _
  exact hA.trans hB

/-- 1D integration along a coordinate axis `Pi.single i 1` on `Fin 3 → ℝ`. -/
theorem fun_line_eq_linear {g : (Fin 3 → ℝ) → ℝ} (hg : Differentiable ℝ g)
    {i : Fin 3} {m : ℝ} (z : Fin 3 → ℝ)
    (hm : ∀ s : ℝ, MultiIndex.coordDeriv ℝ i g (z + s • Pi.single i 1) = m) :
    ∀ s : ℝ, g (z + s • Pi.single i 1) = m * s + g z := by
  let h : ℝ → ℝ := fun s ↦ g (z + s • Pi.single i 1) - m * s
  have hdiff : Differentiable ℝ h :=
    (hg.comp ((differentiable_const z).add (differentiable_id.smul_const (Pi.single i 1)))).sub
      (differentiable_id.const_mul m)
  have hderiv : ∀ s : ℝ, deriv h s = 0 := fun s ↦ by
    have hγ : HasDerivAt (fun r : ℝ ↦ z + r • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) s := by
      simpa using ((hasDerivAt_id s).smul_const (Pi.single i (1 : ℝ))).const_add z
    have hh := ((hg (z + s • Pi.single i 1)).hasFDerivAt.comp_hasDerivAt s hγ).fun_sub
      ((hasDerivAt_id s).const_mul m)
    have hde : deriv h s = fderiv ℝ g (z + s • Pi.single i 1) (Pi.single i 1) - m * 1 := hh.deriv
    have hcd : fderiv ℝ g (z + s • Pi.single i 1) (Pi.single i 1) =
        MultiIndex.coordDeriv ℝ i g (z + s • Pi.single i 1) := rfl
    rw [hde, hcd, hm s]; ring
  intro s
  have hconst := is_const_of_deriv_eq_zero hdiff hderiv s 0
  simp only [h, zero_smul, add_zero, mul_zero, sub_zero] at hconst
  linarith

/-- 1D integration of a scalar function `A : ℝ → ℝ` with constant derivative `m`. -/
theorem fun1_eq_linear {A : ℝ → ℝ} (hA : Differentiable ℝ A) {m : ℝ}
    (hm : ∀ s : ℝ, deriv A s = m) (s : ℝ) : A s = m * s + A 0 := by
  let h : ℝ → ℝ := fun t ↦ A t - m * t
  have hdiff : Differentiable ℝ h := hA.sub (differentiable_id.const_mul m)
  have hderiv : ∀ t : ℝ, deriv h t = 0 := fun t ↦ by
    have hh := (hA t).hasDerivAt.fun_sub ((hasDerivAt_id t).const_mul m)
    have hde : deriv h t = deriv A t - m * 1 := hh.deriv
    rw [hde, hm t]; ring
  have hconst := is_const_of_deriv_eq_zero hdiff hderiv s 0
  simp only [h, mul_zero, sub_zero] at hconst
  linarith

end JetProbeTools

end Papers.arxiv_2110_06849
