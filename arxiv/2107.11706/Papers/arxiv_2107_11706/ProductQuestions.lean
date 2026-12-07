module
/- Source paper attribution (adapted work):
   Adapted from Noam Benson-Tilsen, Samuel Brock, Brandon Faunce, Monish Kumar, Noah Dokko Stein,
   and Joshua Zelinsky, "Total Difference Chromatic Numbers of Regular Infinite Graphs" ("Total
   Difference Labeling of Regular Infinite Graphs"), arXiv:2107.11706v3 (arXiv:2107.11706),
   https://arxiv.org/abs/2107.11706 (DOI: 10.2140/involve.2023.16.765).
   Copyright © 2021 the authors. Licensed under Creative Commons Attribution 4.0 International
   (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode (provided without warranties; see
   Section 5 Disclaimer of Warranties). This Lean 4 file is an AI-generated formalization adapted
   from the source paper with modifications; no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2107_11706.BoundedDegreeInfinite

/-!
# Questions 19 and 20 on Cartesian Products of Graphs

This module resolves both Cartesian-product questions posed in Section 4 ("Cloning and hypercubes")
of `arXiv:2107.11706v3` under standard Lean axioms (`Theorem 18` for `K_m □ G` lives in
`Papers.arxiv_2107_11706.CartesianProducts`):

1. **Question 19 (`boxProdUpperBound`, `totalDiffChromaticNumber_boxProd_le_boxProdUpperBound`)**:
   Affirmative resolution using `emaxDegree_le_pred_of_hasTotalDiffLabeling`,
   `emaxDegree_boxProd_le`, and `totalDiffChromaticNumber_le_minWellSpacedMax_sq_add_one`:
   $$\chi_{td}(G_1 \mathbin{\square} G_2) \le
     E\!\left((\chi_{td}(G_1) - 1 + \chi_{td}(G_2) - 1)^2 + 1\right).$$
2. **Question 20 (`totalDiffChromaticNumber_bot_boxProd`,
   `totalDiffChromaticNumber_bot_unit_lt_boxProd`)**: Complete dichotomy on the two readings of
   "non-empty graph $H$": if $H$ merely has a nonempty vertex set (`H = ⊥` on `PUnit`), then
   $\chi_{td}(H \mathbin{\square} G) = \chi_{td}(G)$ for every graph $G$; if $H$ has at least one
   edge, then $G := K_1$ satisfies $\chi_{td}(H \mathbin{\square} G) = \chi_{td}(H) \ge 3 > 1 =
   \chi_{td}(G)$.

## Source correspondence

Corresponds to Section 4 (lines 1208–1217) of `arXiv:2107.11706v3`
(`main.tex`):
- Question 19 (lines 1210–1211): `boxProdUpperBound`, `boxProdUpperBound_def`,
  `boxProdUpperBound_zero_left`, `boxProdUpperBound_zero_right`, `boxProdUpperBound_top_left`,
  `boxProdUpperBound_top_right`, `boxProdUpperBound_coe`,
  `totalDiffChromaticNumber_boxProd_le_boxProdUpperBound`, `exists_function_boxProd_le_enat`,
  `exists_function_boxProd_le_nat`.
- Question 20 (lines 1215–1216): `totalDiffChromaticNumber_bot_boxProd`,
  `forall_exists_nonempty_boxProd_eq`, `totalDiffChromaticNumber_bot_unit_lt_boxProd`,
  `exists_graph_lt_boxProd_of_exists_adj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_11706

open SimpleGraph

/-! ### 1. Question 19: Universal Box-Product Bound in Terms of `χ_td(G₁)` and `χ_td(G₂)` -/

section BoxProdQuestion19

universe u v

/-- Explicit bounding function `boxProdUpperBound : ℕ∞ → ℕ∞ → ℕ∞` answering Question 19:
`(0, _)` or `(_, 0)` maps to `0`, finite positive `(x, y)` maps to `E((x - 1 + y - 1)^2 + 1)`, and
infinite `⊤` (with positive counterpart) maps to `⊤`. -/
noncomputable def boxProdUpperBound (x y : ℕ∞) : ℕ∞ :=
  if x = 0 ∨ y = 0 then 0
  else if x = ⊤ then ⊤
  else if y = ⊤ then ⊤
  else (minWellSpacedMax (((x.toNat - 1) + (y.toNat - 1)) ^ 2 + 1) : ℕ∞)

/-- Definitional expansion of `boxProdUpperBound`. -/
lemma boxProdUpperBound_def (x y : ℕ∞) :
    boxProdUpperBound x y =
      if x = 0 ∨ y = 0 then 0
      else if x = ⊤ then ⊤
      else if y = ⊤ then ⊤
      else (minWellSpacedMax (((x.toNat - 1) + (y.toNat - 1)) ^ 2 + 1) : ℕ∞) := by
  rfl

@[simp, grind =]
theorem boxProdUpperBound_zero_left (y : ℕ∞) : boxProdUpperBound 0 y = 0 := by
  rw [boxProdUpperBound_def, ite_eq_left (Or.inl rfl)]

@[simp, grind =]
theorem boxProdUpperBound_zero_right (x : ℕ∞) : boxProdUpperBound x 0 = 0 := by
  rw [boxProdUpperBound_def, ite_eq_left (Or.inr rfl)]

@[simp, grind =]
theorem boxProdUpperBound_top_left {y : ℕ∞} (hy : y ≠ 0) :
    boxProdUpperBound ⊤ y = ⊤ := by
  rw [boxProdUpperBound_def, ite_eq_right (by simp [hy]), ite_eq_left rfl]

@[simp, grind =]
theorem boxProdUpperBound_top_right {x : ℕ∞} (hx : x ≠ 0) :
    boxProdUpperBound x ⊤ = ⊤ := by
  rw [boxProdUpperBound_def, ite_eq_right (by simp [hx])]
  by_cases htop : x = ⊤
  · rw [ite_eq_left htop]
  · rw [ite_eq_right htop, ite_eq_left rfl]

@[simp, grind =]
theorem boxProdUpperBound_coe (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    boxProdUpperBound (a : ℕ∞) (b : ℕ∞) =
      (minWellSpacedMax (((a - 1) + (b - 1)) ^ 2 + 1) : ℕ∞) := by
  rw [boxProdUpperBound_def]
  have ha0 : (a : ℕ∞) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hb0 : (b : ℕ∞) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  simp [ha0, hb0, ENat.natCast_ne_top]

/-- **Affirmative answer to Question 19**: for all simple graphs `G₁` and `G₂` (finite or
infinite),
`totalDiffChromaticNumber (G₁ □ G₂) ≤ boxProdUpperBound (totalDiffChromaticNumber G₁)
(totalDiffChromaticNumber G₂)`. -/
theorem totalDiffChromaticNumber_boxProd_le_boxProdUpperBound {V : Type u} {W : Type v}
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    totalDiffChromaticNumber (G₁ □ G₂) ≤
      boxProdUpperBound (totalDiffChromaticNumber G₁) (totalDiffChromaticNumber G₂) := by
  by_cases h0 : totalDiffChromaticNumber G₁ = 0 ∨ totalDiffChromaticNumber G₂ = 0
  · rw [boxProdUpperBound_def, ite_eq_left h0]
    have hE : IsEmpty (V × W) := by
      rcases h0 with h1 | h2
      · have := totalDiffChromaticNumber_eq_zero_iff.mp h1
        exact ⟨fun p ↦ isEmptyElim p.1⟩
      · have := totalDiffChromaticNumber_eq_zero_iff.mp h2
        exact ⟨fun p ↦ isEmptyElim p.2⟩
    rw [totalDiffChromaticNumber_eq_zero_iff.mpr hE]
  · push Not at h0
    rcases eq_or_ne (totalDiffChromaticNumber G₁) ⊤ with htop1 | hfin1
    · rw [boxProdUpperBound_def, ite_eq_right (by tauto), ite_eq_left htop1]
      exact le_top
    · rcases eq_or_ne (totalDiffChromaticNumber G₂) ⊤ with htop2 | hfin2
      · rw [boxProdUpperBound_def, ite_eq_right (by tauto), ite_eq_right hfin1,
          ite_eq_left htop2]
        exact le_top
      · lift totalDiffChromaticNumber G₁ to ℕ using hfin1 with a ha
        lift totalDiffChromaticNumber G₂ to ℕ using hfin2 with b hb
        have ha1 : 1 ≤ a := by
          by_contra hlt
          have ha0 : (a : ℕ∞) = 0 := by exact_mod_cast (by omega : a = 0)
          exact h0.1 ha0
        have hb1 : 1 ≤ b := by
          by_contra hlt
          have hb0 : (b : ℕ∞) = 0 := by exact_mod_cast (by omega : b = 0)
          exact h0.2 hb0
        have htdl1 : HasTotalDiffLabeling G₁ a :=
          totalDiffChromaticNumber_le_coe_iff.mp ha.symm.le
        have htdl2 : HasTotalDiffLabeling G₂ b :=
          totalDiffChromaticNumber_le_coe_iff.mp hb.symm.le
        have hd1 : emaxDegree G₁ ≤ ((a - 1 : ℕ) : ℕ∞) :=
          emaxDegree_le_pred_of_hasTotalDiffLabeling htdl1
        have hd2 : emaxDegree G₂ ≤ ((b - 1 : ℕ) : ℕ∞) :=
          emaxDegree_le_pred_of_hasTotalDiffLabeling htdl2
        have hd_prod : emaxDegree (G₁ □ G₂) ≤ (((a - 1) + (b - 1) : ℕ) : ℕ∞) := by
          calc emaxDegree (G₁ □ G₂)
              ≤ emaxDegree G₁ + emaxDegree G₂ := emaxDegree_boxProd_le G₁ G₂
            _ ≤ ((a - 1 : ℕ) : ℕ∞) + ((b - 1 : ℕ) : ℕ∞) := add_le_add hd1 hd2
            _ = (((a - 1) + (b - 1) : ℕ) : ℕ∞) := by push_cast; rfl
        have hΔ_lt : emaxDegree (G₁ □ G₂) < ⊤ :=
          hd_prod.trans_lt (ENat.natCast_lt_top _)
        have htoNat : (emaxDegree (G₁ □ G₂)).toNat ≤ (a - 1) + (b - 1) := by
          exact_mod_cast (ENat.natCast_toNat hΔ_lt.ne).symm ▸ hd_prod
        have hmain := totalDiffChromaticNumber_le_minWellSpacedMax_sq_add_one hΔ_lt
        have hmono : minWellSpacedMax ((emaxDegree (G₁ □ G₂)).toNat ^ 2 + 1) ≤
            minWellSpacedMax (((a - 1) + (b - 1)) ^ 2 + 1) :=
          strictMono_minWellSpacedMax.monotone (by nlinarith)
        rw [boxProdUpperBound_coe a b ha1 hb1]
        exact hmain.trans (Nat.cast_le.mpr hmono)

/-- Question 19 over `ℕ∞`: existence of `f : ℕ∞ → ℕ∞ → ℕ∞` bounding `χ_td(G₁ □ G₂)` by
`f (χ_td G₁) (χ_td G₂)` across all simple graphs. -/
theorem exists_function_boxProd_le_enat :
    ∃ f : ℕ∞ → ℕ∞ → ℕ∞, ∀ {V : Type u} {W : Type v} (G₁ : SimpleGraph V) (G₂ : SimpleGraph W),
      totalDiffChromaticNumber (G₁ □ G₂) ≤
        f (totalDiffChromaticNumber G₁) (totalDiffChromaticNumber G₂) :=
  ⟨boxProdUpperBound, fun G₁ G₂ ↦ totalDiffChromaticNumber_boxProd_le_boxProdUpperBound G₁ G₂⟩

/-- Question 19 over `ℕ`: existence of `f : ℕ → ℕ → ℕ` bounding `χ_td(G₁ □ G₂)` for all graphs
of finite total difference chromatic number. -/
theorem exists_function_boxProd_le_nat :
    ∃ f : ℕ → ℕ → ℕ, ∀ {V : Type u} {W : Type v} (G₁ : SimpleGraph V) (G₂ : SimpleGraph W),
      totalDiffChromaticNumber G₁ < ⊤ → totalDiffChromaticNumber G₂ < ⊤ →
        totalDiffChromaticNumber (G₁ □ G₂) ≤
          (f (totalDiffChromaticNumber G₁).toNat (totalDiffChromaticNumber G₂).toNat : ℕ∞) := by
  refine ⟨fun x y ↦ if x = 0 ∨ y = 0 then 0 else minWellSpacedMax (((x - 1) + (y - 1)) ^ 2 + 1),
    fun G₁ G₂ h1 h2 ↦ ?_⟩
  have h := totalDiffChromaticNumber_boxProd_le_boxProdUpperBound G₁ G₂
  lift totalDiffChromaticNumber G₁ to ℕ using h1.ne with a ha
  lift totalDiffChromaticNumber G₂ to ℕ using h2.ne with b hb
  simp only [ENat.toNat_natCast]
  by_cases hab : a = 0 ∨ b = 0
  · simp only [hab, ↓reduceIte, Nat.cast_zero]
    rw [boxProdUpperBound_def, ite_eq_left (by rcases hab with rfl | rfl <;> simp)] at h
    exact h
  · push Not at hab
    simp only [show ¬(a = 0 ∨ b = 0) by omega, ↓reduceIte]
    rwa [boxProdUpperBound_coe a b (by omega) (by omega)] at h

end BoxProdQuestion19

/-! ### 2. Question 20: Strict Increase Under Non-Empty Cartesian Products -/

section BoxProdQuestion20

universe u v

/-- Taking the Cartesian product with any nonempty edgeless graph `⊥ : SimpleGraph W` preserves
`totalDiffChromaticNumber G`. -/
theorem totalDiffChromaticNumber_bot_boxProd {W : Type*} [Nonempty W] {V : Type*}
    (G : SimpleGraph V) :
    totalDiffChromaticNumber ((⊥ : SimpleGraph W) □ G) = totalDiffChromaticNumber G := by
  obtain ⟨w₀⟩ := ‹Nonempty W›
  refine le_antisymm ?_ ?_
  · rw [totalDiffChromaticNumber_def G]
    refine le_sInf ?_
    rintro _ ⟨k, rfl, hk⟩
    obtain ⟨f, hf⟩ := hasTotalDiffLabeling_iff_vertex.mp hk
    rw [totalDiffChromaticNumber_le_coe_iff, hasTotalDiffLabeling_iff_vertex]
    refine ⟨fun p ↦ f p.2, ?_⟩
    obtain ⟨hIcc, hne, hnd, hns, hnst⟩ := isTotalDiffVertexLabeling_iff.mp hf
    rw [hasLabelDouble_iff] at hnd
    rw [hasLabelSandwich_iff] at hns
    rw [hasLabelStaircase_iff] at hnst
    rw [isTotalDiffVertexLabeling_iff, hasLabelDouble_iff, hasLabelSandwich_iff,
      hasLabelStaircase_iff]
    refine ⟨fun p ↦ hIcc p.2, fun p q hadj ↦ ?_, ?_, ?_, ?_⟩
    · rcases (boxProd_adj (G := (⊥ : SimpleGraph W)) (H := G)).mp hadj with ⟨hbot, _⟩ | ⟨hG, _⟩
      · exact False.elim hbot
      · exact hne hG
    · rintro ⟨p, q, hadj, hEq⟩
      rcases (boxProd_adj (G := (⊥ : SimpleGraph W)) (H := G)).mp hadj with ⟨hbot, _⟩ | ⟨hG, _⟩
      · exact False.elim hbot
      · exact hnd ⟨p.2, q.2, hG, hEq⟩
    · rintro ⟨p, q, r, h1, h2, hpr, hEq⟩
      rcases (boxProd_adj (G := (⊥ : SimpleGraph W)) (H := G)).mp h1 with ⟨hb1, _⟩ | ⟨hg1, hpq⟩
      · exact False.elim hb1
      · rcases (boxProd_adj (G := (⊥ : SimpleGraph W)) (H := G)).mp h2 with
          ⟨hb2, _⟩ | ⟨hg2, hqr⟩
        · exact False.elim hb2
        · have hne2 : p.2 ≠ r.2 := fun h ↦ hpr (Prod.ext (hpq.trans hqr) h)
          exact hns ⟨p.2, q.2, r.2, hg1, hg2, hne2, hEq⟩
    · rintro ⟨p, q, r, h1, h2, hpr, hEq⟩
      rcases (boxProd_adj (G := (⊥ : SimpleGraph W)) (H := G)).mp h1 with ⟨hb1, _⟩ | ⟨hg1, hpq⟩
      · exact False.elim hb1
      · rcases (boxProd_adj (G := (⊥ : SimpleGraph W)) (H := G)).mp h2 with
          ⟨hb2, _⟩ | ⟨hg2, hqr⟩
        · exact False.elim hb2
        · have hne2 : p.2 ≠ r.2 := fun h ↦ hpr (Prod.ext (hpq.trans hqr) h)
          exact hnst ⟨p.2, q.2, r.2, hg1, hg2, hne2, hEq⟩
  · let φ : G ↪g (⊥ : SimpleGraph W) □ G :=
      { toFun := fun v ↦ (w₀, v)
        inj' := fun _ _ h ↦ (Prod.mk.inj h).2
        map_rel_iff' := by
          intro a b
          change ((⊥ : SimpleGraph W) □ G).Adj (w₀, a) (w₀, b) ↔ G.Adj a b
          simp [boxProd_adj] }
    exact totalDiffChromaticNumber_le_of_embedding φ

/-- **Negative resolution of Question 20 under vertex-nonemptiness**: for every graph `G`, there
exists a vertex-nonempty graph `H` (for instance `⊥` on `PUnit` or any nonempty edgeless graph)
such that `totalDiffChromaticNumber (H □ G) = totalDiffChromaticNumber G`. -/
theorem forall_exists_nonempty_boxProd_eq {V : Type u} (G : SimpleGraph V) :
    ∃ (W : Type v) (_ : Nonempty W) (H : SimpleGraph W),
      totalDiffChromaticNumber (H □ G) = totalDiffChromaticNumber G :=
  ⟨PUnit.{v + 1}, ⟨PUnit.unit⟩, ⊥, totalDiffChromaticNumber_bot_boxProd G⟩

/-- **Positive resolution of Question 20 under edge-nonemptiness**: taking `G := (⊥ : SimpleGraph
Unit)` (`K_1`), every simple graph `H` having at least one edge satisfies
`totalDiffChromaticNumber (⊥ : SimpleGraph Unit) < totalDiffChromaticNumber (H □ ⊥)`. -/
theorem totalDiffChromaticNumber_bot_unit_lt_boxProd {W : Type*} (H : SimpleGraph W)
    (hE : ∃ u w : W, H.Adj u w) :
    totalDiffChromaticNumber (⊥ : SimpleGraph Unit) <
      totalDiffChromaticNumber (H □ (⊥ : SimpleGraph Unit)) := by
  obtain ⟨u, w, huw⟩ := hE
  let emb : completeGraph (Fin 2) ↪g H □ (⊥ : SimpleGraph Unit) :=
    { toFun := fun i ↦ (if i = 0 then u else w, ())
      inj' := fun i j h ↦ by
        have hv : (if i = 0 then u else w) = (if j = 0 then u else w) := (Prod.mk.inj h).1
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
        interval_cases i <;> interval_cases j <;> simp_all [huw.ne]
      map_rel_iff' := fun {i j} ↦ by
        change (H □ (⊥ : SimpleGraph Unit)).Adj
          (if i = 0 then u else w, ()) (if j = 0 then u else w, ()) ↔
            (completeGraph (Fin 2)).Adj i j
        simp only [boxProd_adj, bot_adj, and_true, completeGraph_eq_top, top_adj]
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
        interval_cases i <;> interval_cases j <;> simp [huw, huw.symm] }
  have h3 : (3 : ℕ∞) ≤ totalDiffChromaticNumber (H □ (⊥ : SimpleGraph Unit)) :=
    totalDiffChromaticNumber_completeGraph_fin_two ▸ totalDiffChromaticNumber_le_of_embedding emb
  rw [totalDiffChromaticNumber_bot]
  exact lt_of_lt_of_le (by decide : (1 : ℕ∞) < 3) h3

/-- Existential form of the affirmative resolution of Question 20 for edge-nonempty graphs `H`. -/
theorem exists_graph_lt_boxProd_of_exists_adj :
    ∃ (G : SimpleGraph Unit), ∀ {W : Type u} (H : SimpleGraph W),
      (∃ w₁ w₂ : W, H.Adj w₁ w₂) →
        totalDiffChromaticNumber G < totalDiffChromaticNumber (H □ G) :=
  ⟨⊥, fun H hE ↦ totalDiffChromaticNumber_bot_unit_lt_boxProd H hE⟩

end BoxProdQuestion20

end Papers.arxiv_2107_11706

end
