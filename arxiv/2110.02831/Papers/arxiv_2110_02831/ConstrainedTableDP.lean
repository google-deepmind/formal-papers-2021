module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Luc Baril and Sergey Kirgizov,
   "Lattice paths with a first return decomposition constrained by the maximal height of a
   pattern", arXiv:2110.02831 (v1), https://arxiv.org/abs/2110.02831. Original paper copyright
   (c) 2021 Jean-Luc Baril and Sergey Kirgizov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2110_02831.DPState

/-!
# Prefix Quadratic Solver and Verified Boundary-Height Dynamic Program for Tables 1–4

Two verified prefix-enumeration engines supporting Sections 3.1–3.2 of `arXiv:2110.02831v2`:

1. **Prefix quadratic polynomial solver**: reduces bounded-degree checks of rational/algebraic
   solutions to `IsAnchoredMobiusRecurrence` in `ℤ⟦X⟧` (`mobius_table_values_of_clear_poly`,
   `dyck_table_values_of_amp_poly`, `motzkinSeries_table1_values`) to polynomial arithmetic on
   `List ℤ`.
2. **Verified boundary-height dynamic program (`dpLayers`, `dpTableCounts`)**: enumerates
   first-return decompositions using `DPState` across all four path families (`PathFamily`) for
   any nonempty pattern `π` (`1 ≤ π.length`), proving exact equality with `dyckConstrainedSeries`,
   `motzkinConstrainedSeries`, `skewDyckConstrainedSeries`, and `skewMotzkinConstrainedSeries`.

## Source correspondence (`arXiv:2110.02831v2`)

- Sections 3.1–3.2 (Table 1–4 prefix verifications, L449–458, L470–481, L584–594, L609–616):
  `mobius_table_values_of_clear_poly`, `dyck_table_values_of_amp_poly`,
  `motzkinSeries_table1_values`, `dpLayers`, `dpTableCounts`, `table_dyck_eq_dpTableCounts`,
  `table_motzkin_eq_dpTableCounts`, `table_skewDyck_eq_dpTableCounts`,
  `table_skewMotzkin_eq_dpTableCounts`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_02831

open Combinatorics PowerSeries
open scoped PowerSeries

/-! ### Prefix quadratic polynomial solver over `ℤ⟦X⟧` -/

private lemma eq_coeff_of_poly_quadratic {A P F₂ F₁ F₀ : ℤ⟦X⟧} {m : ℕ}
    (hF₂ : constantCoeff F₂ = 0) (hF₁ : constantCoeff F₁ = -1 ∨ constantCoeff F₁ = 1)
    (hA : F₂ * A ^ 2 + F₁ * A + F₀ = 0)
    (hP : ∀ n ≤ m, coeff n (F₂ * P ^ 2 + F₁ * P + F₀) = 0) : ∀ n ≤ m, coeff n A = coeff n P := by
  let G : ℤ⟦X⟧ := F₁ + F₂ * (A + P); let D : ℤ⟦X⟧ := A - P
  have hGD : G * D = (F₂ * A ^ 2 + F₁ * A + F₀) - (F₂ * P ^ 2 + F₁ * P + F₀) := by
    dsimp [G, D]; ring
  have hG0 : coeff 0 G = constantCoeff F₁ := by rw [coeff_zero_eq_constantCoeff]; simp [G, hF₂]
  have hD : ∀ n ≤ m, coeff n D = 0 := fun n hnm ↦ by
    induction n using Nat.strong_induction_on with | _ n ih =>
    have hm : coeff n (G * D) = 0 := by rw [hGD, hA, zero_sub, map_neg, hP n hnm, neg_zero]
    rw [coeff_mul, Finset.sum_eq_single (0, n) (fun ⟨p₁, p₂⟩ hp hne ↦ by
      have hs := Finset.mem_antidiagonal.mp hp
      have hp₁ : p₁ ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by dsimp at hs; omega))
      rw [ih p₂ (by dsimp at hs; omega) (by dsimp at hs; omega), mul_zero])
      (fun hn ↦ absurd (Finset.mem_antidiagonal.mpr (Nat.zero_add n)) hn), hG0] at hm
    rcases hF₁ with hc | hc <;> rw [hc] at hm <;> linarith
  intro n hnm; have hn := hD n hnm; dsimp [D] at hn; rw [map_sub] at hn; omega

/-- Truncated polynomial in `ℤ⟦X⟧` represented by a coefficient list `List ℤ`. -/
noncomputable def truncSeries : List ℤ → ℤ⟦X⟧
  | [] => 0
  | c :: cs => (c : ℤ⟦X⟧) + X * truncSeries cs

/-- Base case `truncSeries [] = 0`. -/
@[simp] theorem truncSeries_nil : truncSeries [] = 0 := by unfold truncSeries; rfl

/-- Cons step `truncSeries (c :: cs) = c + X * truncSeries cs`. -/
@[simp] theorem truncSeries_cons (c : ℤ) (cs : List ℤ) :
    truncSeries (c :: cs) = (c : ℤ⟦X⟧) + X * truncSeries cs := by
  conv_lhs => unfold truncSeries

private lemma coeff_zero_truncSeries_cons (c : ℤ) (cs : List ℤ) :
    coeff 0 (truncSeries (c :: cs)) = c := by simp

private lemma coeff_succ_truncSeries_cons (c : ℤ) (cs : List ℤ) (n : ℕ) :
    coeff (n + 1) (truncSeries (c :: cs)) = coeff n (truncSeries cs) := by
  rw [truncSeries_cons, map_add, coeff_succ_X_mul, ← map_intCast (C : ℤ →+* ℤ⟦X⟧) c, coeff_C,
    ite_eq_right (by omega), zero_add]

private lemma coeff_truncSeries_getElem : ∀ (cs : List ℤ) (i : ℕ) (hi : i < cs.length),
    coeff i (truncSeries cs) = cs[i]
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => by simp
  | _ :: cs, i + 1, hi => (coeff_succ_truncSeries_cons _ _ _).trans
      (coeff_truncSeries_getElem cs i (by simp at hi; omega))

/-- Polynomial addition on coefficient lists. -/
@[expose] def polyAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

/-- Polynomial subtraction on coefficient lists. -/
@[expose] def polySub (xs ys : List ℤ) : List ℤ := polyAdd xs (ys.map (-1 * ·))

/-- Polynomial multiplication on coefficient lists. -/
@[expose] def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => [] | x :: xs, ys => polyAdd (ys.map (x * ·)) (0 :: polyMul xs ys)

/-- Quadratic polynomial evaluation `f₂ * p^2 + f₁ * p + f₀` on coefficient lists. -/
@[expose] def polyQuad (f₂ f₁ f₀ p : List ℤ) : List ℤ :=
  polyAdd (polyAdd (polyMul f₂ (polyMul p p)) (polyMul f₁ p)) f₀

/-- Coefficient lookup on a coefficient list. -/
@[expose] def polyCoeff : List ℤ → ℕ → ℤ
  | [], _ => 0 | x :: _, 0 => x | _ :: xs, n + 1 => polyCoeff xs n

/-- Boolean check that coefficients `0 ≤ n ≤ m` vanish. -/
@[expose] def polyZeroUpTo (xs : List ℤ) (m : ℕ) : Bool :=
  (List.range (m + 1)).all fun n ↦ polyCoeff xs n == 0

private lemma truncSeries_polyAdd : ∀ xs ys : List ℤ,
    truncSeries (polyAdd xs ys) = truncSeries xs + truncSeries ys
  | [], ys => by simp [polyAdd]
  | x :: xs, [] => by simp [polyAdd]
  | x :: xs, y :: ys => by
    simp only [polyAdd, truncSeries_cons, Int.cast_add]; rw [truncSeries_polyAdd xs ys]; ring

private lemma truncSeries_map_mul (c : ℤ) : ∀ xs : List ℤ,
    truncSeries (xs.map (c * ·)) = (c : ℤ⟦X⟧) * truncSeries xs
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, truncSeries_cons, Int.cast_mul]; rw [truncSeries_map_mul c xs]; ring

private lemma truncSeries_polySub (xs ys : List ℤ) :
    truncSeries (polySub xs ys) = truncSeries xs - truncSeries ys := by
  rw [polySub, truncSeries_polyAdd, truncSeries_map_mul (-1) ys]; push_cast; ring

private lemma truncSeries_polyMul : ∀ xs ys : List ℤ,
    truncSeries (polyMul xs ys) = truncSeries xs * truncSeries ys
  | [], _ => by simp [polyMul]
  | x :: xs, ys => by
    simp only [polyMul, truncSeries_polyAdd, truncSeries_map_mul, truncSeries_cons, Int.cast_zero,
      zero_add]; rw [truncSeries_polyMul xs ys]; ring

private lemma truncSeries_polyQuad (f₂ f₁ f₀ p : List ℤ) :
    truncSeries (polyQuad f₂ f₁ f₀ p) =
      truncSeries f₂ * truncSeries p ^ 2 + truncSeries f₁ * truncSeries p + truncSeries f₀ := by
  simp only [polyQuad, truncSeries_polyAdd, truncSeries_polyMul, sq]

private lemma coeff_truncSeries : ∀ (xs : List ℤ) (n : ℕ), coeff n (truncSeries xs) = polyCoeff xs n
  | [], _ => by simp [polyCoeff]
  | _ :: _, 0 => by simp [polyCoeff]
  | _ :: xs, n + 1 => by rw [coeff_succ_truncSeries_cons, coeff_truncSeries xs n]; rfl

private lemma polyZeroUpTo_spec {xs : List ℤ} {m : ℕ} (h : polyZeroUpTo xs m = true) :
    ∀ n ≤ m, coeff n (truncSeries xs) = 0 := fun n hn ↦ by
  rw [coeff_truncSeries]
  simp only [polyZeroUpTo, List.all_eq_true, List.mem_range, beq_iff_eq] at h; exact h n (by omega)

private lemma table_values_of_unit_quad_poly {S F₂ F₁ F₀ U : ℤ⟦X⟧} {c₀ : ℤ} {cs : List ℤ}
    (hU : IsUnit U) (hA : U * (F₂ * S ^ 2 + F₁ * S + F₀) = 0)
    (hP : ∀ n ≤ cs.length,
      coeff n (F₂ * truncSeries (c₀ :: cs) ^ 2 + F₁ * truncSeries (c₀ :: cs) + F₀) = 0)
    (hF₂ : constantCoeff F₂ = 0) (hF₁ : constantCoeff F₁ = -1 ∨ constantCoeff F₁ = 1) :
    (List.range cs.length).map (fun i ↦ coeff (i + 1) S) = cs :=
  have hc := eq_coeff_of_poly_quadratic hF₂ hF₁ (hU.mul_right_eq_zero.mp hA) hP
  List.ext_getElem (by simp) fun i _ hi₂ ↦ by
    simp only [List.getElem_map, List.getElem_range]
    rw [hc (i + 1) (by omega), coeff_succ_truncSeries_cons, coeff_truncSeries_getElem cs i hi₂]

/-- Three-term polynomial sum helper. -/
@[expose] def pA3 (a b c : List ℤ) : List ℤ := polyAdd (polyAdd a b) c

/-- Four-term polynomial subtraction helper. -/
@[expose] def pS4 (a b c d : List ℤ) : List ℤ := polySub (polySub (polySub a b) c) d

/-- Three-term polynomial product helper. -/
@[expose] def pM3 (a b c : List ℤ) : List ℤ := polyMul (polyMul a b) c

/-- Cleared quadratic `S ^ 2` coefficient polynomial for anchored Möbius recurrences. -/
@[expose] def mobiusClearedF₂ (p d q u v : List ℤ) : List ℤ :=
  pM3 (polyMul p p) (polyMul d d) (pA3 q v u)

/-- Cleared quadratic `S` coefficient polynomial for anchored Möbius recurrences. -/
@[expose] def mobiusClearedF₁ (p d q u v : List ℤ) : List ℤ :=
  polyAdd (pS4 ((pM3 (polyMul p p) d (polyMul v (pA3 q u v))).map (-1 * ·))
    (pM3 (polyMul d d) q p) (pM3 (polyMul d d) p v) (polyMul d (polyMul d d)))
    (polyMul (pM3 p d (polyAdd (polyMul p q) d)) (pA3 q v u))

/-- Cleared quadratic constant-term polynomial for anchored Möbius recurrences. -/
@[expose] def mobiusClearedF₀ (p d q u v : List ℤ) : List ℤ :=
  (pS4 (pM3 (polyMul p p) q (polyMul v (pA3 q u v)))
    (polyMul (polyMul d p) (polyMul q u)) (polyMul (polyMul d d) u)
    (polyMul (polyMul d d) v)).map (-1 * ·)

private lemma truncSeries_mobiusClearedF₂ (p d q u v : List ℤ) :
    truncSeries (mobiusClearedF₂ p d q u v) =
      truncSeries p ^ 2 * truncSeries d ^ 2 * (truncSeries q + truncSeries v + truncSeries u) := by
  simp only [mobiusClearedF₂, pM3, pA3, truncSeries_polyMul, truncSeries_polyAdd, sq]

private lemma truncSeries_mobiusClearedF₁ (p d q u v : List ℤ) :
    truncSeries (mobiusClearedF₁ p d q u v) =
      (-truncSeries p ^ 2 * truncSeries d * truncSeries v *
          (truncSeries q + truncSeries u + truncSeries v) -
        truncSeries d ^ 2 * truncSeries q * truncSeries p -
        truncSeries d ^ 2 * truncSeries p * truncSeries v - truncSeries d ^ 3) +
        truncSeries p * truncSeries d * (truncSeries p * truncSeries q + truncSeries d) *
          (truncSeries q + truncSeries v + truncSeries u) := by
  simp only [mobiusClearedF₁, pM3, pA3, pS4, truncSeries_polyAdd, truncSeries_polySub,
    truncSeries_map_mul, truncSeries_polyMul]; ring

private lemma truncSeries_mobiusClearedF₀ (p d q u v : List ℤ) :
    truncSeries (mobiusClearedF₀ p d q u v) =
      -(truncSeries p ^ 2 * truncSeries q * truncSeries v *
          (truncSeries q + truncSeries u + truncSeries v) -
        truncSeries d * truncSeries p * truncSeries q * truncSeries u -
        truncSeries d ^ 2 * truncSeries u - truncSeries d ^ 2 * truncSeries v) := by
  simp only [mobiusClearedF₀, pM3, pA3, pS4, truncSeries_polySub, truncSeries_polyAdd,
    truncSeries_map_mul, truncSeries_polyMul]; ring

/-- Prefix extraction for any anchored Möbius recurrence solution `S` whose parameters `q, A_r, v₀`
clear by a polynomial `truncSeries dL`. -/
theorem mobius_table_values_of_clear_poly {S : ℤ⟦X⟧} {r : ℕ} {p q : ℤ⟦X⟧}
    {A : ℕ → ℤ⟦X⟧} (pL dL qL uL vL cs : List ℤ) {v₀ : ℤ⟦X⟧}
    (hrec : IsAnchoredMobiusRecurrence r p q A) (hp0 : constantCoeff p = 0)
    (hconv : ∀ n, ∃ K, ∀ k ≥ K, coeff n (partialSeriesSum A k) = coeff n S)
    (hsub : partialSeriesSum A r - A r = v₀)
    (hpL : truncSeries pL = p) (hq : truncSeries dL * q = truncSeries qL)
    (hu : truncSeries dL * A r = truncSeries uL) (hv : truncSeries dL * v₀ = truncSeries vL)
    (hF₂ : polyCoeff (mobiusClearedF₂ pL dL qL uL vL) 0 = 0)
    (hF₁ : polyCoeff (mobiusClearedF₁ pL dL qL uL vL) 0 = -1)
    (hrem : polyZeroUpTo (polyQuad (mobiusClearedF₂ pL dL qL uL vL)
      (mobiusClearedF₁ pL dL qL uL vL) (mobiusClearedF₀ pL dL qL uL vL) (1 :: cs))
      cs.length = true) :
    (List.range cs.length).map (fun i ↦ coeff (i + 1) S) = cs := by
  have hq0 := mobius_quadratic_eq_zero hp0 hrec hconv; rw [hsub] at hq0
  have hclr' : truncSeries (mobiusClearedF₂ pL dL qL uL vL) * S ^ 2 +
      truncSeries (mobiusClearedF₁ pL dL qL uL vL) * S +
      truncSeries (mobiusClearedF₀ pL dL qL uL vL) = 0 := by
    rw [truncSeries_mobiusClearedF₂, truncSeries_mobiusClearedF₁, truncSeries_mobiusClearedF₀, hpL]
    linear_combination clear_mobius_quadratic hq hu hv hq0
  exact table_values_of_unit_quad_poly (U := 1) (c₀ := 1) isUnit_one (by rw [one_mul]; exact hclr')
    (by rw [← truncSeries_polyQuad]; exact polyZeroUpTo_spec hrem)
    (by rw [← coeff_zero_eq_constantCoeff, coeff_truncSeries, hF₂])
    (Or.inl (by rw [← coeff_zero_eq_constantCoeff, coeff_truncSeries, hF₁]))

/-- Dyck specialization of `mobius_table_values_of_clear_poly` at `p = X`, `q = 0`. -/
theorem dyck_table_values_of_amp_poly {π : List SkewMotzkinStep} {r : ℕ}
    (hr : patternAmplitude π = r) (hr1 : 1 ≤ r) (dL uL vL cs : List ℤ)
    (hsub : partialSeriesSum (dyckConstrainedFiberSeries ℤ π) r -
      dyckConstrainedFiberSeries ℤ π r = dyckConstrainedFiberSeries ℤ π 0)
    (hu : truncSeries dL * dyckConstrainedFiberSeries ℤ π r = truncSeries uL)
    (hv : truncSeries dL * dyckConstrainedFiberSeries ℤ π 0 = truncSeries vL)
    (hF₂ : polyCoeff (mobiusClearedF₂ [0, 1] dL [] uL vL) 0 = 0)
    (hF₁ : polyCoeff (mobiusClearedF₁ [0, 1] dL [] uL vL) 0 = -1)
    (hrem : polyZeroUpTo (polyQuad (mobiusClearedF₂ [0, 1] dL [] uL vL)
      (mobiusClearedF₁ [0, 1] dL [] uL vL) (mobiusClearedF₀ [0, 1] dL [] uL vL) (1 :: cs))
      cs.length = true) :
    (List.range cs.length).map (fun i ↦ coeff (i + 1) (dyckConstrainedSeries ℤ π)) = cs :=
  mobius_table_values_of_clear_poly [0, 1] dL [] uL vL cs
    (by simpa [hr] using
      isAnchoredMobiusRecurrence_dyckConstrainedFiberSeries_of_one_le ℤ (π := π) (hr ▸ hr1))
    constantCoeff_X (exists_coeff_partialSeriesSum_dyckConstrainedFiberSeries_eq ℤ π)
    hsub (by simp) (by simp) hu hv hF₂ hF₁ hrem

/-- First 8 Motzkin numbers (`1 ≤ n ≤ 8`): `[1, 2, 4, 9, 21, 51, 127, 323]`. -/
theorem motzkinSeries_table1_values :
    (List.range 8).map (fun i ↦ coeff (i + 1) (motzkinSeries ℤ)) =
      [1, 2, 4, 9, 21, 51, 127, 323] :=
  table_values_of_unit_quad_poly (F₂ := X ^ 2) (F₁ := X - 1) (F₀ := 1) (U := 1) (c₀ := 1)
    (cs := [1, 2, 4, 9, 21, 51, 127, 323]) isUnit_one
    (by rw [one_mul, show X ^ 2 * motzkinSeries ℤ ^ 2 + (X - 1) * motzkinSeries ℤ + 1 =
      (X ^ 2 * motzkinSeries ℤ ^ 2 + X * motzkinSeries ℤ + 1) - motzkinSeries ℤ by ring,
      PowerSeries.motzkinSeries_eq (R := ℤ), sub_self])
    (by have hx2 : (X : ℤ⟦X⟧) ^ 2 = truncSeries [0, 0, 1] := by simp; ring
        have hx1 : (X : ℤ⟦X⟧) - 1 = truncSeries [-1, 1] := by simp; ring
        have h1 : (1 : ℤ⟦X⟧) = truncSeries [1] := by simp
        rw [hx2, hx1, h1, ← truncSeries_polyQuad]; exact polyZeroUpTo_spec (by decide))
    (by simp) (Or.inl (by simp))

/-! ### Association-list DP bag operations and layer invariants -/

/-- Insert or accumulate `(st, c)` into an association list of DP states and counts. -/
@[expose] def addStateCount (st : DPState) (c : ℕ) : List (DPState × ℕ) → List (DPState × ℕ)
  | [] => if c = 0 then [] else [(st, c)]
  | (k, v) :: xs =>
    if k == st then (k, v + c) :: xs else (k, v) :: addStateCount st c xs

/-- Apply a deterministic transition `DPState → Option DPState` over a state layer. -/
@[expose] def foldLayer1 (step : DPState → Option DPState)
    (xs acc : List (DPState × ℕ)) : List (DPState × ℕ) :=
  xs.foldl (fun m (st, c) ↦
    match step st with | some st' => addStateCount st' c m | none => m) acc

/-- Apply a binary product transition `DPState → DPState → Option DPState` across two layers. -/
@[expose] def foldLayer2 (combine : DPState → DPState → Option DPState)
    (xs ys acc : List (DPState × ℕ)) : List (DPState × ℕ) :=
  xs.foldl (fun m (st₁, c₁) ↦
    ys.foldl (fun m' (st₂, c₂) ↦
      match combine st₁ st₂ with
      | some st' => addStateCount st' (c₁ * c₂) m'
      | none => m') m) acc

/-- Total number of paths recorded in a DP state layer. -/
@[expose] def bagTotal (xs : List (DPState × ℕ)) : ℕ :=
  (xs.map Prod.snd).sum

/-- Count recorded for a specific state `st` in a DP layer. -/
def bagCount (xs : List (DPState × ℕ)) (st : DPState) : ℕ :=
  (xs.map fun p ↦ if p.1 = st then p.2 else 0).sum

private lemma addStateCount_nodup {st : DPState} {c : ℕ} : ∀ {xs : List (DPState × ℕ)},
    (xs.map Prod.fst).Nodup → ((addStateCount st c xs).map Prod.fst).Nodup
  | [], _ => by by_cases hc : c = 0 <;> simp [addStateCount, hc]
  | (k, v) :: xs, hnd => by
    simp only [addStateCount]
    by_cases heq : (k == st)
    · simpa [heq] using hnd
    · have hmem : ∀ {s : DPState} {xs : List (DPState × ℕ)},
          s ∈ (addStateCount st c xs).map Prod.fst → s = st ∨ s ∈ xs.map Prod.fst := by
        intro s xs; induction xs with
        | nil => by_cases hc : c = 0 <;> simp [addStateCount, hc]
        | cons p ys ih =>
          rcases p with ⟨k', v'⟩; simp only [addStateCount]
          by_cases hk : (k' == st)
          · simp only [hk, ↓reduceIte, List.map_cons, List.mem_cons]
            rintro (rfl | h) <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr h)]
          · simp only [hk, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.mem_cons]
            rintro (rfl | h)
            · exact Or.inr (Or.inl rfl)
            · exact (ih h).elim Or.inl (Or.inr ∘ Or.inr)
      simp only [List.map_cons, List.nodup_cons] at hnd
      have hne : k ≠ st := fun h ↦ heq (beq_iff_eq.mpr h)
      simp only [heq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      exact ⟨fun h ↦ (hmem h).elim hne hnd.1, addStateCount_nodup hnd.2⟩

private lemma bagCount_cons (p : DPState × ℕ) (xs : List (DPState × ℕ)) (st : DPState) :
    bagCount (p :: xs) st = (if p.1 = st then p.2 else 0) + bagCount xs st := rfl

private lemma bagCount_addStateCount (st₀ : DPState) (c : ℕ) (xs : List (DPState × ℕ))
    (st : DPState) :
    bagCount (addStateCount st₀ c xs) st = bagCount xs st + (if st₀ = st then c else 0) := by
  induction xs with
  | nil =>
    by_cases hc : c = 0
    · simp [addStateCount, bagCount, hc]
    · simp only [addStateCount, hc, ↓reduceIte, bagCount, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, zero_add, eq_comm]
  | cons p xs ih =>
    rcases p with ⟨k, v⟩; simp only [addStateCount]
    by_cases hk : (k == st₀)
    · have hkeq : k = st₀ := beq_iff_eq.mp hk
      simp only [hk, ↓reduceIte, bagCount_cons]
      subst hkeq
      by_cases hst : k = st
      · simp only [hst, ↓reduceIte]; omega
      · simp only [hst, ↓reduceIte, add_zero]
    · have hne : k ≠ st₀ := fun h ↦ hk (beq_iff_eq.mpr h)
      simp only [hk, Bool.false_eq_true, ↓reduceIte, bagCount_cons, ih]
      by_cases hst : st₀ = st
      · subst hst; simp only [↓reduceIte]; omega
      · simp only [hst, ↓reduceIte, add_zero]

private lemma list_sum_nodup {xs : List (DPState × ℕ)} (hnd : (xs.map Prod.fst).Nodup)
    (g : DPState → ℕ) :
    (xs.map fun p ↦ p.2 * g p.1).sum =
      ∑ st ∈ (xs.map Prod.fst).toFinset, bagCount xs st * g st := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rcases p with ⟨k, v⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hk0 : bagCount xs k = 0 := by
      simp only [bagCount, List.sum_eq_zero_iff, List.mem_map, Prod.exists, forall_exists_index,
        and_imp]
      intro _ a b hm hy
      rw [← hy]; split_ifs with heq
      · exact absurd (heq ▸ List.mem_map.mpr ⟨(a, b), hm, rfl⟩) hnd.1
      · rfl
    have hrest : ∀ st ∈ (xs.map Prod.fst).toFinset,
        bagCount ((k, v) :: xs) st = bagCount xs st := fun st hst ↦ by
      have hne : k ≠ st := fun h ↦ hnd.1 (h ▸ List.mem_toFinset.mp hst)
      simp [bagCount, hne]
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simp [hnd.1]),
      Finset.sum_congr rfl (fun st hst ↦ by rw [hrest st hst]), ← ih hnd.2]
    have hbk : bagCount ((k, v) :: xs) k = v := by
      change (if k = k then v else 0) + bagCount xs k = v; simp [hk0]
    rw [hbk]

private lemma bagTotal_eq_sum_bagCount {xs : List (DPState × ℕ)} (hnd : (xs.map Prod.fst).Nodup) :
    bagTotal xs = ∑ st ∈ (xs.map Prod.fst).toFinset, bagCount xs st := by
  simpa [bagTotal] using list_sum_nodup hnd (fun _ ↦ 1)

private lemma mem_map_fst_of_bagCount_pos {xs : List (DPState × ℕ)} {st : DPState}
    (hpos : 0 < bagCount xs st) : st ∈ xs.map Prod.fst := by
  by_contra hno
  have hz : bagCount xs st = 0 := by
    simp only [bagCount, List.sum_eq_zero_iff, List.mem_map, Prod.exists, forall_exists_index,
      and_imp]
    intro _ k v hm hy
    rw [← hy]; split_ifs with heq
    · exact absurd (heq ▸ List.mem_map.mpr ⟨(k, v), hm, rfl⟩) hno
    · rfl
  omega

private lemma bagCount_foldl1 (step : DPState → Option DPState) :
    ∀ (xs acc : List (DPState × ℕ)) (st : DPState),
      bagCount (foldLayer1 step xs acc) st =
        bagCount acc st + (xs.map fun p ↦ if step p.1 = some st then p.2 else 0).sum
  | [], acc, st => by simp [foldLayer1]
  | (k, v) :: xs, acc, st => by
    simp only [foldLayer1, List.foldl_cons, List.map_cons, List.sum_cons]
    cases hst : step k with
    | none =>
      change bagCount (foldLayer1 step xs acc) st = _
      rw [bagCount_foldl1 step xs acc st]; simp
    | some st' =>
      change bagCount (foldLayer1 step xs (addStateCount st' v acc)) st = _
      rw [bagCount_foldl1, bagCount_addStateCount]
      by_cases h : st' = st
      · subst h; simp only [↓reduceIte]; omega
      · simp only [Option.some.injEq, h, ↓reduceIte, add_zero, zero_add]

private lemma foldl1_nodup (step : DPState → Option DPState) :
    ∀ (xs acc : List (DPState × ℕ)),
      (acc.map Prod.fst).Nodup → ((foldLayer1 step xs acc).map Prod.fst).Nodup
  | [], acc, hnd => hnd
  | (k, _) :: xs, acc, hnd => by
    simp only [foldLayer1, List.foldl_cons]
    cases step k with
    | none => exact foldl1_nodup step xs acc hnd
    | some _ => exact foldl1_nodup step xs _ (addStateCount_nodup hnd)

private lemma bagCount_foldl2 (combine : DPState → DPState → Option DPState) :
    ∀ (xs ys acc : List (DPState × ℕ)) (st : DPState),
      bagCount (foldLayer2 combine xs ys acc) st =
        bagCount acc st +
          (xs.map fun p ↦ (ys.map fun q ↦
            if combine p.1 q.1 = some st then p.2 * q.2 else 0).sum).sum
  | [], _, acc, st => by simp [foldLayer2]
  | (k, v) :: xs, ys, acc, st => by
    simp only [foldLayer2, List.foldl_cons, List.map_cons, List.sum_cons]
    have hinner : ∀ (zs acc' : List (DPState × ℕ)),
        bagCount (zs.foldl (fun m' q ↦ match combine k q.1 with
          | some st' => addStateCount st' (v * q.2) m' | none => m') acc') st =
          bagCount acc' st +
            (zs.map fun q ↦ if combine k q.1 = some st then v * q.2 else 0).sum := by
      intro zs; induction zs with
      | nil => intro _; simp
      | cons q zs ih =>
        intro acc'; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        cases hq : combine k q.1 with
        | none => simp [ih]
        | some st' =>
          rw [ih, bagCount_addStateCount]
          by_cases h : st' = st
          · subst h; simp only [↓reduceIte]; omega
          · simp only [Option.some.injEq, h, ↓reduceIte, add_zero, zero_add]
    have houter := bagCount_foldl2 combine xs ys
      (ys.foldl (fun m' q ↦ match combine k q.1 with
        | some st' => addStateCount st' (v * q.2) m' | none => m') acc) st
    rw [foldLayer2] at houter; rw [houter, hinner]; omega

private lemma foldl2_nodup (combine : DPState → DPState → Option DPState) :
    ∀ (xs ys acc : List (DPState × ℕ)),
      (acc.map Prod.fst).Nodup → ((foldLayer2 combine xs ys acc).map Prod.fst).Nodup
  | [], _, acc, hnd => hnd
  | (k, v) :: xs, ys, acc, hnd => by
    simp only [foldLayer2, List.foldl_cons]
    have hinner : ∀ (zs acc' : List (DPState × ℕ)), (acc'.map Prod.fst).Nodup →
        ((zs.foldl (fun m' q ↦ match combine k q.1 with
          | some st' => addStateCount st' (v * q.2) m' | none => m') acc').map Prod.fst).Nodup := by
      intro zs; induction zs with
      | nil => intro _ h; exact h
      | cons q zs ih =>
        intro acc' h; simp only [List.foldl_cons]
        cases combine k q.1 with
        | none => exact ih acc' h
        | some _ => exact ih _ (addStateCount_nodup h)
    exact foldl2_nodup combine xs ys _ (hinner ys acc hnd)

private lemma sum_map_eq_card_filter1 {α : Type*} {S : Finset α}
    (stateOf : α → DPState) {xs : List (DPState × ℕ)} (hnd : (xs.map Prod.fst).Nodup)
    (hxs : ∀ st, bagCount xs st = (S.filter fun a ↦ stateOf a = st).card)
    (step : DPState → Option DPState) (st : DPState) :
    (xs.map fun p ↦ if step p.1 = some st then p.2 else 0).sum =
      (S.filter fun a ↦ step (stateOf a) = some st).card := by
  have hsub : ∀ a ∈ S, stateOf a ∈ (xs.map Prod.fst).toFinset := fun a ha ↦
    List.mem_toFinset.mpr (mem_map_fst_of_bagCount_pos
      (by rw [hxs]; exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩))
  rw [show (xs.map fun p ↦ if step p.1 = some st then p.2 else 0) =
      (xs.map fun p ↦ p.2 * (if step p.1 = some st then 1 else 0)) by
    congr 1; ext p; split_ifs <;> simp]
  rw [list_sum_nodup hnd (fun s ↦ if step s = some st then 1 else 0),
    Finset.card_eq_sum_card_fiberwise (f := stateOf)
      (fun a ha ↦ hsub a (Finset.mem_filter.mp ha).1)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hxs s]
  split_ifs with hs
  · rw [mul_one]; congr 1; ext a; simp only [Finset.mem_filter]
    exact ⟨fun ⟨ha, he⟩ ↦ ⟨⟨ha, he ▸ hs⟩, he⟩, fun ⟨⟨ha, _⟩, he⟩ ↦ ⟨ha, he⟩⟩
  · rw [mul_zero, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha heq; rw [← heq] at hs; exact hs (Finset.mem_filter.mp ha).2

private lemma sum_map_eq_card_filter2 {α β : Type*}
    {S₁ : Finset α} {S₂ : Finset β} (stA : α → DPState) (stB : β → DPState)
    {xs ys : List (DPState × ℕ)} (hndx : (xs.map Prod.fst).Nodup)
    (hndy : (ys.map Prod.fst).Nodup)
    (hxs : ∀ st, bagCount xs st = (S₁.filter fun a ↦ stA a = st).card)
    (hys : ∀ st, bagCount ys st = (S₂.filter fun b ↦ stB b = st).card)
    (combine : DPState → DPState → Option DPState) (st : DPState) :
    (xs.map fun p ↦ (ys.map fun q ↦
        if combine p.1 q.1 = some st then p.2 * q.2 else 0).sum).sum =
      ((S₁ ×ˢ S₂).filter fun ab ↦ combine (stA ab.1) (stB ab.2) = some st).card := by
  have hsubA : ∀ a ∈ S₁, stA a ∈ (xs.map Prod.fst).toFinset := fun a ha ↦
    List.mem_toFinset.mpr (mem_map_fst_of_bagCount_pos
      (by rw [hxs]; exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩))
  have hsubB : ∀ b ∈ S₂, stB b ∈ (ys.map Prod.fst).toFinset := fun b hb ↦
    List.mem_toFinset.mpr (mem_map_fst_of_bagCount_pos
      (by rw [hys]; exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, rfl⟩⟩))
  have hrw : ∀ s₁, (ys.map fun q ↦ if combine s₁ q.1 = some st then q.2 else 0).sum =
      ∑ s₂ ∈ (ys.map Prod.fst).toFinset,
        if combine s₁ s₂ = some st then bagCount ys s₂ else 0 := fun s₁ ↦ by
    rw [show (ys.map fun q ↦ if combine s₁ q.1 = some st then q.2 else 0) =
        (ys.map fun q ↦ q.2 * (if combine s₁ q.1 = some st then 1 else 0)) by
      congr 1; ext q; split_ifs <;> simp]
    rw [list_sum_nodup hndy (fun s₂ ↦ if combine s₁ s₂ = some st then 1 else 0)]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_; split_ifs <;> simp
  rw [show (xs.map fun p ↦ (ys.map fun q ↦
      if combine p.1 q.1 = some st then p.2 * q.2 else 0).sum) =
      (xs.map fun p ↦ p.2 * (ys.map fun q ↦
        if combine p.1 q.1 = some st then q.2 else 0).sum) by
    congr 1; ext p; rw [← List.sum_map_mul_left]; congr 1; congr 1; ext q
    split_ifs <;> simp]
  rw [list_sum_nodup hndx (fun s₁ ↦
    (ys.map fun q ↦ if combine s₁ q.1 = some st then q.2 else 0).sum)]
  simp_rw [hrw]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun ab : α × β ↦ (stA ab.1, stB ab.2))
    (fun ab hab ↦ Finset.mem_product.mpr ⟨hsubA ab.1 (Finset.mem_product.mp
      (Finset.mem_filter.mp hab).1).1, hsubB ab.2 (Finset.mem_product.mp
      (Finset.mem_filter.mp hab).1).2⟩), Finset.sum_product]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
  rw [hxs s₁, hys s₂]
  split_ifs with hc
  · rw [← Finset.card_product]; congr 1; ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Prod.mk.injEq]
    exact ⟨fun ⟨⟨ha, heq1⟩, ⟨hb, heq2⟩⟩ ↦ ⟨⟨⟨ha, hb⟩, by rw [heq1, heq2, hc]⟩, heq1, heq2⟩,
      fun ⟨⟨⟨ha, hb⟩, _⟩, heq1, heq2⟩ ↦ ⟨⟨ha, heq1⟩, ⟨hb, heq2⟩⟩⟩
  · rw [mul_zero, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ hab heq; simp only [Prod.mk.injEq] at heq
    have h := (Finset.mem_filter.mp hab).2
    rw [heq.1, heq.2] at h; exact hc h

private lemma foldl_list_bagCount (step : List (DPState × ℕ) → ℕ → List (DPState × ℕ))
    (g : ℕ → DPState → ℕ) :
    ∀ (ms : List ℕ) (acc : List (DPState × ℕ)),
      (acc.map Prod.fst).Nodup →
      (∀ acc' m, m ∈ ms → (acc'.map Prod.fst).Nodup → ((step acc' m).map Prod.fst).Nodup) →
      (∀ acc' m, m ∈ ms → (acc'.map Prod.fst).Nodup → ∀ st,
        bagCount (step acc' m) st = bagCount acc' st + g m st) →
      ((ms.foldl step acc).map Prod.fst).Nodup ∧
        ∀ st, bagCount (ms.foldl step acc) st = bagCount acc st + (ms.map (fun m ↦ g m st)).sum
  | [], acc, hnd, _, _ => ⟨hnd, fun _ ↦ by simp⟩
  | m :: ms, acc, hnd, hstep, hbc => by
    have hm : m ∈ m :: ms := List.mem_cons_self
    have ih := foldl_list_bagCount step g ms (step acc m) (hstep acc m hm hnd)
      (fun a x hx ↦ hstep a x (List.mem_cons_of_mem m hx))
      (fun a x hx ↦ hbc a x (List.mem_cons_of_mem m hx))
    refine ⟨ih.1, fun st ↦ ?_⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih.2 st, hbc acc m hm hnd st]
    omega

/-- Merge all `(st, c)` entries from `src` into `dst`. -/
@[expose] def mergeBags (src dst : List (DPState × ℕ)) : List (DPState × ℕ) :=
  src.foldl (fun acc (st, c) ↦ addStateCount st c acc) dst

/-- One pairwise-merging pass over a list of DP state bags. -/
@[expose] def pairMerge : List (List (DPState × ℕ)) → List (List (DPState × ℕ))
  | [] => []
  | [a] => [a]
  | a :: b :: rest => mergeBags a b :: pairMerge rest

/-- Bounded-fuel balanced tree merge of DP state bags. -/
@[expose] def treeMergeAux : ℕ → List (List (DPState × ℕ)) → List (DPState × ℕ)
  | 0, xs => xs.foldl (fun acc b ↦ mergeBags b acc) []
  | _ + 1, [] => []
  | _ + 1, [a] => a
  | k + 1, xs => treeMergeAux k (pairMerge xs)

/-- Balanced tree merge of a list of DP state bags. -/
@[expose] def treeMerge (xs : List (List (DPState × ℕ))) : List (DPState × ℕ) :=
  treeMergeAux xs.length xs

private lemma mergeBags_nodup : ∀ (src dst : List (DPState × ℕ)),
    (dst.map Prod.fst).Nodup → ((mergeBags src dst).map Prod.fst).Nodup
  | [], _, hnd => hnd
  | (st, c) :: src, dst, hnd =>
    mergeBags_nodup src (addStateCount st c dst) (addStateCount_nodup hnd)

private lemma bagCount_mergeBags : ∀ (src dst : List (DPState × ℕ)) (st : DPState),
    bagCount (mergeBags src dst) st = bagCount dst st + bagCount src st
  | [], dst, st => by simp [mergeBags, bagCount]
  | (k, v) :: src, dst, st => by
    change bagCount (mergeBags src (addStateCount k v dst)) st = _
    rw [bagCount_mergeBags src, bagCount_addStateCount, bagCount_cons]
    dsimp; omega

private lemma pairMerge_nodup : ∀ {bs : List (List (DPState × ℕ))},
    (∀ b ∈ bs, (b.map Prod.fst).Nodup) → ∀ b ∈ pairMerge bs, (b.map Prod.fst).Nodup
  | [], _ => fun _ h ↦ by simp [pairMerge] at h
  | [a], ha => fun b hb ↦ by
    simp only [pairMerge, List.mem_singleton] at hb; subst hb; exact ha b (by simp)
  | a :: b :: rest, hab => fun c hc ↦ by
    simp only [pairMerge, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact mergeBags_nodup a b (hab b (by simp))
    · exact pairMerge_nodup (fun x hx ↦ hab x (by simp [hx])) c hc

private lemma bagCount_pairMerge : ∀ (bs : List (List (DPState × ℕ))) (st : DPState),
    ((pairMerge bs).map fun b ↦ bagCount b st).sum = (bs.map fun b ↦ bagCount b st).sum
  | [], _ => rfl
  | [a], _ => rfl
  | a :: b :: rest, st => by
    simp only [pairMerge, List.map_cons, List.sum_cons, bagCount_mergeBags,
      bagCount_pairMerge rest st]
    omega

private lemma treeMergeAux_nodup : ∀ (k : ℕ) (bs : List (List (DPState × ℕ))),
    (∀ b ∈ bs, (b.map Prod.fst).Nodup) → ((treeMergeAux k bs).map Prod.fst).Nodup
  | 0, bs, _ => by
    have hfold : ∀ (ls : List (List (DPState × ℕ))) (acc : List (DPState × ℕ)),
        (acc.map Prod.fst).Nodup →
        ((ls.foldl (fun acc b ↦ mergeBags b acc) acc).map Prod.fst).Nodup := by
      intro ls; induction ls with
      | nil => intro acc h; exact h
      | cons b ls ih => intro acc h; exact ih _ (mergeBags_nodup b acc h)
    exact hfold bs [] List.nodup_nil
  | _ + 1, [], _ => List.nodup_nil
  | _ + 1, [a], ha => ha a (by simp)
  | k + 1, a :: b :: rest, hab =>
    treeMergeAux_nodup k (pairMerge (a :: b :: rest)) (pairMerge_nodup hab)

private lemma bagCount_treeMergeAux : ∀ (k : ℕ) (bs : List (List (DPState × ℕ))) (st : DPState),
    bagCount (treeMergeAux k bs) st = (bs.map fun b ↦ bagCount b st).sum
  | 0, bs, st => by
    have hfold : ∀ (ls : List (List (DPState × ℕ))) (acc : List (DPState × ℕ)),
        bagCount (ls.foldl (fun acc b ↦ mergeBags b acc) acc) st =
          bagCount acc st + (ls.map fun b ↦ bagCount b st).sum := by
      intro ls; induction ls with
      | nil => intro acc; simp
      | cons b ls ih =>
        intro acc
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, bagCount_mergeBags]
        omega
    simpa [treeMergeAux, bagCount] using hfold bs []
  | _ + 1, [], _ => by simp [treeMergeAux, bagCount]
  | _ + 1, [a], _ => by simp [treeMergeAux]
  | k + 1, a :: b :: rest, st => by
    simp only [treeMergeAux, bagCount_treeMergeAux k, bagCount_pairMerge]

private lemma treeMerge_nodup {bs : List (List (DPState × ℕ))}
    (hbs : ∀ b ∈ bs, (b.map Prod.fst).Nodup) : ((treeMerge bs).map Prod.fst).Nodup :=
  treeMergeAux_nodup bs.length bs hbs

private lemma bagCount_treeMerge (bs : List (List (DPState × ℕ))) (st : DPState) :
    bagCount (treeMerge bs) st = (bs.map fun b ↦ bagCount b st).sum :=
  bagCount_treeMergeAux bs.length bs st

/-! ### Dynamic program and verified equality with constrained generating series -/

/-- Safe layer lookup helper on a `prev` stack `[layer (n-1), ..., layer 0]`. -/
@[expose] def getPrevLayer (prev : List (List (DPState × ℕ))) (m : ℕ) : List (DPState × ℕ) :=
  prev[(prev.length - 1) - m]?.getD []

/-- Compute layer `n ≥ 1` of DP states and counts from `prev = [layer (n-1), ..., layer 0]`. -/
@[expose] def dpNextLayer (fam : PathFamily) (π : List SkewMotzkinStep) (n : ℕ)
    (prev : List (List (DPState × ℕ))) : List (DPState × ℕ) :=
  let k := π.length - 1
  let acc0 : List (DPState × ℕ) :=
    if fam = .motzkin ∨ fam = .skewMotzkin then
      foldLayer1 (fun st ↦ if st.h == 0 then some (dpConcat k π (flatZeroState π) st) else none)
        (getPrevLayer prev (n - 1)) []
    else []
  let sh := if fam = .dyck ∨ fam = .skewDyck then 1 else 2
  let acc1 :=
    if sh ≤ n then
      treeMerge <| acc0 :: (List.range (n - sh + 1)).map fun i ↦
        let j := n - sh - i
        let leftL := foldLayer1 (fun st ↦ some (dpLiftArch k π .down st))
          (getPrevLayer prev i) []
        foldLayer2 (fun st1' st2 ↦ if st2.h ≤ st1'.h then some (dpConcat k π st1' st2) else none)
          leftL (getPrevLayer prev j) []
    else acc0
  let acc2 :=
    if (fam = .skewDyck ∨ fam = .skewMotzkin) ∧ sh + 1 ≤ n then
      foldLayer1 (fun st ↦ some (dpLiftArch k π .left st)) (getPrevLayer prev (n - sh)) acc1
    else acc1
  if fam = .skewMotzkin ∧ 3 ≤ n then
    treeMerge <| acc2 :: (List.range (n - 3)).map fun i1 ↦
      let i := i1 + 1
      let j := n - 3 - i
      let leftL := foldLayer1 (fun st ↦ some (dpLiftArch k π .left st)) (getPrevLayer prev i) []
      let flatR := foldLayer1
        (fun st ↦ if st.h == 0 then some (dpConcat k π (flatZeroState π) st) else none)
        (getPrevLayer prev j) []
      foldLayer2 (fun st1' st2' ↦ some (dpConcat k π st1' st2')) leftL flatR []
  else acc2

/-- Dynamic-programming stack `[layer N, ..., layer 0]` for constrained paths of sizes `0..N`. -/
@[expose] def dpLayers (fam : PathFamily) (π : List SkewMotzkinStep) :
    ℕ → List (List (DPState × ℕ))
  | 0 => [[(emptyState, 1)]]
  | n + 1 =>
    let prev := dpLayers fam π n
    dpNextLayer fam π (n + 1) prev :: prev

/-- Prefix counts `[a_1, ..., a_N]` over `ℤ` for constrained paths in family `fam` and pattern `π`.
-/
@[expose] def dpTableCounts (fam : PathFamily) (π : List SkewMotzkinStep) (N : ℕ) : List ℤ :=
  let layers := dpLayers fam π N
  (List.range N).map fun i ↦ (bagTotal (getPrevLayer layers (i + 1)) : ℤ)

private lemma dpLayers_length (fam : PathFamily) (π : List SkewMotzkinStep) (N : ℕ) :
    (dpLayers fam π N).length = N + 1 := by
  induction N with | zero => rfl | succ n ih => simp [dpLayers, ih]

private lemma getPrevLayer_succ (x : List (DPState × ℕ)) (prev : List (List (DPState × ℕ)))
    {m : ℕ} (hm : m ≤ prev.length) :
    getPrevLayer (x :: prev) m = if m = prev.length then x else getPrevLayer prev m := by
  simp only [getPrevLayer, List.length_cons, Nat.add_sub_cancel]
  split_ifs with heq
  · subst heq; simp
  · have hpos : 0 < prev.length - m := by omega
    rw [show prev.length - m = (prev.length - 1 - m) + 1 by omega]
    simp

private lemma sum_range_eq_list_sum : ∀ (m : ℕ) (f : ℕ → ℕ),
    ∑ i ∈ Finset.range m, f i = ((List.range m).map f).sum
  | 0, _ => by simp
  | m + 1, f => by
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
      sum_range_eq_list_sum m f]
    simp

private lemma firstReturn_bij_partition (fam : PathFamily) (π : List SkewMotzkinStep) {n : ℕ}
    (hn : 1 ≤ n) (st : DPState) (hπ : 1 ≤ π.length) :
    let k := π.length - 1
    let S := fun m ↦ (pathFamily_finite fam π m).toFinset
    let sh := if fam = .dyck ∨ fam = .skewDyck then 1 else 2
    ((S n).filter fun P ↦ stateOfPath k π P = st).card =
      (if fam = .motzkin ∨ fam = .skewMotzkin then
        ((S (n - 1)).filter fun γ ↦ γ.patternHeight π = 0 ∧
          dpConcat k π (flatZeroState π) (stateOfPath k π γ) = st).card else 0) +
      (if sh ≤ n then
        ((List.range (n - sh + 1)).map fun i ↦
          (((S i) ×ˢ (S (n - sh - i))).filter fun ab ↦
            ab.2.patternHeight π ≤ (SkewMotzkinPath.archUD ab.1 0).patternHeight π ∧
            dpConcat k π (dpLiftArch k π .down (stateOfPath k π ab.1))
              (stateOfPath k π ab.2) = st).card).sum else 0) +
      (if (fam = .skewDyck ∨ fam = .skewMotzkin) ∧ sh + 1 ≤ n then
        ((S (n - sh)).filter fun α ↦ dpLiftArch k π .left (stateOfPath k π α) = st).card
      else 0) +
      (if fam = .skewMotzkin ∧ 3 ≤ n then
        ((List.range (n - 3)).map fun i1 ↦
          let i := i1 + 1
          (((S i) ×ˢ (S (n - 3 - i))).filter fun ab ↦
            ab.2.patternHeight π = 0 ∧
            dpConcat k π (dpLiftArch k π .left (stateOfPath k π ab.1))
              (dpConcat k π (flatZeroState π) (stateOfPath k π ab.2)) = st).card).sum
      else 0) := by
  intro k S sh
  let T := (S n).filter fun P ↦ stateOfPath k π P = st
  let P_fc := fun P : SkewMotzkinPath ↦ ∃ γ, P = SkewMotzkinPath.flatCons γ
  let P_ud := fun P : SkewMotzkinPath ↦ ∃ α β, P = SkewMotzkinPath.archUD α β
  let P_ul := fun P : SkewMotzkinPath ↦ ∃ (α : SkewMotzkinPath) (hα : α ≠ 0),
    P = SkewMotzkinPath.archUL α hα
  let P_ulf := fun P : SkewMotzkinPath ↦ ∃ (α : SkewMotzkinPath) (hα : α ≠ 0) (γ : SkewMotzkinPath),
    P = SkewMotzkinPath.archULF α hα γ
  classical
  have hcov : ∀ P ∈ T, P_fc P ∨ P_ud P ∨ P_ul P ∨ P_ulf P := fun P hP ↦ by
    rcases Finset.mem_filter.mp hP with ⟨hPS, _⟩
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hPS
    rcases hfr : SkewMotzkinPath.firstReturnEquiv P with
      _ | γ | ⟨α, β⟩ | ⟨α, hα⟩ | ⟨⟨α, hα⟩, γ⟩
    · have hP0 : P = 0 := SkewMotzkinPath.firstReturnEquiv.eq_symm_apply.mpr hfr
      have hz := hP0 ▸ pathFamily_size_zero fam
      omega
    · exact Or.inl ⟨γ, by simpa using SkewMotzkinPath.firstReturnEquiv.eq_symm_apply.mpr hfr⟩
    · exact Or.inr (Or.inl ⟨α, β, by
        simpa using SkewMotzkinPath.firstReturnEquiv.eq_symm_apply.mpr hfr⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨α, hα, by
        simpa using SkewMotzkinPath.firstReturnEquiv.eq_symm_apply.mpr hfr⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨α, hα, γ, by
        simpa using SkewMotzkinPath.firstReturnEquiv.eq_symm_apply.mpr hfr⟩))
  have hdisj : T.card = (T.filter P_fc).card + (T.filter P_ud).card +
      (T.filter P_ul).card + (T.filter P_ulf).card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := T) P_fc
    have h2 := Finset.card_filter_add_card_filter_not (s := T.filter fun P ↦ ¬ P_fc P) P_ud
    have h3 := Finset.card_filter_add_card_filter_not
      (s := (T.filter fun P ↦ ¬ P_fc P).filter fun P ↦ ¬ P_ud P) P_ul
    have e2 : (T.filter fun P ↦ ¬ P_fc P).filter P_ud = T.filter P_ud := by
      ext P; simp only [Finset.mem_filter]; refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨hT, α, β, h⟩ ↦
        ⟨⟨hT, fun ⟨γ, h'⟩ ↦ by
          have e := congrArg SkewMotzkinPath.firstReturnEquiv (h.symm.trans h')
          simp at e⟩, α, β, h⟩⟩
    have e3 : ((T.filter fun P ↦ ¬ P_fc P).filter fun P ↦ ¬ P_ud P).filter P_ul =
        T.filter P_ul := by
      ext P; simp only [Finset.mem_filter]; refine ⟨fun h ↦ ⟨h.1.1.1, h.2⟩,
        fun ⟨hT, α, hα, h⟩ ↦ ⟨⟨⟨hT, fun ⟨γ, h'⟩ ↦ by
          have e := congrArg SkewMotzkinPath.firstReturnEquiv (h.symm.trans h'); simp at e⟩,
          fun ⟨α', β, h'⟩ ↦ by
            have e := congrArg SkewMotzkinPath.firstReturnEquiv (h.symm.trans h'); simp at e⟩,
          α, hα, h⟩⟩
    have e4 : ((T.filter fun P ↦ ¬ P_fc P).filter fun P ↦ ¬ P_ud P).filter (fun P ↦ ¬ P_ul P) =
        T.filter P_ulf := by
      ext P; simp only [Finset.mem_filter]; refine ⟨fun ⟨⟨⟨hT, hn1⟩, hn2⟩, hn3⟩ ↦ ⟨hT, ?_⟩,
        fun ⟨hT, α, hα, γ, h⟩ ↦ ⟨⟨⟨hT, fun ⟨γ', h'⟩ ↦ by
          have e := congrArg SkewMotzkinPath.firstReturnEquiv (h.symm.trans h'); simp at e⟩,
          fun ⟨α', β, h'⟩ ↦ by
            have e := congrArg SkewMotzkinPath.firstReturnEquiv (h.symm.trans h'); simp at e⟩,
          fun ⟨α', hα', h'⟩ ↦ by
            have e := congrArg SkewMotzkinPath.firstReturnEquiv (h.symm.trans h'); simp at e⟩⟩
      rcases hcov P hT with h1 | h2 | h3 | h4
      exacts [absurd h1 hn1, absurd h2 hn2, absurd h3 hn3, h4]
    rw [e2] at h2; rw [e3, e4] at h3; omega
  have hfc : (T.filter P_fc).card = if fam = .motzkin ∨ fam = .skewMotzkin then
      ((S (n - 1)).filter fun γ ↦ γ.patternHeight π = 0 ∧
        dpConcat k π (flatZeroState π) (stateOfPath k π γ) = st).card else 0 := by
    split_ifs with hfam
    · refine Finset.card_bij
        (fun P hP ↦ ((Finset.mem_filter.mp hP).2).choose)
        (fun P hP ↦ by
          rcases Finset.mem_filter.mp hP with ⟨hPT, hPfc⟩
          set γ := hPfc.choose
          have hPeq : P = SkewMotzkinPath.flatCons γ := hPfc.choose_spec
          rcases Finset.mem_filter.mp hPT with ⟨hPS, hPst⟩
          simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hPS
          have hpred : fam.pred γ := by
            rcases hfam with rfl | rfl
            · exact (SkewMotzkinPath.isMotzkin_flatCons γ).mp (hPeq ▸ hPS.1)
            · trivial
          have hcon := (isPatternHeightConstrained_flatCons π γ).mp (hPeq ▸ hPS.2.1)
          have hsize : fam.size γ = n - 1 := by
            have hs := hPS.2.2
            rcases hfam with rfl | rfl <;>
              · simp only [pathFamily_size_motzkin, pathFamily_size_skewMotzkin, hPeq,
                  SkewMotzkinPath.length_flatCons] at hs ⊢; omega
          have hst' : dpConcat k π (flatZeroState π) (stateOfPath k π γ) = st := by
            rw [← stateOfPath_flatCons_zero hπ, ← stateOfPath_concat hπ
              (by rw [hPeq]; simp [SkewMotzkinPath.toList_flatCons] :
                P.toList = (SkewMotzkinPath.flatCons 0).toList ++ γ.toList)]
            exact hPst
          simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          exact ⟨⟨hpred, hcon.2, hsize⟩, hcon.1, hst'⟩)
        (fun P₁ hP₁ P₂ hP₂ heq ↦ by
          rw [(Finset.mem_filter.mp hP₁).2.choose_spec, (Finset.mem_filter.mp hP₂).2.choose_spec,
            heq])
        (fun γ hγ ↦ by
          simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hγ
          rcases hγ with ⟨⟨hpred, hcon, hsize⟩, hγ0, hst'⟩
          have hpred' : fam.pred (SkewMotzkinPath.flatCons γ) := by
            rcases hfam with rfl | rfl
            · exact (SkewMotzkinPath.isMotzkin_flatCons γ).mpr hpred
            · trivial
          have hsize' : fam.size (SkewMotzkinPath.flatCons γ) = n := by
            rcases hfam with rfl | rfl <;>
              · simp only [pathFamily_size_motzkin, pathFamily_size_skewMotzkin,
                  SkewMotzkinPath.length_flatCons] at hsize ⊢; omega
          have hst'' : stateOfPath k π (SkewMotzkinPath.flatCons γ) = st := by
            rw [stateOfPath_concat hπ (by simp [SkewMotzkinPath.toList_flatCons] :
                (SkewMotzkinPath.flatCons γ).toList =
                  (SkewMotzkinPath.flatCons 0).toList ++ γ.toList),
              stateOfPath_flatCons_zero hπ]
            exact hst'
          have hmem : SkewMotzkinPath.flatCons γ ∈ S n := by
            simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
            exact ⟨hpred', (isPatternHeightConstrained_flatCons π γ).mpr ⟨hγ0, hcon⟩, hsize'⟩
          refine ⟨SkewMotzkinPath.flatCons γ, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hmem, hst''⟩, ⟨γ, rfl⟩⟩, ?_⟩
          have heq : (⟨γ, rfl⟩ : P_fc (SkewMotzkinPath.flatCons γ)).choose = γ := by
            have := congrArg SkewMotzkinPath.firstReturnEquiv
              (⟨γ, rfl⟩ : P_fc (SkewMotzkinPath.flatCons γ)).choose_spec
            simpa using this.symm
          exact heq)
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro P hPT ⟨γ, rfl⟩
      have hpred := ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hPT).1).1
      rcases fam with _ | _ | _ | _
      · exact absurd ((SkewMotzkinPath.isDyck_flatCons_iff γ).mp
          (pathFamily_pred_dyck _ |>.mp hpred)) id
      · exact hfam (Or.inl rfl)
      · exact absurd ((SkewMotzkinPath.isSkewDyck_flatCons_iff γ).mp
          (pathFamily_pred_skewDyck _ |>.mp hpred)) id
      · exact hfam (Or.inr rfl)
  have hud : (T.filter P_ud).card = if sh ≤ n then
      ((List.range (n - sh + 1)).map fun i ↦
        (((S i) ×ˢ (S (n - sh - i))).filter fun ab ↦
          ab.2.patternHeight π ≤ (SkewMotzkinPath.archUD ab.1 0).patternHeight π ∧
          dpConcat k π (dpLiftArch k π .down (stateOfPath k π ab.1))
            (stateOfPath k π ab.2) = st).card).sum else 0 := by
    have hsize_ud : ∀ α β, fam.size (SkewMotzkinPath.archUD α β) =
        fam.size α + fam.size β + sh := fun α β ↦ by
      rcases fam with _ | _ | _ | _ <;> simp [sh]
    have hpred_ud : ∀ α β, fam.pred (SkewMotzkinPath.archUD α β) ↔ fam.pred α ∧ fam.pred β := by
      intro α β; rcases fam with _ | _ | _ | _ <;>
        simp [SkewMotzkinPath.isDyck_archUD, SkewMotzkinPath.isMotzkin_archUD,
          SkewMotzkinPath.isSkewDyck_archUD]
    by_cases hsh : sh ≤ n
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsh h)]
      let G : ℕ → Finset (SkewMotzkinPath × SkewMotzkinPath) := fun i ↦
        ((S i) ×ˢ (S (n - sh - i))).filter fun ab ↦
          ab.2.patternHeight π ≤ (SkewMotzkinPath.archUD ab.1 0).patternHeight π ∧
          dpConcat k π (dpLiftArch k π .down (stateOfPath k π ab.1))
            (stateOfPath k π ab.2) = st
      rw [← sum_range_eq_list_sum, ← Finset.card_sigma]
      refine Finset.card_bij
        (fun P hP ↦ let h := (Finset.mem_filter.mp hP).2
          ⟨fam.size h.choose, (h.choose, h.choose_spec.choose)⟩)
        (fun P hP ↦ by
          rcases Finset.mem_filter.mp hP with ⟨hPT, hPud⟩
          set α := hPud.choose; set β := hPud.choose_spec.choose
          have hPeq : P = SkewMotzkinPath.archUD α β := hPud.choose_spec.choose_spec
          rcases Finset.mem_filter.mp hPT with ⟨hPS, hPst⟩
          simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hPS
          obtain ⟨hpredα, hpredβ⟩ := (hpred_ud α β).mp (hPeq ▸ hPS.1)
          obtain ⟨hht, hconα, hconβ⟩ :=
            (isPatternHeightConstrained_archUD π α β).mp (hPeq ▸ hPS.2.1)
          have hsz : fam.size α + fam.size β + sh = n := by rw [← hsize_ud, ← hPeq]; exact hPS.2.2
          have hst' : dpConcat k π (dpLiftArch k π .down (stateOfPath k π α))
              (stateOfPath k π β) = st := by
            rw [← stateOfPath_arch hπ .down (by simp :
                (SkewMotzkinPath.archUD α 0).toList = .up :: α.toList ++ [.down]),
              ← stateOfPath_concat hπ (by rw [hPeq]; simp :
                P.toList = (SkewMotzkinPath.archUD α 0).toList ++ β.toList)]
            exact hPst
          have hszα : fam.size hPud.choose < n - sh + 1 := by
            change fam.size α < n - sh + 1; omega
          have hszβ : fam.size β = n - sh - fam.size hPud.choose := by
            change fam.size β = n - sh - fam.size α; omega
          simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
            Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          exact ⟨hszα, ⟨⟨hpredα, hconα, trivial⟩, ⟨hpredβ, hconβ, hszβ⟩⟩, hht, hst'⟩)
        (fun P₁ hP₁ P₂ hP₂ heq ↦ SkewMotzkinPath.ext <| by
          have h1 := (Finset.mem_filter.mp hP₁).2
          have h2 := (Finset.mem_filter.mp hP₂).2
          have hs := congrArg Sigma.snd heq
          have ha : h1.choose = h2.choose := (Prod.mk.inj hs).1
          have hb : h1.choose_spec.choose = h2.choose_spec.choose := (Prod.mk.inj hs).2
          rw [h1.choose_spec.choose_spec, h2.choose_spec.choose_spec,
            SkewMotzkinPath.toList_archUD, SkewMotzkinPath.toList_archUD, hb, ha])
        (fun ⟨i, ab⟩ hab ↦ by
          rcases ab with ⟨α, β⟩
          simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
            Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hab
          rcases hab with ⟨hi, ⟨⟨hpredα, hconα, hsizeα⟩, ⟨hpredβ, hconβ, hsizeβ⟩⟩, hht, hst'⟩
          have hmem : SkewMotzkinPath.archUD α β ∈ S n := by
            simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
            exact ⟨(hpred_ud α β).mpr ⟨hpredα, hpredβ⟩,
              (isPatternHeightConstrained_archUD π α β).mpr ⟨hht, hconα, hconβ⟩,
              by rw [hsize_ud, hsizeα, hsizeβ]; omega⟩
          have hst'' : stateOfPath k π (SkewMotzkinPath.archUD α β) = st := by
            rw [stateOfPath_concat hπ (by simp :
                (SkewMotzkinPath.archUD α β).toList =
                  (SkewMotzkinPath.archUD α 0).toList ++ β.toList),
              stateOfPath_arch hπ .down (by simp :
                (SkewMotzkinPath.archUD α 0).toList = .up :: α.toList ++ [.down])]
            exact hst'
          have hex : P_ud (SkewMotzkinPath.archUD α β) := ⟨α, β, rfl⟩
          refine ⟨SkewMotzkinPath.archUD α β, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hmem, hst''⟩, hex⟩, ?_⟩
          have he := congrArg SkewMotzkinPath.firstReturnEquiv hex.choose_spec.choose_spec
          simp only [SkewMotzkinPath.firstReturnEquiv_archUD, Sum.inr.injEq, Sum.inl.injEq,
            Prod.mk.injEq] at he
          rcases he with ⟨ha, hb⟩
          have hsz : fam.size hex.choose = i := ha ▸ hsizeα
          exact Sigma.ext hsz (heq_of_eq (Prod.ext ha.symm hb.symm)))
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsh), Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      rintro P hPT ⟨α, β, rfl⟩
      have hsz := ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hPT).1).2.2
      rw [hsize_ud] at hsz; omega
  have hul : (T.filter P_ul).card = if (fam = .skewDyck ∨ fam = .skewMotzkin) ∧ sh + 1 ≤ n then
      ((S (n - sh)).filter fun α ↦ dpLiftArch k π .left (stateOfPath k π α) = st).card
      else 0 := by
    have hpred_ul : ∀ (α : SkewMotzkinPath) (hα : α ≠ 0),
        fam.pred (SkewMotzkinPath.archUL α hα) ↔
          (fam = .skewDyck ∨ fam = .skewMotzkin) ∧ fam.pred α := by
      intro α hα; rcases fam with _ | _ | _ | _ <;>
        simp [SkewMotzkinPath.isDyck_archUL_iff,
          SkewMotzkinPath.isMotzkin_archUL_iff, SkewMotzkinPath.isSkewDyck_archUL]
    by_cases hcond : (fam = .skewDyck ∨ fam = .skewMotzkin) ∧ sh + 1 ≤ n
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
      have hsize_ul : ∀ (α : SkewMotzkinPath) (hα : α ≠ 0),
          fam.size (SkewMotzkinPath.archUL α hα) = fam.size α + sh := fun α hα ↦ by
        rcases hcond.1 with rfl | rfl <;> simp [sh]
      refine Finset.card_bij
        (fun P hP ↦ ((Finset.mem_filter.mp hP).2).choose)
        (fun P hP ↦ by
          rcases Finset.mem_filter.mp hP with ⟨hPT, hPul⟩
          set α := hPul.choose; set hα := hPul.choose_spec.choose
          have hPeq : P = SkewMotzkinPath.archUL α hα := hPul.choose_spec.choose_spec
          rcases Finset.mem_filter.mp hPT with ⟨hPS, hPst⟩
          simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hPS
          have hpredα := ((hpred_ul α hα).mp (hPeq ▸ hPS.1)).2
          have hconα := (isPatternHeightConstrained_archUL π α hα).mp (hPeq ▸ hPS.2.1)
          have hsizeα : fam.size α = n - sh := by
            have := hPS.2.2; rw [hPeq, hsize_ul] at this; omega
          have hst' : dpLiftArch k π .left (stateOfPath k π α) = st := by
            rw [← stateOfPath_arch hπ .left (by rw [hPeq]; simp :
              P.toList = .up :: α.toList ++ [.left])]
            exact hPst
          simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          exact ⟨⟨hpredα, hconα, hsizeα⟩, hst'⟩)
        (fun P₁ hP₁ P₂ hP₂ heq ↦ SkewMotzkinPath.ext <| by
          have h1 := (Finset.mem_filter.mp hP₁).2
          have h2 := (Finset.mem_filter.mp hP₂).2
          rw [h1.choose_spec.choose_spec, h2.choose_spec.choose_spec,
            SkewMotzkinPath.toList_archUL, SkewMotzkinPath.toList_archUL, heq])
        (fun α hαmem ↦ by
          simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hαmem
          rcases hαmem with ⟨⟨hpredα, hconα, hsizeα⟩, hst'⟩
          have hαne : α ≠ 0 := fun h0 ↦ by
            have := (pathFamily_size_eq_zero_iff fam hpredα).mpr h0; omega
          have hmem : SkewMotzkinPath.archUL α hαne ∈ S n := by
            simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
            exact ⟨(hpred_ul α hαne).mpr ⟨hcond.1, hpredα⟩,
              (isPatternHeightConstrained_archUL π α hαne).mpr hconα,
              by rw [hsize_ul, hsizeα]; omega⟩
          have hst'' : stateOfPath k π (SkewMotzkinPath.archUL α hαne) = st := by
            rw [stateOfPath_arch hπ .left (by simp :
              (SkewMotzkinPath.archUL α hαne).toList = .up :: α.toList ++ [.left])]
            exact hst'
          have hex : P_ul (SkewMotzkinPath.archUL α hαne) := ⟨α, hαne, rfl⟩
          refine ⟨SkewMotzkinPath.archUL α hαne, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hmem, hst''⟩, hex⟩, ?_⟩
          have he := congrArg SkewMotzkinPath.firstReturnEquiv hex.choose_spec.choose_spec
          simpa using he.symm)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond), Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      rintro P hPT ⟨α, hα, rfl⟩
      have hPS := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hPT).1
      obtain ⟨hfam, hpredα⟩ := (hpred_ul α hα).mp hPS.1
      have hshn : ¬ sh + 1 ≤ n := fun h ↦ hcond ⟨hfam, h⟩
      have hpos : 0 < fam.size α := Nat.pos_of_ne_zero fun hz ↦
        hα ((pathFamily_size_eq_zero_iff fam hpredα).mp hz)
      have hsz := hPS.2.2
      rcases hfam with rfl | rfl <;> · simp [sh] at hpos hsz hshn; omega
  have hulf : (T.filter P_ulf).card = if fam = .skewMotzkin ∧ 3 ≤ n then
      ((List.range (n - 3)).map fun i1 ↦
        let i := i1 + 1
        (((S i) ×ˢ (S (n - 3 - i))).filter fun ab ↦
          ab.2.patternHeight π = 0 ∧
          dpConcat k π (dpLiftArch k π .left (stateOfPath k π ab.1))
            (dpConcat k π (flatZeroState π) (stateOfPath k π ab.2)) = st).card).sum
      else 0 := by
    have hpred_ulf : ∀ (α : SkewMotzkinPath) (hα : α ≠ 0) (γ : SkewMotzkinPath),
        fam.pred (SkewMotzkinPath.archULF α hα γ) ↔ fam = .skewMotzkin := by
      intro α hα γ; rcases fam with _ | _ | _ | _ <;>
        simp [SkewMotzkinPath.isDyck_archULF_iff,
          SkewMotzkinPath.isMotzkin_archULF_iff, SkewMotzkinPath.isSkewDyck_archULF_iff]
    by_cases hcond : fam = .skewMotzkin ∧ 3 ≤ n
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
      rcases hcond with ⟨rfl, hn3⟩
      let G : ℕ → Finset (SkewMotzkinPath × SkewMotzkinPath) := fun i1 ↦
        let i := i1 + 1
        ((S i) ×ˢ (S (n - 3 - i))).filter fun ab ↦
          ab.2.patternHeight π = 0 ∧
          dpConcat k π (dpLiftArch k π .left (stateOfPath k π ab.1))
            (dpConcat k π (flatZeroState π) (stateOfPath k π ab.2)) = st
      rw [← sum_range_eq_list_sum, ← Finset.card_sigma]
      refine Finset.card_bij
        (fun P hP ↦ let h := (Finset.mem_filter.mp hP).2
          ⟨h.choose.length - 1, (h.choose, h.choose_spec.choose_spec.choose)⟩)
        (fun P hP ↦ by
          rcases Finset.mem_filter.mp hP with ⟨hPT, hPulf⟩
          set α := hPulf.choose
          set hα := hPulf.choose_spec.choose
          set γ := hPulf.choose_spec.choose_spec.choose
          have hPeq : P = SkewMotzkinPath.archULF α hα γ :=
            hPulf.choose_spec.choose_spec.choose_spec
          rcases Finset.mem_filter.mp hPT with ⟨hPS, hPst⟩
          simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hPS
          obtain ⟨hγ0, hconα, hconγ⟩ :=
            (isPatternHeightConstrained_archULF π α hα γ).mp (hPeq ▸ hPS.2.1)
          have hαpos : 1 ≤ α.length := Nat.pos_of_ne_zero fun hz ↦
            hα ((SkewMotzkinPath.length_eq_zero_iff α).mp hz)
          have hsz := hPS.2.2
          simp only [pathFamily_size_skewMotzkin, hPeq, SkewMotzkinPath.length_archULF] at hsz
          have hst' : dpConcat k π (dpLiftArch k π .left (stateOfPath k π α))
              (dpConcat k π (flatZeroState π) (stateOfPath k π γ)) = st := by
            rw [← stateOfPath_arch hπ .left (by simp :
                (SkewMotzkinPath.archUL α hα).toList = .up :: α.toList ++ [.left]),
              ← stateOfPath_flatCons_zero hπ, ← stateOfPath_concat hπ (by
                simp [SkewMotzkinPath.toList_flatCons] :
                (SkewMotzkinPath.flatCons γ).toList =
                  (SkewMotzkinPath.flatCons 0).toList ++ γ.toList),
              ← stateOfPath_concat hπ (by rw [hPeq]; simp :
                P.toList =
                  (SkewMotzkinPath.archUL α hα).toList ++ (SkewMotzkinPath.flatCons γ).toList)]
            exact hPst
          have hi1 : hPulf.choose.length - 1 < n - 3 := by change α.length - 1 < n - 3; omega
          have hαl : α.length = hPulf.choose.length - 1 + 1 := by
            change α.length = α.length - 1 + 1; omega
          have hγl : γ.length = n - 3 - (hPulf.choose.length - 1 + 1) := by
            change γ.length = n - 3 - (α.length - 1 + 1); omega
          simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
            Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
            pathFamily_pred_skewMotzkin, pathFamily_size_skewMotzkin]
          exact ⟨hi1, ⟨⟨trivial, hconα, hαl⟩, ⟨trivial, hconγ, hγl⟩⟩, hγ0, hst'⟩)
        (fun P₁ hP₁ P₂ hP₂ heq ↦ SkewMotzkinPath.ext <| by
          have h1 := (Finset.mem_filter.mp hP₁).2
          have h2 := (Finset.mem_filter.mp hP₂).2
          have hs := congrArg Sigma.snd heq
          have ha : h1.choose = h2.choose := (Prod.mk.inj hs).1
          have hg : h1.choose_spec.choose_spec.choose = h2.choose_spec.choose_spec.choose :=
            (Prod.mk.inj hs).2
          rw [h1.choose_spec.choose_spec.choose_spec, h2.choose_spec.choose_spec.choose_spec,
            SkewMotzkinPath.toList_archULF, SkewMotzkinPath.toList_archULF, hg, ha])
        (fun ⟨i1, ab⟩ hab ↦ by
          rcases ab with ⟨α, γ⟩
          simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
            Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
            pathFamily_pred_skewMotzkin, pathFamily_size_skewMotzkin] at hab
          rcases hab with ⟨hi1, ⟨⟨_, hconα, hlenα⟩, ⟨_, hconγ, hlenγ⟩⟩, hγ0, hst'⟩
          have hαne : α ≠ 0 := fun h0 ↦ by simp [h0] at hlenα
          have hmem : SkewMotzkinPath.archULF α hαne γ ∈ S n := by
            simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
              pathFamily_pred_skewMotzkin, pathFamily_size_skewMotzkin,
              SkewMotzkinPath.length_archULF]
            exact ⟨trivial, (isPatternHeightConstrained_archULF π α hαne γ).mpr
              ⟨hγ0, hconα, hconγ⟩, by omega⟩
          have hst'' : stateOfPath k π (SkewMotzkinPath.archULF α hαne γ) = st := by
            rw [stateOfPath_concat hπ (by simp :
                (SkewMotzkinPath.archULF α hαne γ).toList =
                  (SkewMotzkinPath.archUL α hαne).toList ++
                    (SkewMotzkinPath.flatCons γ).toList),
              stateOfPath_arch hπ .left (by simp :
                (SkewMotzkinPath.archUL α hαne).toList = .up :: α.toList ++ [.left]),
              stateOfPath_concat hπ (by simp [SkewMotzkinPath.toList_flatCons] :
                (SkewMotzkinPath.flatCons γ).toList =
                  (SkewMotzkinPath.flatCons 0).toList ++ γ.toList),
              stateOfPath_flatCons_zero hπ]
            exact hst'
          have hex : P_ulf (SkewMotzkinPath.archULF α hαne γ) := ⟨α, hαne, γ, rfl⟩
          refine ⟨SkewMotzkinPath.archULF α hαne γ, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hmem, hst''⟩, hex⟩, ?_⟩
          have he := congrArg SkewMotzkinPath.firstReturnEquiv
            hex.choose_spec.choose_spec.choose_spec
          simp only [SkewMotzkinPath.firstReturnEquiv_archULF, Sum.inr.injEq, Prod.mk.injEq,
            Subtype.mk.injEq] at he
          rcases he with ⟨ha, hg⟩
          have hi_eq : hex.choose.length - 1 = i1 := by rw [← ha, hlenα]; omega
          exact Sigma.ext hi_eq (heq_of_eq (Prod.ext ha.symm hg.symm)))
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond), Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      rintro P hPT ⟨α, hα, γ, rfl⟩
      have hPS := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hPT).1
      obtain rfl : fam = .skewMotzkin := (hpred_ulf α hα γ).mp hPS.1
      have hn3 : ¬ 3 ≤ n := fun h ↦ hcond ⟨rfl, h⟩
      have hsz := hPS.2.2
      simp only [pathFamily_size_skewMotzkin, SkewMotzkinPath.length_archULF] at hsz; omega
  rw [hdisj, hfc, hud, hul, hulf]

private lemma dpNextLayer_spec (fam : PathFamily) (π : List SkewMotzkinStep) {n : ℕ}
    (hn : 1 ≤ n) (hπ : 1 ≤ π.length) {prev : List (List (DPState × ℕ))} (hlen : prev.length = n)
    (hnd : ∀ m < n, ((getPrevLayer prev m).map Prod.fst).Nodup)
    (hcnt : ∀ m < n, ∀ st, bagCount (getPrevLayer prev m) st =
      (((pathFamily_finite fam π m).toFinset).filter fun P ↦
        stateOfPath (π.length - 1) π P = st).card) :
    ((dpNextLayer fam π n prev).map Prod.fst).Nodup ∧
      ∀ st, bagCount (dpNextLayer fam π n prev) st =
        (((pathFamily_finite fam π n).toFinset).filter fun P ↦
          stateOfPath (π.length - 1) π P = st).card := by
  set k := π.length - 1
  set S := fun m ↦ (pathFamily_finite fam π m).toFinset
  set sh := if fam = .dyck ∨ fam = .skewDyck then 1 else 2
  have hm0 : n - 1 < n := by omega
  have hacc0_nd : ((if fam = .motzkin ∨ fam = .skewMotzkin then
      foldLayer1 (fun st ↦ if st.h == 0 then some (dpConcat k π (flatZeroState π) st) else none)
        (getPrevLayer prev (n - 1)) []
      else []).map Prod.fst).Nodup := by
    split_ifs with hfam
    · exact foldl1_nodup _ _ [] List.nodup_nil
    · exact List.nodup_nil
  have hacc0_bc : ∀ st, bagCount (if fam = .motzkin ∨ fam = .skewMotzkin then
      foldLayer1 (fun st ↦ if st.h == 0 then some (dpConcat k π (flatZeroState π) st) else none)
        (getPrevLayer prev (n - 1)) []
      else []) st = if fam = .motzkin ∨ fam = .skewMotzkin then
        ((S (n - 1)).filter fun γ ↦ γ.patternHeight π = 0 ∧
          dpConcat k π (flatZeroState π) (stateOfPath k π γ) = st).card else 0 := fun st ↦ by
    split_ifs with hfam
    · rw [bagCount_foldl1, show bagCount [] st = 0 from rfl, zero_add,
        sum_map_eq_card_filter1 (S := S (n - 1)) (stateOfPath k π) (hnd (n - 1) hm0)
          (hcnt (n - 1) hm0)
          (fun st ↦ if st.h == 0 then some (dpConcat k π (flatZeroState π) st) else none) st]
      congr 1; ext γ; simp only [Finset.mem_filter, stateOfPath_h, beq_iff_eq]
      constructor
      · rintro ⟨hmem, hif⟩
        split_ifs at hif with hh0
        exact ⟨hmem, hh0, Option.some.inj hif⟩
      · rintro ⟨hmem, hh0, hst⟩
        exact ⟨hmem, by simp [hh0, hst]⟩
    · simp [bagCount]
  let acc0 := if fam = .motzkin ∨ fam = .skewMotzkin then
      foldLayer1 (fun st ↦ if st.h == 0 then some (dpConcat k π (flatZeroState π) st) else none)
        (getPrevLayer prev (n - 1)) []
      else []
  let bag1 : ℕ → List (DPState × ℕ) := fun i ↦
    let j := n - sh - i
    let leftL := foldLayer1 (fun st ↦ some (dpLiftArch k π .down st)) (getPrevLayer prev i) []
    foldLayer2 (fun st1' st2 ↦ if st2.h ≤ st1'.h then some (dpConcat k π st1' st2) else none)
      leftL (getPrevLayer prev j) []
  have hsh_pos : 1 ≤ sh := by simp only [sh]; split_ifs <;> omega
  let acc1 := if sh ≤ n then treeMerge (acc0 :: (List.range (n - sh + 1)).map bag1) else acc0
  have hacc1 : (acc1.map Prod.fst).Nodup ∧ ∀ st, bagCount acc1 st = bagCount acc0 st +
      if sh ≤ n then ((List.range (n - sh + 1)).map fun i ↦
        (((S i) ×ˢ (S (n - sh - i))).filter fun ab ↦
          ab.2.patternHeight π ≤ (SkewMotzkinPath.archUD ab.1 0).patternHeight π ∧
          dpConcat k π (dpLiftArch k π .down (stateOfPath k π ab.1))
            (stateOfPath k π ab.2) = st).card).sum else 0 := by
    by_cases hsh : sh ≤ n
    · have hbag1_nd : ∀ i ∈ List.range (n - sh + 1), ((bag1 i).map Prod.fst).Nodup := fun _ _ ↦
        foldl2_nodup _ _ _ _ List.nodup_nil
      have hbag1_bc : ∀ i ∈ List.range (n - sh + 1), ∀ st, bagCount (bag1 i) st =
          (((S i) ×ˢ (S (n - sh - i))).filter fun ab ↦
            ab.2.patternHeight π ≤ (SkewMotzkinPath.archUD ab.1 0).patternHeight π ∧
            dpConcat k π (dpLiftArch k π .down (stateOfPath k π ab.1))
              (stateOfPath k π ab.2) = st).card := fun i hi st ↦ by
        simp only [List.mem_range] at hi
        have hi_lt : i < n := by omega
        have hj_lt : n - sh - i < n := by omega
        set leftL := foldLayer1 (fun st ↦ some (dpLiftArch k π .down st))
          (getPrevLayer prev i) []
        have hL_nd : (leftL.map Prod.fst).Nodup := foldl1_nodup _ _ [] List.nodup_nil
        have hL_bc : ∀ st1', bagCount leftL st1' =
            ((S i).filter fun α ↦ dpLiftArch k π .down (stateOfPath k π α) = st1').card :=
          fun st1' ↦ by
            rw [bagCount_foldl1, show bagCount [] st1' = 0 from rfl, zero_add,
              sum_map_eq_card_filter1 (S := S i) (stateOfPath k π) (hnd i hi_lt)
                (hcnt i hi_lt) (fun st ↦ some (dpLiftArch k π .down st)) st1']
            simp
        simp only [bag1]; rw [bagCount_foldl2, show bagCount [] st = 0 from rfl, zero_add]
        rw [sum_map_eq_card_filter2 (fun α ↦ dpLiftArch k π .down (stateOfPath k π α))
          (stateOfPath k π) hL_nd (hnd (n - sh - i) hj_lt) hL_bc (hcnt (n - sh - i) hj_lt)
          (fun st1' st2 ↦ if st2.h ≤ st1'.h then some (dpConcat k π st1' st2) else none) st]
        congr 1; ext ⟨α, β⟩
        have har := stateOfPath_arch hπ .down (by simp :
          (SkewMotzkinPath.archUD α 0).toList = .up :: α.toList ++ [.down])
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hmem, hif⟩
          split_ifs at hif with hle
          refine ⟨hmem, ?_, Option.some.inj hif⟩
          rw [← har, stateOfPath_h, stateOfPath_h] at hle
          exact hle
        · rintro ⟨hmem, hht, hst⟩
          have hle : (stateOfPath k π β).h ≤ (dpLiftArch k π .down (stateOfPath k π α)).h := by
            rw [← har, stateOfPath_h, stateOfPath_h]; exact hht
          exact ⟨hmem, by rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, hst]⟩
      simp only [acc1, hsh, ↓reduceIte]
      refine ⟨treeMerge_nodup fun b hb ↦ ?_, fun st ↦ ?_⟩
      · simp only [List.mem_cons, List.mem_map] at hb
        rcases hb with rfl | ⟨i, hi, rfl⟩
        exacts [hacc0_nd, hbag1_nd i hi]
      · rw [bagCount_treeMerge, List.map_cons, List.sum_cons, List.map_map]
        congr 1
        exact congrArg List.sum (List.map_congr_left fun i hi ↦ hbag1_bc i hi st)
    · simp only [acc1, hsh, ↓reduceIte]; exact ⟨hacc0_nd, fun _ ↦ (add_zero _).symm⟩
  let acc2 := if (fam = .skewDyck ∨ fam = .skewMotzkin) ∧ sh + 1 ≤ n then
      foldLayer1 (fun st ↦ some (dpLiftArch k π .left st)) (getPrevLayer prev (n - sh)) acc1
    else acc1
  have hacc2 : (acc2.map Prod.fst).Nodup ∧ ∀ st, bagCount acc2 st = bagCount acc1 st +
      if (fam = .skewDyck ∨ fam = .skewMotzkin) ∧ sh + 1 ≤ n then
        ((S (n - sh)).filter fun α ↦ dpLiftArch k π .left (stateOfPath k π α) = st).card
      else 0 := by
    by_cases hcond : (fam = .skewDyck ∨ fam = .skewMotzkin) ∧ sh + 1 ≤ n
    · have hm_lt : n - sh < n := by omega
      simp only [acc2, hcond, ↓reduceIte, and_self]
      refine ⟨foldl1_nodup _ _ _ hacc1.1, fun st ↦ ?_⟩
      rw [bagCount_foldl1, sum_map_eq_card_filter1 (S := S (n - sh)) (stateOfPath k π)
        (hnd (n - sh) hm_lt) (hcnt (n - sh) hm_lt) (fun st ↦ some (dpLiftArch k π .left st)) st]
      simp
    · simp only [acc2, hcond, ↓reduceIte]; exact ⟨hacc1.1, fun _ ↦ (add_zero _).symm⟩
  let bag3 : ℕ → List (DPState × ℕ) := fun i1 ↦
    let i := i1 + 1
    let j := n - 3 - i
    let leftL := foldLayer1 (fun st ↦ some (dpLiftArch k π .left st)) (getPrevLayer prev i) []
    let flatR := foldLayer1
      (fun st ↦ if st.h == 0 then some (dpConcat k π (flatZeroState π) st) else none)
      (getPrevLayer prev j) []
    foldLayer2 (fun st1' st2' ↦ some (dpConcat k π st1' st2')) leftL flatR []
  have hacc3 : ((if fam = .skewMotzkin ∧ 3 ≤ n then
      treeMerge (acc2 :: (List.range (n - 3)).map bag3) else acc2).map Prod.fst).Nodup ∧
      ∀ st, bagCount (if fam = .skewMotzkin ∧ 3 ≤ n then
        treeMerge (acc2 :: (List.range (n - 3)).map bag3) else acc2) st =
      bagCount acc2 st + if fam = .skewMotzkin ∧ 3 ≤ n then
        ((List.range (n - 3)).map fun i1 ↦
          let i := i1 + 1
          (((S i) ×ˢ (S (n - 3 - i))).filter fun ab ↦
            ab.2.patternHeight π = 0 ∧
            dpConcat k π (dpLiftArch k π .left (stateOfPath k π ab.1))
              (dpConcat k π (flatZeroState π) (stateOfPath k π ab.2)) = st).card).sum else 0 := by
    by_cases hcond : fam = .skewMotzkin ∧ 3 ≤ n
    · have hbag3_nd : ∀ i1 ∈ List.range (n - 3), ((bag3 i1).map Prod.fst).Nodup := fun _ _ ↦
        foldl2_nodup _ _ _ _ List.nodup_nil
      have hbag3_bc : ∀ i1 ∈ List.range (n - 3), ∀ st, bagCount (bag3 i1) st =
          let i := i1 + 1
          (((S i) ×ˢ (S (n - 3 - i))).filter fun ab ↦
            ab.2.patternHeight π = 0 ∧
            dpConcat k π (dpLiftArch k π .left (stateOfPath k π ab.1))
              (dpConcat k π (flatZeroState π) (stateOfPath k π ab.2)) = st).card :=
          fun i1 hi1 st ↦ by
        simp only [List.mem_range] at hi1
        have hi_lt : i1 + 1 < n := by omega
        have hj_lt : n - 3 - (i1 + 1) < n := by omega
        set i := i1 + 1; set j := n - 3 - i
        set leftL := foldLayer1 (fun st ↦ some (dpLiftArch k π .left st))
          (getPrevLayer prev i) []
        set flatR := foldLayer1
          (fun st ↦ if st.h == 0 then some (dpConcat k π (flatZeroState π) st) else none)
          (getPrevLayer prev j) []
        have hL_nd : (leftL.map Prod.fst).Nodup := foldl1_nodup _ _ [] List.nodup_nil
        have hR_nd : (flatR.map Prod.fst).Nodup := foldl1_nodup _ _ [] List.nodup_nil
        have hL_bc : ∀ st1', bagCount leftL st1' =
            ((S i).filter fun α ↦ dpLiftArch k π .left (stateOfPath k π α) = st1').card :=
          fun st1' ↦ by
            rw [bagCount_foldl1, show bagCount [] st1' = 0 from rfl, zero_add,
              sum_map_eq_card_filter1 (S := S i) (stateOfPath k π) (hnd i hi_lt)
                (hcnt i hi_lt) (fun st ↦ some (dpLiftArch k π .left st)) st1']
            simp
        have hR_bc : ∀ st2', bagCount flatR st2' =
            (((S j).filter fun γ ↦ γ.patternHeight π = 0).filter fun γ ↦
              dpConcat k π (flatZeroState π) (stateOfPath k π γ) = st2').card := fun st2' ↦ by
          rw [bagCount_foldl1, show bagCount [] st2' = 0 from rfl, zero_add,
            sum_map_eq_card_filter1 (S := S j) (stateOfPath k π) (hnd j hj_lt)
              (hcnt j hj_lt)
              (fun st ↦ if st.h == 0 then some (dpConcat k π (flatZeroState π) st) else none)
              st2']
          congr 1; ext γ; simp only [Finset.mem_filter, stateOfPath_h, beq_iff_eq]
          constructor
          · rintro ⟨hmem, hif⟩
            split_ifs at hif with hh0
            exact ⟨⟨hmem, hh0⟩, Option.some.inj hif⟩
          · rintro ⟨⟨hmem, hh0⟩, hst⟩
            exact ⟨hmem, by simp [hh0, hst]⟩
        simp only [bag3]; rw [bagCount_foldl2, show bagCount [] st = 0 from rfl, zero_add]
        rw [sum_map_eq_card_filter2 (S₂ := (S j).filter fun γ ↦ γ.patternHeight π = 0)
          (fun α ↦ dpLiftArch k π .left (stateOfPath k π α))
          (fun γ ↦ dpConcat k π (flatZeroState π) (stateOfPath k π γ))
          hL_nd hR_nd hL_bc hR_bc (fun st1' st2' ↦ some (dpConcat k π st1' st2')) st]
        congr 1; ext ⟨α, γ⟩
        simp only [Finset.mem_filter, Finset.mem_product, Option.some.injEq]
        tauto
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      refine ⟨treeMerge_nodup fun b hb ↦ ?_, fun st ↦ ?_⟩
      · simp only [List.mem_cons, List.mem_map] at hb
        rcases hb with rfl | ⟨i1, hi1, rfl⟩
        exacts [hacc2.1, hbag3_nd i1 hi1]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, bagCount_treeMerge, List.map_cons,
          List.sum_cons, List.map_map]
        congr 1
        exact congrArg List.sum (List.map_congr_left fun i1 hi1 ↦ hbag3_bc i1 hi1 st)
    · simp only [hcond, ↓reduceIte]; exact ⟨hacc2.1, fun _ ↦ (add_zero _).symm⟩
  refine ⟨?_, fun st ↦ ?_⟩
  · change ((if fam = .skewMotzkin ∧ 3 ≤ n then
      treeMerge (acc2 :: (List.range (n - 3)).map bag3) else acc2).map Prod.fst).Nodup
    exact hacc3.1
  · change bagCount (if fam = .skewMotzkin ∧ 3 ≤ n then
      treeMerge (acc2 :: (List.range (n - 3)).map bag3) else acc2) st = _
    rw [hacc3.2 st, hacc2.2 st, hacc1.2 st, hacc0_bc st, firstReturn_bij_partition fam π hn st hπ]

private lemma dpLayers_spec (fam : PathFamily) (π : List SkewMotzkinStep) (hπ : 1 ≤ π.length) :
    ∀ N m, m ≤ N →
      ((getPrevLayer (dpLayers fam π N) m).map Prod.fst).Nodup ∧
      ∀ st, bagCount (getPrevLayer (dpLayers fam π N) m) st =
        (((pathFamily_finite fam π m).toFinset).filter fun P ↦
          stateOfPath (π.length - 1) π P = st).card
  | 0, m, hm => by
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    refine ⟨by simp [dpLayers, getPrevLayer], fun st ↦ ?_⟩
    simp only [dpLayers, getPrevLayer, List.length_singleton, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some, bagCount, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    have hs0 : (pathFamily_finite fam π 0).toFinset = {0} := by
      ext P; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
      exact ⟨fun h ↦ (pathFamily_size_eq_zero_iff fam h.1).mp h.2.2, by
        rintro rfl
        exact ⟨pathFamily_pred_zero fam, isPatternHeightConstrained_zero π,
          pathFamily_size_zero fam⟩⟩
    rw [hs0, Finset.filter_singleton]
    by_cases hst : emptyState = st
    · subst hst; simp [stateOfPath_zero hπ]
    · simp [stateOfPath_zero hπ, hst]
  | n + 1, m, hm => by
    have ih := dpLayers_spec fam π hπ n
    have hnext := dpNextLayer_spec fam π (Nat.succ_pos n) hπ (dpLayers_length fam π n)
      (fun m' hm' ↦ (ih m' (by omega)).1) (fun m' hm' ↦ (ih m' (by omega)).2)
    rw [dpLayers, getPrevLayer_succ _ _ (by rw [dpLayers_length]; exact hm), dpLayers_length]
    split_ifs with heq
    · subst heq; exact hnext
    · exact ih m (by omega)

private lemma bagTotal_dpLayers_eq_card (fam : PathFamily) (π : List SkewMotzkinStep)
    (hπ : 1 ≤ π.length) {N m : ℕ} (hm : m ≤ N) :
    bagTotal (getPrevLayer (dpLayers fam π N) m) = (pathFamily_finite fam π m).toFinset.card := by
  obtain ⟨hnd, hcnt⟩ := dpLayers_spec fam π hπ N m hm
  set xs := getPrevLayer (dpLayers fam π N) m
  set S := (pathFamily_finite fam π m).toFinset
  have hsub : ∀ P ∈ S, stateOfPath (π.length - 1) π P ∈ (xs.map Prod.fst).toFinset := fun P hP ↦
    List.mem_toFinset.mpr (mem_map_fst_of_bagCount_pos
      (by rw [hcnt]; exact Finset.card_pos.mpr ⟨P, Finset.mem_filter.mpr ⟨hP, rfl⟩⟩))
  rw [bagTotal_eq_sum_bagCount hnd,
    Finset.card_eq_sum_card_fiberwise (f := stateOfPath (π.length - 1) π) hsub]
  refine Finset.sum_congr rfl fun st _ ↦ hcnt st

private lemma table_eq_dpTableCounts_aux (fam : PathFamily) (π : List SkewMotzkinStep)
    (hπ : 1 ≤ π.length) (N : ℕ) (S : ℤ⟦X⟧)
    (hcoeff : ∀ m, coeff m S = ((pathFamily_finite fam π m).toFinset.card : ℤ)) :
    (List.range N).map (fun i ↦ coeff (i + 1) S) = dpTableCounts fam π N := by
  simp only [dpTableCounts, List.map_inj_left, List.mem_range]
  intro i hi
  rw [hcoeff (i + 1), bagTotal_dpLayers_eq_card fam π hπ (by omega)]

/-- Prefix enumeration of `dyckConstrainedSeries ℤ π` agrees with `dpTableCounts .dyck π N`
for every nonempty pattern `π`. -/
theorem table_dyck_eq_dpTableCounts {π : List SkewMotzkinStep} (hπ : 1 ≤ π.length) (N : ℕ) :
    (List.range N).map (fun i ↦ coeff (i + 1) (dyckConstrainedSeries ℤ π)) =
      dpTableCounts .dyck π N :=
  table_eq_dpTableCounts_aux .dyck π hπ N _ fun m ↦ by
    rw [coeff_dyckConstrainedSeries, ← card_pathFamily_eq_dyck]

/-- Prefix enumeration of `motzkinConstrainedSeries ℤ π` agrees with `dpTableCounts .motzkin π N`
for every nonempty pattern `π`. -/
theorem table_motzkin_eq_dpTableCounts {π : List SkewMotzkinStep} (hπ : 1 ≤ π.length) (N : ℕ) :
    (List.range N).map (fun i ↦ coeff (i + 1) (motzkinConstrainedSeries ℤ π)) =
      dpTableCounts .motzkin π N :=
  table_eq_dpTableCounts_aux .motzkin π hπ N _ fun m ↦ by
    rw [coeff_motzkinConstrainedSeries, ← card_pathFamily_eq_motzkin]

/-- Prefix enumeration of `skewDyckConstrainedSeries ℤ π` agrees with `dpTableCounts .skewDyck π N`
for every nonempty pattern `π`. -/
theorem table_skewDyck_eq_dpTableCounts {π : List SkewMotzkinStep} (hπ : 1 ≤ π.length) (N : ℕ) :
    (List.range N).map (fun i ↦ coeff (i + 1) (skewDyckConstrainedSeries ℤ π)) =
      dpTableCounts .skewDyck π N :=
  table_eq_dpTableCounts_aux .skewDyck π hπ N _ fun m ↦ by
    rw [coeff_skewDyckConstrainedSeries, ← card_pathFamily_eq_skewDyck]

/-- Prefix enumeration of `skewMotzkinConstrainedSeries ℤ π` agrees with
`dpTableCounts .skewMotzkin π N` for every nonempty pattern `π`. -/
theorem table_skewMotzkin_eq_dpTableCounts {π : List SkewMotzkinStep} (hπ : 1 ≤ π.length) (N : ℕ) :
    (List.range N).map (fun i ↦ coeff (i + 1) (skewMotzkinConstrainedSeries ℤ π)) =
      dpTableCounts .skewMotzkin π N :=
  table_eq_dpTableCounts_aux .skewMotzkin π hπ N _ fun m ↦ by
    rw [coeff_skewMotzkinConstrainedSeries, ← card_pathFamily_eq_skewMotzkin]

end Papers.arxiv_2110_02831
