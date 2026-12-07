module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasso A. Okoudjou, Vignon Oussa, "The HRT
   conjecture for two classes of special configurations", arXiv:2110.04053 (v4),
   https://arxiv.org/abs/2110.04053. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Torus.KroneckerApprox
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Two-Dimensional Torus Orbit Dynamics and Rational Span Classification

This module formalizes the two-dimensional modulo-$\mathbb{Z}^2$ translation dynamics on the
half-open unit square $[0, 1)^2 \subseteq \mathbb{R} \times \mathbb{R}$ and the classification of
forward-invariant subsets according to the $\mathbb{Q}$-dimension of
$\mathbb{Q} + \mathbb{Q}\alpha + \mathbb{Q}\beta$, proved under standard Lean axioms.

## Main declarations

- `unitSquare`, `unitCube`, `closure_unitSquare_eq_unitCube`
- `unitSquareShift`, `exists_int_add_eq_unitSquareShift`, `bijOn_unitSquareShift`,
  `unitSquareShiftEquiv`, `iterate_unitSquareShift_apply`, `mapsTo_iterate_of_mapsTo`,
  `iUnion_iterate_image_subset_of_mapsTo`
- `ratSpanOnePair`, `instModuleFiniteRatSpanOnePair`, `one_le_finrank_ratSpanOnePair`,
  `finrank_ratSpanOnePair_le_three`, `finrank_ratSpanOnePair_eq_one_iff`
- `irrational_or_irrational_of_finrank_ratSpanOnePair_eq_two`,
  `not_int_pair_of_finrank_ratSpanOnePair_ge_two`,
  `injective_iterate_unitSquareShift_of_irrational`,
  `infinite_of_mapsTo_unitSquareShift_of_finrank_eq_two`,
  `not_finite_of_mapsTo_unitSquareShift_of_finrank_eq_two`
- `finrank_ratSpanOnePair_eq_three_iff_linearIndependent`,
  `isNonResonantModZ_neg_snd_fst_of_finrank_eq_three`,
  `unitSquare_subset_closure_orbit_of_finrank_eq_three`,
  `unitSquare_subset_closure_of_mapsTo_unitSquareShift_of_finrank_eq_three`,
  `closure_eq_unitCube_of_mapsTo_unitSquareShift_of_finrank_eq_three`,
  `dense_subtype_of_mapsTo_unitSquareShift_of_finrank_eq_three`
- `finrank_ratSpanOnePair_sqrt_two_zero`, `finrank_ratSpanOnePair_sqrt_two_sqrt_three`

## Source correspondence

Corresponds to `arXiv:2110.04053v4` (`hrt.tex`):

- Theorem 2 (`hrt.tex:234-249`): definition and bijectivity of
  $\alpha_{(-\beta, \alpha)} : [0, 1)^2 \to [0, 1)^2$, rational span
  $\mathbb{Q} + \mathbb{Q}\alpha + \mathbb{Q}\beta$, and the $\dim_{\mathbb{Q}} = 2$ and
  $\dim_{\mathbb{Q}} = 3$ dynamical regimes.
- Section 2 (`hrt.tex:344-378`): forward-orbit invariance under $\alpha_\gamma$, infinitude of
  nonempty $\alpha_{(-\beta, \alpha)}$-invariant subsets when $\dim_{\mathbb{Q}} = 2$, and
  forward-orbit density in $[0, 1)^2$ and $[0, 1]^2$ when $\dim_{\mathbb{Q}} = 3$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_04053

section UnitSquareShift

/-- The half-open unit square `[0, 1)^2` in `ℝ × ℝ`. -/
def unitSquare : Set (ℝ × ℝ) := Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1
theorem unitSquare_def : unitSquare = Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by rfl

@[simp, grind =]
theorem mem_unitSquare_iff {z : ℝ × ℝ} :
    z ∈ unitSquare ↔ (0 ≤ z.1 ∧ z.1 < 1) ∧ (0 ≤ z.2 ∧ z.2 < 1) := by simp [unitSquare]

/-- The origin `(0, 0)` belongs to `[0, 1)^2`. -/
theorem zero_mem_unitSquare : (0 : ℝ × ℝ) ∈ unitSquare := by simp

/-- The half-open unit square `[0, 1)^2` is nonempty. -/
theorem unitSquare_nonempty : unitSquare.Nonempty := ⟨0, zero_mem_unitSquare⟩

/-- The closed unit square `[0, 1]^2` in `ℝ × ℝ`. -/
def unitCube : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
theorem unitCube_def : unitCube = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by rfl

@[simp, grind =]
theorem mem_unitCube_iff {z : ℝ × ℝ} :
    z ∈ unitCube ↔ (0 ≤ z.1 ∧ z.1 ≤ 1) ∧ (0 ≤ z.2 ∧ z.2 ≤ 1) := by
  rw [unitCube_def, Set.mem_prod, Set.mem_Icc, Set.mem_Icc]

/-- The half-open unit square `[0, 1)^2` is contained in the closed unit square `[0, 1]^2`. -/
theorem unitSquare_subset_unitCube : unitSquare ⊆ unitCube :=
  Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self

/-- The topological closure of `[0, 1)^2` in `ℝ × ℝ` equals `[0, 1]^2`. -/
theorem closure_unitSquare_eq_unitCube : closure unitSquare = unitCube := by
  rw [unitSquare_def, unitCube_def, closure_prod_eq, closure_Ico zero_ne_one]

/-- Coordinatewise modulo-`ℤ²` translation `α_γ(z) = (fract(z₁ + γ₁), fract(z₂ + γ₂))`. -/
noncomputable def unitSquareShift (γ : ℝ × ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (Int.fract (z.1 + γ.1), Int.fract (z.2 + γ.2))
theorem unitSquareShift_def (γ : ℝ × ℝ) :
    unitSquareShift γ = fun z ↦ (Int.fract (z.1 + γ.1), Int.fract (z.2 + γ.2)) := by rfl

@[simp, grind =]
theorem unitSquareShift_apply (γ z : ℝ × ℝ) :
    unitSquareShift γ z = (Int.fract (z.1 + γ.1), Int.fract (z.2 + γ.2)) := by rfl
theorem unitSquareShift_fst (γ z : ℝ × ℝ) : (unitSquareShift γ z).1 = Int.fract (z.1 + γ.1) := by
  rfl
theorem unitSquareShift_snd (γ z : ℝ × ℝ) : (unitSquareShift γ z).2 = Int.fract (z.2 + γ.2) := by
  rfl

/-- Every image point of `unitSquareShift γ` lies in `[0, 1)^2`. -/
theorem unitSquareShift_mem_unitSquare (γ z : ℝ × ℝ) : unitSquareShift γ z ∈ unitSquare := by
  simp [Int.fract_nonneg, Int.fract_lt_one]
/-- The map `unitSquareShift γ` maps `[0, 1)^2` into `[0, 1)^2`. -/
theorem mapsTo_unitSquareShift_unitSquare (γ : ℝ × ℝ) :
    Set.MapsTo (unitSquareShift γ) unitSquare unitSquare :=
  fun z _ ↦ unitSquareShift_mem_unitSquare γ z

/-- Modulo-`ℤ²` decomposition of `z + γ` into `unitSquareShift γ z` plus an integer pair. -/
theorem exists_int_add_eq_unitSquareShift (γ z : ℝ × ℝ) :
    ∃ j k : ℤ, z + γ = ((unitSquareShift γ z).1 + (j : ℝ), (unitSquareShift γ z).2 + (k : ℝ)) :=
  ⟨⌊z.1 + γ.1⌋, ⌊z.2 + γ.2⌋, Prod.ext (Int.fract_add_floor _).symm (Int.fract_add_floor _).symm⟩

private lemma fract_fract_add (a b : ℝ) : Int.fract (Int.fract a + b) = Int.fract (a + b) := by
  rw [add_comm, Int.fract_add_fract, add_comm]

/-- Composing two modulo-`ℤ²` translations corresponds to adding their translation vectors. -/
theorem unitSquareShift_comp_apply (γ₁ γ₂ z : ℝ × ℝ) :
    unitSquareShift γ₁ (unitSquareShift γ₂ z) = unitSquareShift (γ₂ + γ₁) z := by
  ext <;> simp [add_assoc]
/-- Composing `unitSquareShift γ₁` and `unitSquareShift γ₂` on `[0, 1)^2` gives
`unitSquareShift (γ₂ + γ₁)`. -/
theorem unitSquareShift_comp_on_unitSquare (γ₁ γ₂ : ℝ × ℝ) :
    Set.EqOn (unitSquareShift γ₁ ∘ unitSquareShift γ₂) (unitSquareShift (γ₂ + γ₁)) unitSquare :=
  fun z _ ↦ unitSquareShift_comp_apply γ₁ γ₂ z

/-- Zero modulo-`ℤ²` translation fixes every point of `[0, 1)^2`. -/
theorem unitSquareShift_zero_of_mem_unitSquare {z : ℝ × ℝ} (hz : z ∈ unitSquare) :
    unitSquareShift 0 z = z := by
  rcases mem_unitSquare_iff.mp hz with ⟨hz1, hz2⟩
  exact Prod.ext (by simp [Int.fract_eq_self.mpr hz1]) (by simp [Int.fract_eq_self.mpr hz2])
/-- Left inverse property of `unitSquareShift (-γ)` for `unitSquareShift γ` on `[0, 1)^2`. -/
theorem unitSquareShift_neg_cancel_left {z : ℝ × ℝ} (hz : z ∈ unitSquare) (γ : ℝ × ℝ) :
    unitSquareShift (-γ) (unitSquareShift γ z) = z := by
  rw [unitSquareShift_comp_apply, add_neg_cancel, unitSquareShift_zero_of_mem_unitSquare hz]
/-- Right inverse property of `unitSquareShift (-γ)` for `unitSquareShift γ` on `[0, 1)^2`. -/
theorem unitSquareShift_neg_cancel_right {z : ℝ × ℝ} (hz : z ∈ unitSquare) (γ : ℝ × ℝ) :
    unitSquareShift γ (unitSquareShift (-γ) z) = z := by
  rw [unitSquareShift_comp_apply, neg_add_cancel, unitSquareShift_zero_of_mem_unitSquare hz]

/-- The modulo-`ℤ²` translation `unitSquareShift γ` restricts to a bijection on `[0, 1)^2`. -/
theorem bijOn_unitSquareShift (γ : ℝ × ℝ) :
    Set.BijOn (unitSquareShift γ) unitSquare unitSquare := by
  refine ⟨mapsTo_unitSquareShift_unitSquare γ, fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_, fun z hz ↦ ?_⟩
  · rw [← unitSquareShift_neg_cancel_left hz₁ γ, hEq, unitSquareShift_neg_cancel_left hz₂ γ]
  · exact ⟨unitSquareShift (-γ) z, unitSquareShift_mem_unitSquare (-γ) z,
      unitSquareShift_neg_cancel_right hz γ⟩

/-- Self-equivalence of `↥unitSquare` induced by `unitSquareShift γ` with inverse `-γ`. -/
noncomputable def unitSquareShiftEquiv (γ : ℝ × ℝ) : ↥unitSquare ≃ ↥unitSquare where
  toFun z := ⟨unitSquareShift γ z.1, unitSquareShift_mem_unitSquare γ z.1⟩
  invFun z := ⟨unitSquareShift (-γ) z.1, unitSquareShift_mem_unitSquare (-γ) z.1⟩
  left_inv z := Subtype.ext (unitSquareShift_neg_cancel_left z.2 γ)
  right_inv z := Subtype.ext (unitSquareShift_neg_cancel_right z.2 γ)
theorem unitSquareShiftEquiv_def (γ : ℝ × ℝ) :
    unitSquareShiftEquiv γ =
      { toFun := fun z ↦ ⟨unitSquareShift γ z.1, unitSquareShift_mem_unitSquare γ z.1⟩
        invFun := fun z ↦ ⟨unitSquareShift (-γ) z.1, unitSquareShift_mem_unitSquare (-γ) z.1⟩
        left_inv := fun z ↦ Subtype.ext (unitSquareShift_neg_cancel_left z.2 γ)
        right_inv := fun z ↦ Subtype.ext (unitSquareShift_neg_cancel_right z.2 γ) } := by rfl

@[simp, grind =]
theorem unitSquareShiftEquiv_apply (γ : ℝ × ℝ) (z : ↥unitSquare) :
    unitSquareShiftEquiv γ z = ⟨unitSquareShift γ z.1, unitSquareShift_mem_unitSquare γ z.1⟩ := by
  rfl
theorem coe_unitSquareShiftEquiv_apply (γ : ℝ × ℝ) (z : ↥unitSquare) :
    ((unitSquareShiftEquiv γ z : ↥unitSquare) : ℝ × ℝ) = unitSquareShift γ z.1 := by rfl
@[simp, grind =]
theorem unitSquareShiftEquiv_symm (γ : ℝ × ℝ) :
    (unitSquareShiftEquiv γ).symm = unitSquareShiftEquiv (-γ) := by ext z <;> rfl
theorem unitSquareShiftEquiv_symm_apply (γ : ℝ × ℝ) (z : ↥unitSquare) :
    (unitSquareShiftEquiv γ).symm z =
      ⟨unitSquareShift (-γ) z.1, unitSquareShift_mem_unitSquare (-γ) z.1⟩ := by rfl
/-- Bijectivity of `unitSquareShiftEquiv γ` on `↥unitSquare`. -/
theorem bijective_unitSquareShiftEquiv (γ : ℝ × ℝ) :
    Function.Bijective (unitSquareShiftEquiv γ) := (unitSquareShiftEquiv γ).bijective

/-- Explicit `n`-fold iterate formula for `unitSquareShift γ` starting at `z ∈ [0, 1)^2`. -/
theorem iterate_unitSquareShift_apply {z : ℝ × ℝ} (hz : z ∈ unitSquare) (γ : ℝ × ℝ) (n : ℕ) :
    (unitSquareShift γ)^[n] z =
      (Int.fract (z.1 + (n : ℝ) * γ.1), Int.fract (z.2 + (n : ℝ) * γ.2)) := by
  induction n with
  | zero =>
      rcases mem_unitSquare_iff.mp hz with ⟨hz1, hz2⟩
      simp [Int.fract_eq_self.mpr hz1, Int.fract_eq_self.mpr hz2]
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]; ext <;>
        (simp only [unitSquareShift_apply, fract_fract_add, Nat.cast_add, Nat.cast_one];
          congr 1; ring)

/-- Every forward iterate `(unitSquareShift γ)^[n] z` of `z ∈ [0, 1)^2` lies in `[0, 1)^2`. -/
theorem iterate_unitSquareShift_mem_unitSquare {z : ℝ × ℝ} (hz : z ∈ unitSquare) (γ : ℝ × ℝ)
    (n : ℕ) : (unitSquareShift γ)^[n] z ∈ unitSquare := by
  rw [iterate_unitSquareShift_apply hz γ n]; simp [Int.fract_nonneg, Int.fract_lt_one]

/-- Forward invariance of `S ⊆ ℝ × ℝ` under `f` propagates to all `ℕ`-iterates `f^[n]`. -/
theorem mapsTo_iterate_of_mapsTo {f : ℝ × ℝ → ℝ × ℝ} {S : Set (ℝ × ℝ)} (h : Set.MapsTo f S S)
    (n : ℕ) : Set.MapsTo (f^[n]) S S := h.iterate n

/-- If `S` is forward-invariant under `f`, then `⋃ n : ℕ, f^[n] '' S` is contained in `S`. -/
theorem iUnion_iterate_image_subset_of_mapsTo {f : ℝ × ℝ → ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (h : Set.MapsTo f S S) : (⋃ n : ℕ, f^[n] '' S) ⊆ S :=
  Set.iUnion_subset fun n ↦ (mapsTo_iterate_of_mapsTo h n).image_subset

/-- Forward orbits under `unitSquareShift γ` from a forward-invariant `S` remain in `S`. -/
theorem orbit_unitSquareShift_subset_of_mapsTo {γ : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (hinv : Set.MapsTo (unitSquareShift γ) S S) {z : ℝ × ℝ} (hz : z ∈ S) :
    Set.range (fun n : ℕ ↦ (unitSquareShift γ)^[n] z) ⊆ S := by
  rintro _ ⟨n, rfl⟩; exact mapsTo_iterate_of_mapsTo hinv n hz

end UnitSquareShift

section RatSpanOnePair

/-- The `ℚ`-submodule `ℚ + ℚ α + ℚ β` of `ℝ` spanned by `{1, α, β}`. -/
noncomputable def ratSpanOnePair (α β : ℝ) : Submodule ℚ ℝ :=
  Submodule.span ℚ ({1, α, β} : Set ℝ)
theorem ratSpanOnePair_def (α β : ℝ) :
    ratSpanOnePair α β = Submodule.span ℚ ({1, α, β} : Set ℝ) := by rfl

/-- The generator `1` belongs to `ratSpanOnePair α β`. -/
theorem one_mem_ratSpanOnePair (α β : ℝ) : (1 : ℝ) ∈ ratSpanOnePair α β :=
  Submodule.subset_span (by simp)
/-- The generator `α` belongs to `ratSpanOnePair α β`. -/
theorem fst_mem_ratSpanOnePair (α β : ℝ) : α ∈ ratSpanOnePair α β :=
  Submodule.subset_span (by simp)
/-- The generator `β` belongs to `ratSpanOnePair α β`. -/
theorem snd_mem_ratSpanOnePair (α β : ℝ) : β ∈ ratSpanOnePair α β :=
  Submodule.subset_span (by simp)

/-- Explicit rational-combination characterization of membership in `ℚ + ℚ α + ℚ β`. -/
@[simp, grind =]
theorem mem_ratSpanOnePair_iff {α β x : ℝ} :
    x ∈ ratSpanOnePair α β ↔ ∃ q₀ q₁ q₂ : ℚ, x = (q₀ : ℝ) + (q₁ : ℝ) * α + (q₂ : ℝ) * β := by
  rw [ratSpanOnePair_def]; refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨q₀, y, hy, rfl⟩ := Submodule.mem_span_insert.mp hx
    obtain ⟨q₁, z, hz, rfl⟩ := Submodule.mem_span_insert.mp hy
    obtain ⟨q₂, rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨q₀, q₁, q₂, by simp [Rat.smul_def]; ring⟩
  · rintro ⟨q₀, q₁, q₂, rfl⟩
    let W := Submodule.span ℚ ({1, α, β} : Set ℝ)
    refine Submodule.add_mem W (Submodule.add_mem W ?_ ?_) ?_
    · simpa [Rat.smul_def] using Submodule.smul_mem W q₀ (one_mem_ratSpanOnePair α β)
    · simpa [Rat.smul_def] using Submodule.smul_mem W q₁ (fst_mem_ratSpanOnePair α β)
    · simpa [Rat.smul_def] using Submodule.smul_mem W q₂ (snd_mem_ratSpanOnePair α β)

/-- The `ℚ`-submodule `ratSpanOnePair α β` is finitely generated over `ℚ`. -/
scoped instance instModuleFiniteRatSpanOnePair (α β : ℝ) : Module.Finite ℚ (ratSpanOnePair α β) :=
  Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.toFinite ({1, α, β} : Set ℝ)))

private lemma range_vecThree_eq (α β : ℝ) :
    Set.range (![1, α, β] : Fin 3 → ℝ) = ({1, α, β} : Set ℝ) := by
  ext x; simp only [Set.mem_range, Fin.exists_fin_succ, Fin.exists_fin_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Set.mem_insert_iff, Set.mem_singleton_iff, or_false]; tauto

/-- The `ℚ`-dimension of `ℚ + ℚ α + ℚ β` is at least `1` because `1 ≠ 0` lies in the span. -/
theorem one_le_finrank_ratSpanOnePair (α β : ℝ) : 1 ≤ Module.finrank ℚ (ratSpanOnePair α β) := by
  have : Nontrivial (ratSpanOnePair α β) := ⟨⟨0, Submodule.zero_mem _⟩,
    ⟨1, one_mem_ratSpanOnePair α β⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
  exact Module.finrank_pos

/-- The `ℚ`-dimension of `ℚ + ℚ α + ℚ β` is at most `3`. -/
theorem finrank_ratSpanOnePair_le_three (α β : ℝ) :
    Module.finrank ℚ (ratSpanOnePair α β) ≤ 3 := by
  rw [ratSpanOnePair_def, ← range_vecThree_eq α β]
  exact (finrank_range_le_card (![1, α, β] : Fin 3 → ℝ)).trans_eq (by simp)

/-- `dim_ℚ(ℚ + ℚ α + ℚ β) = 1` holds if and only if both `α` and `β` are rational. -/
theorem finrank_ratSpanOnePair_eq_one_iff {α β : ℝ} :
    Module.finrank ℚ (ratSpanOnePair α β) = 1 ↔
      (∃ q₁ : ℚ, α = (q₁ : ℝ)) ∧ (∃ q₂ : ℚ, β = (q₂ : ℝ)) := by
  let L := Submodule.span ℚ ({(1 : ℝ)} : Set ℝ)
  have hle : L ≤ ratSpanOnePair α β := Submodule.span_mono (by simp)
  have hfin1 : Module.finrank ℚ L = 1 := finrank_span_singleton (one_ne_zero : (1 : ℝ) ≠ 0)
  have : Module.Finite ℚ (ratSpanOnePair α β) := instModuleFiniteRatSpanOnePair α β
  refine ⟨fun hdim ↦ ?_, ?_⟩
  · have hEq := Submodule.eq_of_le_of_finrank_eq hle (hfin1.trans hdim.symm)
    obtain ⟨q₁, hq₁⟩ := Submodule.mem_span_singleton.mp (hEq.symm ▸ fst_mem_ratSpanOnePair α β)
    obtain ⟨q₂, hq₂⟩ := Submodule.mem_span_singleton.mp (hEq.symm ▸ snd_mem_ratSpanOnePair α β)
    exact ⟨⟨q₁, by simpa [Rat.smul_def] using hq₁.symm⟩,
      ⟨q₂, by simpa [Rat.smul_def] using hq₂.symm⟩⟩
  · rintro ⟨⟨q₁, rfl⟩, ⟨q₂, rfl⟩⟩
    have hEq : ratSpanOnePair (q₁ : ℝ) (q₂ : ℝ) = L := by
      refine le_antisymm (Submodule.span_le.mpr ?_) hle; rintro x (rfl | rfl | rfl)
      · exact Submodule.subset_span rfl
      · simpa [Rat.smul_def] using Submodule.smul_mem L q₁ (Submodule.subset_span rfl)
      · simpa [Rat.smul_def] using Submodule.smul_mem L q₂ (Submodule.subset_span rfl)
    rw [hEq, hfin1]

end RatSpanOnePair

section FinrankTwoInfiniteOrbit

/-- Whenever `dim_ℚ(ℚ + ℚ α + ℚ β) ≥ 2`, at least one of `α` and `β` is irrational. -/
theorem irrational_or_irrational_of_two_le_finrank_ratSpanOnePair {α β : ℝ}
    (hdim : 2 ≤ Module.finrank ℚ (ratSpanOnePair α β)) : Irrational α ∨ Irrational β := by
  by_contra hnot; push Not at hnot; rcases hnot with ⟨hα, hβ⟩
  rw [Irrational, Set.mem_range, not_not] at hα hβ
  rcases hα with ⟨q₁, hq₁⟩; rcases hβ with ⟨q₂, hq₂⟩
  have h1 := finrank_ratSpanOnePair_eq_one_iff.mpr ⟨⟨q₁, hq₁.symm⟩, ⟨q₂, hq₂.symm⟩⟩; omega

/-- If `dim_ℚ(ℚ + ℚ α + ℚ β) = 2`, then either `α` is irrational or `β` is irrational. -/
theorem irrational_or_irrational_of_finrank_ratSpanOnePair_eq_two {α β : ℝ}
    (hdim : Module.finrank ℚ (ratSpanOnePair α β) = 2) : Irrational α ∨ Irrational β :=
  irrational_or_irrational_of_two_le_finrank_ratSpanOnePair (by omega)

/-- If `dim_ℚ(ℚ + ℚ α + ℚ β) ≥ 2`, then `(α, β)` cannot lie in the integer lattice `ℤ²`. -/
theorem not_int_pair_of_finrank_ratSpanOnePair_ge_two {α β : ℝ}
    (hdim : 2 ≤ Module.finrank ℚ (ratSpanOnePair α β)) :
    ¬ ∃ m n : ℤ, α = (m : ℝ) ∧ β = (n : ℝ) := by
  rintro ⟨m, n, rfl, rfl⟩
  have h1 : Module.finrank ℚ (ratSpanOnePair (m : ℝ) (n : ℝ)) = 1 :=
    finrank_ratSpanOnePair_eq_one_iff.mpr ⟨⟨m, by push_cast; rfl⟩, ⟨n, by push_cast; rfl⟩⟩
  omega

private lemma not_irrational_of_fract_nat_mul_eq {z₀ c : ℝ} {m n : ℕ} (hmn : m < n)
    (hEq : Int.fract (z₀ + (m : ℝ) * c) = Int.fract (z₀ + (n : ℝ) * c)) : ¬ Irrational c := by
  intro hc
  let k : ℤ := ⌊z₀ + (n : ℝ) * c⌋ - ⌊z₀ + (m : ℝ) * c⌋
  let d : ℕ := n - m
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hmn).ne'
  have hm_eq := Int.fract_add_floor (z₀ + (m : ℝ) * c)
  have hn_eq := Int.fract_add_floor (z₀ + (n : ℝ) * c)
  have hmul : (d : ℝ) * c = (k : ℝ) := by rw [Nat.cast_sub hmn.le]; dsimp [k]; push_cast; linarith
  exact hc ⟨(k : ℚ) / (d : ℚ), by push_cast; rw [div_eq_iff hd_ne]; linarith⟩

/-- If at least one coordinate of `γ` is irrational, then for every `z ∈ [0, 1)^2` the forward
orbit `n ↦ (unitSquareShift γ)^[n] z` is injective on `ℕ`. -/
theorem injective_iterate_unitSquareShift_of_irrational {γ : ℝ × ℝ}
    (hγ : Irrational γ.1 ∨ Irrational γ.2) {z : ℝ × ℝ} (hz : z ∈ unitSquare) :
    Function.Injective (fun n : ℕ ↦ (unitSquareShift γ)^[n] z) := by
  intro m n hEq; dsimp only at hEq
  rw [iterate_unitSquareShift_apply hz γ m, iterate_unitSquareShift_apply hz γ n,
    Prod.mk.injEq] at hEq
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact (hγ.elim (not_irrational_of_fract_nat_mul_eq hlt hEq.1)
      (not_irrational_of_fract_nat_mul_eq hlt hEq.2)).elim
  · rfl
  · exact (hγ.elim (not_irrational_of_fract_nat_mul_eq hgt hEq.1.symm)
      (not_irrational_of_fract_nat_mul_eq hgt hEq.2.symm)).elim

/-- When `dim_ℚ(ℚ + ℚ α + ℚ β) = 2`, every nonempty `unitSquareShift (-β, α)`-invariant subset
`S ⊆ [0, 1)^2` is infinite. -/
theorem infinite_of_mapsTo_unitSquareShift_of_finrank_eq_two {α β : ℝ}
    (hdim : Module.finrank ℚ (ratSpanOnePair α β) = 2) {S : Set (ℝ × ℝ)} (hS_sub : S ⊆ unitSquare)
    (hS_ne : S.Nonempty) (hinv : Set.MapsTo (unitSquareShift (-β, α)) S S) : S.Infinite := by
  obtain ⟨z, hzS⟩ := hS_ne
  have hγ : Irrational (-β, α).1 ∨ Irrational (-β, α).2 :=
    (irrational_or_irrational_of_finrank_ratSpanOnePair_eq_two hdim).elim Or.inr
      (fun hβ ↦ Or.inl (irrational_neg_iff.mpr hβ))
  exact (Set.infinite_range_of_injective
    (injective_iterate_unitSquareShift_of_irrational hγ (hS_sub hzS))).mono
    (orbit_unitSquareShift_subset_of_mapsTo hinv hzS)

/-- Non-finiteness of any nonempty `unitSquareShift (-β, α)`-invariant subset of `[0, 1)^2` when
`dim_ℚ(ℚ + ℚ α + ℚ β) = 2`. -/
theorem not_finite_of_mapsTo_unitSquareShift_of_finrank_eq_two {α β : ℝ}
    (hdim : Module.finrank ℚ (ratSpanOnePair α β) = 2) {S : Set (ℝ × ℝ)} (hS_sub : S ⊆ unitSquare)
    (hS_ne : S.Nonempty) (hinv : Set.MapsTo (unitSquareShift (-β, α)) S S) : ¬ S.Finite :=
  infinite_of_mapsTo_unitSquareShift_of_finrank_eq_two hdim hS_sub hS_ne hinv

end FinrankTwoInfiniteOrbit

section FinrankThreeDenseOrbit

/-- `dim_ℚ(ℚ + ℚ α + ℚ β) = 3` holds if and only if `![1, α, β] : Fin 3 → ℝ` is `ℚ`-linearly
independent. -/
theorem finrank_ratSpanOnePair_eq_three_iff_linearIndependent {α β : ℝ} :
    Module.finrank ℚ (ratSpanOnePair α β) = 3 ↔
      LinearIndependent ℚ (![1, α, β] : Fin 3 → ℝ) := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, range_vecThree_eq,
    ← ratSpanOnePair_def, Fintype.card_fin, eq_comm]

/-- When `dim_ℚ(ℚ + ℚ α + ℚ β) = 3`, `![-β, α] : Fin 2 → ℝ` is non-resonant modulo `ℤ²`. -/
theorem isNonResonantModZ_neg_snd_fst_of_finrank_eq_three {α β : ℝ}
    (hdim : Module.finrank ℚ (ratSpanOnePair α β) = 3) :
    UnitAddTorus.IsNonResonantModZ (![-β, α] : Fin 2 → ℝ) := by
  have hli := finrank_ratSpanOnePair_eq_three_iff_linearIndependent.mp hdim
  refine UnitAddTorus.isNonResonantModZ_of_linearIndependent_cons_one ?_
  rw [Fintype.linearIndependent_iff] at hli ⊢; intro g hg
  have hg' : ∑ i : Fin 3, (![g 0, g 2, -g 1] : Fin 3 → ℚ) i • (![1, α, β] : Fin 3 → ℝ) i = 0 := by
    rw [Fin.sum_univ_three] at hg ⊢
    change g 0 • (1 : ℝ) + g 1 • (-β) + g 2 • α = 0 at hg
    change g 0 • (1 : ℝ) + g 2 • α + (-g 1) • β = 0
    simp only [Rat.smul_def, Rat.cast_neg] at hg ⊢; linarith
  have hzero := hli ![g 0, g 2, -g 1] hg'
  intro i; fin_cases i
  · exact hzero 0
  · exact neg_eq_zero.mp (hzero 2)
  · exact hzero 1

/-- When `dim_ℚ(ℚ + ℚ α + ℚ β) = 3`, for every `z ∈ [0, 1)^2` the forward orbit of `z` under
`unitSquareShift (-β, α)` is dense in `[0, 1)^2`. -/
theorem unitSquare_subset_closure_orbit_of_finrank_eq_three {α β : ℝ}
    (hdim : Module.finrank ℚ (ratSpanOnePair α β) = 3) {z : ℝ × ℝ} (hz : z ∈ unitSquare) :
    unitSquare ⊆ closure (Set.range fun n : ℕ ↦ (unitSquareShift (-β, α))^[n] z) := by
  have hθ := isNonResonantModZ_neg_snd_fst_of_finrank_eq_three hdim
  intro w hw; rcases mem_unitSquare_iff.mp hw with ⟨⟨hw1_ge, hw1_lt⟩, ⟨hw2_ge, hw2_lt⟩⟩
  rw [Metric.mem_closure_iff]; intro ε hε
  let δ : ℝ := min (ε / 2) (min ((1 - w.1) / 2) ((1 - w.2) / 2))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδ_ε : δ ≤ ε / 2 := min_le_left _ _
  have hδ_w1 : δ ≤ (1 - w.1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_w2 : δ ≤ (1 - w.2) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨n, p, hnp⟩ := UnitAddTorus.exists_nat_abs_add_mul_sub_sub_lt_of_isNonResonantModZ hθ
    ![z.1, z.2] ![w.1 + δ, w.2 + δ] hδ_pos
  let y₁ : ℝ := z.1 + (n : ℝ) * (-β) - (p 0 : ℝ)
  let y₂ : ℝ := z.2 + (n : ℝ) * α - (p 1 : ℝ)
  have hy₁_bounds := abs_lt.mp (by simpa [y₁] using hnp 0 : |y₁ - (w.1 + δ)| < δ)
  have hy₂_bounds := abs_lt.mp (by simpa [y₂] using hnp 1 : |y₂ - (w.2 + δ)| < δ)
  have hfract₁ : Int.fract (z.1 + (n : ℝ) * (-β)) = y₁ := by
    rw [show z.1 + (n : ℝ) * (-β) = y₁ + (p 0 : ℝ) by dsimp [y₁]; ring, Int.fract_add_intCast,
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  have hfract₂ : Int.fract (z.2 + (n : ℝ) * α) = y₂ := by
    rw [show z.2 + (n : ℝ) * α = y₂ + (p 1 : ℝ) by dsimp [y₂]; ring, Int.fract_add_intCast,
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  refine ⟨(unitSquareShift (-β, α))^[n] z, ⟨n, rfl⟩, ?_⟩
  rw [iterate_unitSquareShift_apply hz (-β, α) n]
  simp only [hfract₁, hfract₂, Prod.dist_eq, Real.dist_eq, max_lt_iff]
  exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- When `dim_ℚ(ℚ + ℚ α + ℚ β) = 3`, every nonempty `unitSquareShift (-β, α)`-invariant subset
`S ⊆ [0, 1)^2` has closure containing `[0, 1)^2`. -/
theorem unitSquare_subset_closure_of_mapsTo_unitSquareShift_of_finrank_eq_three {α β : ℝ}
    (hdim : Module.finrank ℚ (ratSpanOnePair α β) = 3) {S : Set (ℝ × ℝ)} (hS_sub : S ⊆ unitSquare)
    (hS_ne : S.Nonempty) (hinv : Set.MapsTo (unitSquareShift (-β, α)) S S) :
    unitSquare ⊆ closure S := by
  obtain ⟨z, hzS⟩ := hS_ne
  exact (unitSquare_subset_closure_orbit_of_finrank_eq_three hdim (hS_sub hzS)).trans
    (closure_mono (orbit_unitSquareShift_subset_of_mapsTo hinv hzS))

/-- When `dim_ℚ(ℚ + ℚ α + ℚ β) = 3`, the ambient closure of every nonempty
`unitSquareShift (-β, α)`-invariant subset `S ⊆ [0, 1)^2` equals `[0, 1]^2`. -/
theorem closure_eq_unitCube_of_mapsTo_unitSquareShift_of_finrank_eq_three {α β : ℝ}
    (hdim : Module.finrank ℚ (ratSpanOnePair α β) = 3) {S : Set (ℝ × ℝ)} (hS_sub : S ⊆ unitSquare)
    (hS_ne : S.Nonempty) (hinv : Set.MapsTo (unitSquareShift (-β, α)) S S) :
    closure S = unitCube := by
  have hsub :=
    unitSquare_subset_closure_of_mapsTo_unitSquareShift_of_finrank_eq_three hdim hS_sub hS_ne hinv
  rw [← closure_unitSquare_eq_unitCube]
  exact Set.Subset.antisymm (closure_mono hS_sub) (closure_minimal hsub isClosed_closure)

/-- Subtype density in `↥unitSquare` of any nonempty `unitSquareShift (-β, α)`-invariant subset
`S ⊆ [0, 1)^2` when `dim_ℚ(ℚ + ℚ α + ℚ β) = 3`. -/
theorem dense_subtype_of_mapsTo_unitSquareShift_of_finrank_eq_three {α β : ℝ}
    (hdim : Module.finrank ℚ (ratSpanOnePair α β) = 3) {S : Set (ℝ × ℝ)} (hS_sub : S ⊆ unitSquare)
    (hS_ne : S.Nonempty) (hinv : Set.MapsTo (unitSquareShift (-β, α)) S S) :
    Dense {x : ↥unitSquare | (x : ℝ × ℝ) ∈ S} := by
  have hsub :=
    unitSquare_subset_closure_of_mapsTo_unitSquareShift_of_finrank_eq_three hdim hS_sub hS_ne hinv
  rw [Metric.dense_iff]; intro x ε hε
  obtain ⟨y, hyS, hy_dist⟩ := Metric.mem_closure_iff.mp (hsub x.2) ε hε
  exact ⟨⟨y, hS_sub hyS⟩, by simpa [Metric.mem_ball, Subtype.dist_eq, dist_comm] using hy_dist,
    hyS⟩

end FinrankThreeDenseOrbit

section IntendedDomainWitnesses

/-- Concrete intended-domain witness of `ℚ`-dimension `2`: `dim_ℚ(ℚ + ℚ √2 + ℚ · 0) = 2`. -/
theorem finrank_ratSpanOnePair_sqrt_two_zero :
    Module.finrank ℚ (ratSpanOnePair √2 0) = 2 := by
  have hge1 := one_le_finrank_ratSpanOnePair √2 0
  have hne1 : Module.finrank ℚ (ratSpanOnePair √2 0) ≠ 1 := fun h1 ↦ by
    obtain ⟨⟨q₁, hq₁⟩, _⟩ := finrank_ratSpanOnePair_eq_one_iff.mp h1
    exact irrational_sqrt_two ⟨q₁, hq₁.symm⟩
  have hEq : ratSpanOnePair √2 0 = Submodule.span ℚ (Set.range (![1, √2] : Fin 2 → ℝ)) := by
    rw [ratSpanOnePair_def]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
    · rintro x (rfl | rfl | rfl)
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.zero_mem _
    · rintro x ⟨i, rfl⟩; fin_cases i <;> simp
  have hle2 : Module.finrank ℚ (ratSpanOnePair √2 0) ≤ 2 := by
    rw [hEq]; exact (finrank_range_le_card (![1, √2] : Fin 2 → ℝ)).trans_eq (by simp)
  omega

private lemma irrational_sqrt_three : Irrational √3 := by
  simpa using Nat.Prime.irrational_sqrt (by decide : Nat.Prime 3)

private lemma irrational_sqrt_six : Irrational √6 := by
  refine irrational_sqrt_ofNat_iff.mpr fun ⟨k, hk⟩ ↦ ?_
  have : k < 3 := by nlinarith
  interval_cases k <;> omega

/-- Concrete intended-domain witness of `ℚ`-dimension `3`: `dim_ℚ(ℚ + ℚ √2 + ℚ √3) = 3`. -/
theorem finrank_ratSpanOnePair_sqrt_two_sqrt_three :
    Module.finrank ℚ (ratSpanOnePair √2 √3) = 3 := by
  rw [finrank_ratSpanOnePair_eq_three_iff_linearIndependent, Fintype.linearIndependent_iff]
  intro g hg; rw [Fin.sum_univ_three] at hg
  change g 0 • (1 : ℝ) + g 1 • √2 + g 2 • √3 = 0 at hg
  simp only [Rat.smul_def, mul_one] at hg
  have hg2_zero : g 2 = 0 := by
    by_contra hg2; by_cases hg1 : g 1 = 0
    · have hg2R : (g 2 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hg2
      simp only [hg1, Rat.cast_zero, zero_mul, add_zero] at hg
      exact irrational_sqrt_three ⟨-g 0 / g 2, by push_cast; rw [div_eq_iff hg2R]; linarith⟩
    · have hprodR : ((2 * g 1 * g 2 : ℚ) : ℝ) ≠ 0 :=
        Rat.cast_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hg1) hg2)
      have hmul23 : √2 * √3 = √6 := by
        rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]; norm_num
      have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by positivity)
      have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by positivity)
      have hexp : 2 * (g 1 : ℝ) ^ 2 + 3 * (g 2 : ℝ) ^ 2 + 2 * (g 1 : ℝ) * (g 2 : ℝ) * √6 =
          (g 0 : ℝ) ^ 2 := by
        calc 2 * (g 1 : ℝ) ^ 2 + 3 * (g 2 : ℝ) ^ 2 + 2 * (g 1 : ℝ) * (g 2 : ℝ) * √6
            = (g 1 : ℝ) ^ 2 * √2 ^ 2 + (g 2 : ℝ) ^ 2 * √3 ^ 2 +
                2 * (g 1 : ℝ) * (g 2 : ℝ) * (√2 * √3) := by rw [h2, h3, hmul23]; ring
          _ = ((g 1 : ℝ) * √2 + (g 2 : ℝ) * √3) ^ 2 := by ring
          _ = (-(g 0 : ℝ)) ^ 2 := by congr 1; linarith
          _ = (g 0 : ℝ) ^ 2 := by ring
      exact irrational_sqrt_six ⟨(g 0 ^ 2 - 2 * g 1 ^ 2 - 3 * g 2 ^ 2) / (2 * g 1 * g 2), by
        rw [Rat.cast_div, div_eq_iff hprodR]; push_cast; linarith⟩
  have hg1_zero : g 1 = 0 := by
    by_contra hg1; have hg1R : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hg1
    simp only [hg2_zero, Rat.cast_zero, zero_mul, add_zero] at hg
    exact irrational_sqrt_two ⟨-g 0 / g 1, by push_cast; rw [div_eq_iff hg1R]; linarith⟩
  have hg0_zero : g 0 = 0 := by
    simp only [hg1_zero, hg2_zero, Rat.cast_zero, zero_mul, add_zero] at hg; exact_mod_cast hg
  intro i; fin_cases i
  · exact hg0_zero
  · exact hg1_zero
  · exact hg2_zero

end IntendedDomainWitnesses

end Papers.arxiv_2110_04053

end
