module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Maxwell, "Generalising Kapranov's
   theorem for tropical geometry over hyperfields", arXiv:2108.01524,
   https://arxiv.org/abs/2108.01524, DOI: https://doi.org/10.1016/j.jalgebra.2023.09.018.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01524.KrasnerMultiplicity
public import Papers.arxiv_2108_01524.TropicalMultiplicity
public import PaperLib.RingTheory.HahnSeries.Closure
public import Mathlib.RingTheory.HahnSeries.Valuation

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Characterising Relatively Algebraically Closed Hyperfield Homomorphisms

This module completes Section 4 (*Characterising RAC Maps*) of James Maxwell, *Generalising
Kapranov's theorem for tropical geometry over hyperfields* (`arXiv:2108.01524v3`, *Journal of
Algebra* 637 (2024)), building on `KrasnerMultiplicity` and `TropicalMultiplicity` under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2108_01524.phase_to_krasner_multiplicity_counterexample`: `p = X² ⊞ X ⊞ 1` over
  `PhaseHyper` pushed forward along `PhaseHyper → KrasnerHyper` violates the fiberwise multiplicity
  bound (`∞ ≰ 2`).
- `Papers.arxiv_2108_01524.doublyDistributive_known_instances`: verification of the doubly
  distributive multiplicity-bound and inheritance properties on `KrasnerHyper`, `DiscreteHyper K`,
  and `MaxTropHyper G`.
- `Papers.arxiv_2108_01524.fiber_rootMult_le_of_hasMultiplicityBound_of_hasInheritance`:
  fiberwise root-multiplicity inequality for hyperfield homomorphisms out of a hyperfield with the
  multiplicity bound and inheritance.
- `Papers.arxiv_2108_01524.fiber_rootMult_eq_of_hasMultiplicityEquality_and_hasInheritance`,
  `Papers.arxiv_2108_01524.isRelAlgClosed_of_hasMultiplicityEquality_and_hasInheritance`:
  sufficient multiplicity-equality, inheritance, and target multiplicity-bound conditions for a
  hyperfield homomorphism `H₁ → H₂` to preserve fiber multiplicities and be RAC, instantiated on
  `ℂ⟦ℝ⟧ → MaxTropHyper ℝ` (`hahnSeries_toMaxTropHyperHom_rac_and_fiber_eq`).
- `Papers.arxiv_2108_01524.tropComplex_quadratic_three_roots`,
  `Papers.arxiv_2108_01524.not_hasMultiplicityBound_tropComplex`: `X² ⊞ X ⊞ 1 ∈ 𝕋ℂ[X]` has
  three distinct roots `-1, i, -i`, refuting the multiplicity bound on `TropComplex`.

## Source correspondence

`main.tex` (`arXiv:2108.01524v3`), Section 4:
- `\label{PKeg}` (lines 665–669): `phase_to_krasner_multiplicity_counterexample`.
- Doubly distributive conjectures (lines 683–689):
  `HyperPoly.DoublyDistributiveMultiplicityBoundConjecture`,
  `HyperPoly.DoublyDistributiveInheritanceConjecture`, and `doublyDistributive_known_instances`.
- `\label{multiboundpfbound}` (lines 693–710):
  `fiber_rootMult_le_of_hasMultiplicityBound_of_hasInheritance`.
- `\label{boundeqRAC}` & Remark (lines 712–724):
  `fiber_rootMult_eq_of_hasMultiplicityEquality_and_hasInheritance`,
  `isRelAlgClosed_of_hasMultiplicityEquality_and_hasInheritance`,
  `hahnSeries_toMaxTropHyperHom_rac_and_fiber_eq`.
- `\label{Ex:TC-multi-bound}` (lines 726–746): `tropComplex_quadratic_three_roots`,
  `not_hasMultiplicityBound_tropComplex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_01524

open Hyperstructure Polynomial

/-! ### Section 1: Example 4.4 (`PhaseHyper → KrasnerHyper` Fiber Multiplicity Counterexample) -/

private lemma ofAngle_injOn_Ioo_pi :
    Set.InjOn PhaseHyper.ofAngle (Set.Ioo (Real.pi / 2) (3 * Real.pi / 2)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  have hval := congrArg PhaseHyper.val heq
  rw [PhaseHyper.val_ofAngle, PhaseHyper.val_ofAngle, Complex.exp_eq_exp_iff_exists_int] at hval
  rcases hval with ⟨n, hn⟩
  have him : θ₁ = θ₂ + (n : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hn
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn_lt : (n : ℝ) < 1 := by nlinarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
  have hn_gt : (-1 : ℝ) < (n : ℝ) := by nlinarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
  have hn1 : n < 1 := by exact_mod_cast hn_lt
  have hn2 : -1 < n := by exact_mod_cast hn_gt
  have hn0 : n = 0 := by omega
  subst hn0
  simpa using him

/-- Over `PhaseHyper`, the quadratic `p = X² ⊞ X ⊞ 1` pushed forward along
`f = KrasnerHyper.ofHyperfield PhaseHyper` has `f_*(p) = X² ⊞ X ⊞ 1` of total and fiber-`1`
multiplicity `2`, while `p` has infinite root-multiplicity sum (`⊤`) over `PhaseHyper`,
`PhaseHyper \ {0}`, and `f⁻¹(1)`, refuting the fiberwise multiplicity bound in general. -/
theorem phase_to_krasner_multiplicity_counterexample :
    let p : HyperPoly PhaseHyper := HyperPoly.ofFin ![1, 1, 1]
    let f := KrasnerHyper.ofHyperfield PhaseHyper
    p.map f = HyperPoly.ofFin ![1, 1, 1] ∧
      (p.map f).totalRootMult = 2 ∧
      (p.map f).rootMult 1 = 2 ∧
      p.totalRootMult = ⊤ ∧
      (∑' a : {a : PhaseHyper // a ≠ 0}, (p.rootMult a.1 : ℕ∞)) = ⊤ ∧
      (∑' a : {a : PhaseHyper // f a = 1}, (p.rootMult a.1 : ℕ∞)) = ⊤ ∧
      ¬ ((∑' a : {a : PhaseHyper // f a = 1}, (p.rootMult a.1 : ℕ∞)) ≤
          ((p.map f).rootMult 1 : ℕ∞)) := by
  classical
  let p : HyperPoly PhaseHyper := HyperPoly.ofFin ![1, 1, 1]
  let f := KrasnerHyper.ofHyperfield PhaseHyper
  have hp_ne : p ≠ 0 := fun h ↦ by simpa [p] using congrArg (fun r ↦ r.coeff 0) h
  have hmap : p.map f = HyperPoly.ofFin ![1, 1, 1] := by
    ext (_ | _ | _ | k)
    · simp [p, f]
    · simp [p, f]
    · simp [p, f]
    · simp [p, f, show ¬ k + 3 < 3 by omega]
  let qK : HyperPoly KrasnerHyper := HyperPoly.ofFin ![1, 1, 1]
  have hqK_ne : qK ≠ 0 := fun h ↦ by simpa [qK] using congrArg (fun r ↦ r.coeff 0) h
  have hqK_deg : qK.natDegree = 2 := le_antisymm (natDegree_ofFin_le _)
    (HyperPoly.le_natDegree_of_ne_zero (by simp [qK]))
  have hqK_min : qK.support.min'
      (Finset.nonempty_iff_ne_empty.mpr (mt HyperPoly.support_eq_empty.mp hqK_ne)) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.min'_le _ 0 (HyperPoly.mem_support_iff.mpr (by simp [qK])))
  have hqK_m1 : (p.map f).rootMult 1 = 2 := by
    rw [hmap, rootMult_krasnerHyper_one hqK_ne, hqK_deg, hqK_min]
  have hqK_tot : (p.map f).totalRootMult = 2 := by
    rw [hmap, HyperPoly.hasMultiplicityEquality_iff.mp krasnerHyper_hasMultiplicityEquality
      qK hqK_ne, hqK_deg]
    rfl
  let p₀ : ℂ[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  have hp₀_map : (p₀.toHyperPoly).map PhaseHyper.ofComplex = p := by
    ext (_ | _ | _ | k)
    · rw [HyperPoly.coeff_map, Polynomial.coeff_toHyperPoly,
        show p₀.coeff 0 = 1 by simp [p₀, Polynomial.coeff_X_pow, Polynomial.coeff_X]]
      simp [p]
    · rw [HyperPoly.coeff_map, Polynomial.coeff_toHyperPoly,
        show p₀.coeff 1 = 1 by
          simp [p₀, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]]
      simp [p]
    · rw [HyperPoly.coeff_map, Polynomial.coeff_toHyperPoly,
        show p₀.coeff 2 = 1 by
          simp [p₀, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]]
      simp [p]
    · rw [HyperPoly.coeff_map, Polynomial.coeff_toHyperPoly,
        show p₀.coeff (k + 3) = 0 by
          simp [p₀, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one,
            show ¬ k + 3 = 2 by omega]]
      simp [p, show ¬ k + 3 < 3 by omega]
  let θ : ℕ → ℝ := fun k ↦ Real.pi / 2 + Real.pi / ((k : ℝ) + 2)
  have hθ_mem : ∀ k : ℕ, θ k ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2) := fun k ↦ by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv_pos : 0 < Real.pi / ((k : ℝ) + 2) := div_pos hpi (by linarith)
    have hdiv_le : Real.pi / ((k : ℝ) + 2) ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left hpi.le (by norm_num) hk
    exact ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩
  have hθ_inj : Function.Injective θ := by
    intro k₁ k₂ heq
    dsimp [θ] at heq
    have hdiv : Real.pi / ((k₁ : ℝ) + 2) = Real.pi / ((k₂ : ℝ) + 2) := by linarith
    have hd1 : ((k₁ : ℝ) + 2) ≠ 0 := by positivity
    have hd2 : ((k₂ : ℝ) + 2) ≠ 0 := by positivity
    rw [div_eq_div_iff hd1 hd2] at hdiv
    have hmul := mul_left_cancel₀ Real.pi_pos.ne' hdiv
    exact Nat.cast_injective (by linarith : (k₁ : ℝ) = (k₂ : ℝ))
  let g : ℕ → {a : PhaseHyper // f a = 1} := fun k ↦
    ⟨PhaseHyper.ofAngle (θ k),
      KrasnerHyper.ofHyperfield_of_ne_zero (PhaseHyper.ofAngle_ne_zero (θ k))⟩
  have hg_inj : Function.Injective g := fun k₁ k₂ heq ↦
    hθ_inj (ofAngle_injOn_Ioo_pi (hθ_mem k₁) (hθ_mem k₂) (congrArg Subtype.val heq))
  have hg_pos : ∀ k : ℕ, (1 : ℕ∞) ≤ (p.rootMult (g k).1 : ℕ∞) := fun k ↦
    Nat.cast_le.mpr ((HyperPoly.rootMult_pos_iff hp_ne).mpr
      (hp₀_map ▸ ofAngle_mem_variety_phase_quadratic (hθ_mem k)))
  have hfib_top : (∑' a : {a : PhaseHyper // f a = 1}, (p.rootMult a.1 : ℕ∞)) = ⊤ := by
    refine eq_top_iff.mpr (le_of_forall_lt fun x hx ↦ ?_)
    lift x to ℕ using hx.ne_top
    let S : Finset {a : PhaseHyper // f a = 1} := (Finset.range (x + 1)).image g
    have hcard : S.card = x + 1 := by
      rw [Finset.card_image_of_injective _ hg_inj, Finset.card_range]
    have hle : ((x + 1 : ℕ) : ℕ∞) ≤
        ∑' a : {a : PhaseHyper // f a = 1}, (p.rootMult a.1 : ℕ∞) := by
      calc ((x + 1 : ℕ) : ℕ∞) = ∑ _a ∈ S, (1 : ℕ∞) := by simp [hcard]
        _ ≤ ∑ a ∈ S, (p.rootMult a.1 : ℕ∞) := Finset.sum_le_sum fun a ha ↦ by
          rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩
          exact hg_pos k
        _ ≤ ∑' a : {a : PhaseHyper // f a = 1}, (p.rootMult a.1 : ℕ∞) := sum_le_tsum S
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self x)) hle
  let eNz : {a : PhaseHyper // a ≠ 0} ≃ {a : PhaseHyper // f a = 1} :=
    { toFun := fun a ↦ ⟨a.1, (KrasnerHyper.ofHyperfield_eq_one_iff).mpr a.2⟩
      invFun := fun a ↦ ⟨a.1, (KrasnerHyper.ofHyperfield_eq_one_iff).mp a.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hnz_top : (∑' a : {a : PhaseHyper // a ≠ 0}, (p.rootMult a.1 : ℕ∞)) = ⊤ := by
    rw [← tsum_comp_eq_tsum_of_equiv eNz.symm (fun a ↦ (p.rootMult a.1 : ℕ∞))]
    exact hfib_top
  have htot_top : p.totalRootMult = ⊤ := by
    rw [HyperPoly.totalRootMult_def]
    refine top_unique (hfib_top ▸ ?_)
    exact tsum_comp_le_tsum_of_injective Subtype.val_injective (fun a ↦ (p.rootMult a : ℕ∞))
  refine ⟨hmap, hqK_tot, hqK_m1, htot_top, hnz_top, hfib_top, ?_⟩
  rw [hfib_top, hqK_m1]
  simp

/-! ### Section 2: Doubly Distributive Conjectures, Lemma 4.8, Theorem 4.9, and Remark 4.10 -/

/-- Verified instances of the doubly distributive polynomial conjectures: `KrasnerHyper`,
every discrete field `DiscreteHyper K`, and every tropical hyperfield `MaxTropHyper G` are doubly
distributive and satisfy `HyperPoly.HasMultiplicityBound`, while `KrasnerHyper` and
`DiscreteHyper K` also satisfy `HyperPoly.HasInheritance`. -/
theorem doublyDistributive_known_instances (K G : Type*) [Field K] [AddCommGroup G]
    [LinearOrder G] [IsOrderedAddMonoid G] :
    (CommKrasnerHyperring.IsDoublyDistributive KrasnerHyper ∧
        HyperPoly.HasMultiplicityBound KrasnerHyper ∧
        HyperPoly.HasInheritance KrasnerHyper) ∧
      (CommKrasnerHyperring.IsDoublyDistributive (DiscreteHyper K) ∧
        HyperPoly.HasMultiplicityBound (DiscreteHyper K) ∧
        HyperPoly.HasInheritance (DiscreteHyper K)) ∧
      (CommKrasnerHyperring.IsDoublyDistributive (MaxTropHyper G) ∧
        HyperPoly.HasMultiplicityBound (MaxTropHyper G)) :=
  ⟨⟨KrasnerHyper.isDoublyDistributive, krasnerHyper_hasMultiplicityBound,
      krasnerHyper_hasInheritance⟩,
    ⟨DiscreteHyper.isDoublyDistributive, DiscreteHyper.hasMultiplicityBound,
      DiscreteHyper.hasInheritance⟩,
    ⟨MaxTropHyper.isDoublyDistributive, maxTropHyper_hasMultiplicityBound⟩⟩

private lemma exists_fiber_root_list {H₁ H₂ : Type*} [DecidableEq H₁] (f : H₁ → H₂) (m : H₁ → ℕ)
    (b : H₂) (F : Finset {a : H₁ // f a = b}) :
    ∃ l : List H₁,
      l.length = ∑ a ∈ F, m a.1 ∧
      (∀ y ∈ l, f y = b) ∧
      (∀ x : H₁, (∀ hx : f x = b, (⟨x, hx⟩ : {u : H₁ // f u = b}) ∉ F) → l.count x = 0) ∧
      ∀ x : H₁, l.count x ≤ m x := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨[], by simp, by simp, fun _ _ ↦ rfl, fun _ ↦ Nat.zero_le _⟩
  | insert a s ha ih =>
    rcases ih with ⟨l₀, hlen₀, hfb₀, hzero₀, hle₀⟩
    refine ⟨List.replicate (m a.1) a.1 ++ l₀, ?_, ?_, fun x hx_not ↦ ?_, fun x ↦ ?_⟩
    · rw [List.length_append, List.length_replicate, hlen₀, Finset.sum_insert ha]
    · intro y hy
      rcases List.mem_append.mp hy with hyr | hyl
      · exact (List.eq_of_mem_replicate hyr) ▸ a.2
      · exact hfb₀ y hyl
    · have hxa : a.1 ≠ x := fun h ↦ hx_not (h ▸ a.2) (by subst h; exact Finset.mem_insert_self a s)
      have h0_s : l₀.count x = 0 :=
        hzero₀ x fun hx hs ↦ hx_not hx (Finset.mem_insert_of_mem hs)
      rw [List.count_append, List.count_replicate, h0_s]
      simp [hxa]
    · rw [List.count_append, List.count_replicate]
      by_cases hxa : a.1 = x
      · subst hxa
        have h0_s : l₀.count a.1 = 0 := hzero₀ a.1 fun hx hs ↦ ha (by convert hs)
        simp [h0_s]
      · simp [hxa, hle₀ x]

/-- Fiberwise root-multiplicity inequality for any hyperfield homomorphism `f : H₁ → H₂` whose
domain `H₁` satisfies `HyperPoly.HasMultiplicityBound` and `HyperPoly.HasInheritance`. -/
theorem fiber_rootMult_le_of_hasMultiplicityBound_of_hasInheritance
    {H₁ H₂ : Type*} [KrasnerHyperfield H₁] [KrasnerHyperfield H₂]
    (hbnd : HyperPoly.HasMultiplicityBound H₁) (hinh : HyperPoly.HasInheritance H₁)
    (f : HyperringHom H₁ H₂) (p : HyperPoly H₁) (b : H₂) :
    (∑' a : {a : H₁ // f a = b}, (p.rootMult a.1 : ℕ∞)) ≤ ((p.map f).rootMult b : ℕ∞) := by
  classical
  by_cases hp : p = 0
  · subst hp
    simp
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun F ↦ ?_
    rw [← Nat.cast_sum, Nat.cast_le]
    obtain ⟨l, hlen, hfb, _, hcount_le⟩ := exists_fiber_root_list f p.rootMult b F
    have hlen_le : l.length ≤ p.natDegree := by
      rw [hlen, ← Finset.sum_image (f := fun x : H₁ ↦ p.rootMult x)
        (g := Subtype.val) (fun _ _ _ _ h ↦ Subtype.ext h)]
      exact Nat.cast_le.mp <|
        (Nat.cast_sum (F.image Subtype.val) (fun x ↦ p.rootMult x)).trans_le <|
          (sum_le_tsum (F.image Subtype.val)).trans <|
            (HyperPoly.totalRootMult_def p).symm.trans_le
              (HyperPoly.hasMultiplicityBound_iff.mp hbnd p hp)
    obtain ⟨q, hq⟩ :=
      (HyperPoly.hasInheritanceAt_iff.mp (HyperPoly.hasInheritance_iff.mp hinh p hp))
        l hcount_le hlen_le
    have hmap := HyperPoly.map_mem_hmulLinearFactors f hq
    have hl_map : l.map f = List.replicate l.length b := by
      refine List.eq_replicate_iff.mpr ⟨List.length_map f, fun y hy ↦ ?_⟩
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hfb x hx
    rw [hl_map] at hmap
    have hp_map : p.map f ≠ 0 := mt (HyperPoly.map_eq_zero_iff f).mp hp
    rw [← hlen]
    exact HyperPoly.le_rootMult_of_mem_hmulLinearFactors_replicate hp_map hmap

/-- Fiberwise root-multiplicity equality for any hyperfield homomorphism `f : H₁ → H₂` when `H₁`
satisfies `HyperPoly.HasMultiplicityEquality` and `HyperPoly.HasInheritance` and `H₂` satisfies
`HyperPoly.HasMultiplicityBound`. -/
theorem fiber_rootMult_eq_of_hasMultiplicityEquality_and_hasInheritance
    {H₁ H₂ : Type*} [KrasnerHyperfield H₁] [KrasnerHyperfield H₂]
    (heq₁ : HyperPoly.HasMultiplicityEquality H₁) (hinh₁ : HyperPoly.HasInheritance H₁)
    (hbnd₂ : HyperPoly.HasMultiplicityBound H₂) (f : HyperringHom H₁ H₂) (p : HyperPoly H₁)
    (b : H₂) :
    ((p.map f).rootMult b : ℕ∞) = ∑' a : {a : H₁ // f a = b}, (p.rootMult a.1 : ℕ∞) := by
  by_cases hp : p = 0
  · subst hp
    simp
  · let s : H₂ → ℕ∞ := fun y ↦ ∑' a : {a : H₁ // f a = y}, (p.rootMult a.1 : ℕ∞)
    let t : H₂ → ℕ∞ := fun y ↦ ((p.map f).rootMult y : ℕ∞)
    have hle : ∀ y : H₂, s y ≤ t y :=
      fiber_rootMult_le_of_hasMultiplicityBound_of_hasInheritance heq₁.hasMultiplicityBound
        hinh₁ f p
    have hsum_s : (∑' y : H₂, s y) = (p.natDegree : ℕ∞) := by
      dsimp only [s]
      rw [← tsum_sigma' (fun x : Σ y : H₂, {a : H₁ // f a = y} ↦ (p.rootMult x.2.1 : ℕ∞))]
      change (∑' x : Σ y : H₂, {a : H₁ // f a = y},
        (p.rootMult ((Equiv.sigmaFiberEquiv f) x) : ℕ∞)) = (p.natDegree : ℕ∞)
      rw [tsum_comp_eq_tsum_of_equiv (Equiv.sigmaFiberEquiv f) (fun a ↦ (p.rootMult a : ℕ∞)),
        ← HyperPoly.totalRootMult_def,
        HyperPoly.hasMultiplicityEquality_iff.mp heq₁ p hp]
    have hp_map : p.map f ≠ 0 := mt (HyperPoly.map_eq_zero_iff f).mp hp
    have hsum_t : (∑' y : H₂, t y) ≤ (p.natDegree : ℕ∞) := by
      dsimp only [t]
      rw [← HyperPoly.totalRootMult_def, ← HyperPoly.natDegree_map f p]
      exact HyperPoly.hasMultiplicityBound_iff.mp hbnd₂ (p.map f) hp_map
    refine le_antisymm ?_ (hle b)
    by_contra hlt_not
    have hlt : s b < t b := lt_of_not_ge hlt_not
    have hsb_lt_top : s b < ⊤ := lt_of_lt_of_le hlt (le_of_lt (ENat.natCast_lt_top _))
    lift s b to ℕ using hsb_lt_top.ne_top with m hm
    have hm_lt : m < (p.map f).rootMult b := Nat.cast_lt.mp hlt
    have hm_succ : ((m + 1 : ℕ) : ℕ∞) ≤ t b := Nat.cast_le.mpr (Nat.succ_le_of_lt hm_lt)
    let S_ne : ℕ∞ := ∑' x : {x : H₂ // x ≠ b}, s x.1
    let T_ne : ℕ∞ := ∑' x : {x : H₂ // x ≠ b}, t x.1
    have hST_le : S_ne ≤ T_ne := tsum_le_tsum fun x ↦ hle x.1
    have hsplit_s : (m : ℕ∞) + S_ne = (p.natDegree : ℕ∞) := by
      rw [hm]
      exact (singleton_add_tsum_ne (f := s) (i := b)).trans hsum_s
    have hsplit_t : t b + T_ne ≤ (p.natDegree : ℕ∞) :=
      (singleton_add_tsum_ne (f := t) (i := b)).trans_le hsum_t
    have hdeg_succ : ((p.natDegree + 1 : ℕ) : ℕ∞) ≤ (p.natDegree : ℕ∞) := by
      calc ((p.natDegree + 1 : ℕ) : ℕ∞) = (p.natDegree : ℕ∞) + 1 := by push_cast; rfl
        _ = ((m : ℕ∞) + S_ne) + 1 := by rw [hsplit_s]
        _ = ((m + 1 : ℕ) : ℕ∞) + S_ne := by push_cast; ac_rfl
        _ ≤ t b + T_ne := add_le_add hm_succ hST_le
        _ ≤ (p.natDegree : ℕ∞) := hsplit_t
    have hbad : p.natDegree + 1 ≤ p.natDegree := Nat.cast_le.mp hdeg_succ
    omega

/-- Sufficient condition for a hyperfield homomorphism `f : H₁ → H₂` to be RAC: if `H₁` satisfies
`HyperPoly.HasMultiplicityEquality` and `HyperPoly.HasInheritance` and `H₂` satisfies
`HyperPoly.HasMultiplicityBound`, then `IsRelAlgClosed f`. -/
theorem isRelAlgClosed_of_hasMultiplicityEquality_and_hasInheritance
    {H₁ H₂ : Type*} [KrasnerHyperfield H₁] [KrasnerHyperfield H₂]
    (heq₁ : HyperPoly.HasMultiplicityEquality H₁) (hinh₁ : HyperPoly.HasInheritance H₁)
    (hbnd₂ : HyperPoly.HasMultiplicityBound H₂) (f : HyperringHom H₁ H₂) :
    IsRelAlgClosed f := by
  rw [isRelAlgClosed_iff]
  intro p hp b hb
  have hp_map : p.map f ≠ 0 := mt (HyperPoly.map_eq_zero_iff f).mp hp
  have hpos : 0 < (p.map f).rootMult b := (HyperPoly.rootMult_pos_iff hp_map).mpr hb
  have htsum_ne : (∑' a : {a : H₁ // f a = b}, (p.rootMult a.1 : ℕ∞)) ≠ 0 := by
    rw [← fiber_rootMult_eq_of_hasMultiplicityEquality_and_hasInheritance heq₁ hinh₁ hbnd₂ f p b]
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have hex : ∃ a : {a : H₁ // f a = b}, (p.rootMult a.1 : ℕ∞) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact htsum_ne (tsum_eq_zero_iff.mpr hall)
  rcases hex with ⟨⟨a, hab⟩, ha_ne⟩
  have ha_pos : 0 < p.rootMult a := Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp ha_ne)
  exact ⟨a, (HyperPoly.rootMult_pos_iff hp).mp ha_pos, hab⟩

/-- Over the divisible value group `ℝ`, the complex Hahn series field `HahnSeries ℝ ℂ` is
algebraically closed. -/
theorem isAlgClosed_hahnSeries_real_complex : IsAlgClosed (HahnSeries ℝ ℂ) :=
  HahnSeries.isAlgClosed_hahnSeries_iff.mpr
    ⟨(HahnSeries.isAlgClosed_hahnSeries_iff.mp HahnSeries.isAlgClosed_hahnSeries_rat_complex).1,
      ⟨AddGroup.divisibleByNatOfDivisibleByInt ℝ⟩⟩

/-- The tropicalization homomorphism `(HahnSeries.addVal ℝ ℂ).toMaxTropHyperHom` from
`HahnSeries ℝ ℂ` onto `MaxTropHyper ℝ` is surjective. -/
theorem surjective_hahnSeries_toMaxTropHyperHom :
    Function.Surjective (HahnSeries.addVal ℝ ℂ).toMaxTropHyperHom := by
  rw [AddValuation.toMaxTropHyperHom_surjective_iff]
  intro w
  cases w with
  | top => exact ⟨0, AddValuation.map_zero _⟩
  | coe r =>
    let x : HahnSeries ℝ ℂ := HahnSeries.single r (1 : ℂ)
    have hx : x ≠ 0 := by simp [x]
    refine ⟨x, ?_⟩
    rw [HahnSeries.addVal_apply_of_ne hx, HahnSeries.order_single one_ne_zero]

/-- Concrete joint instantiation of `isRelAlgClosed_of_hasMultiplicityEquality_and_hasInheritance`
on the canonical real-valued tropicalization `HahnSeries ℝ ℂ → MaxTropHyper ℝ` (and on
`KrasnerHyper`). -/
theorem hahnSeries_toMaxTropHyperHom_rac_and_fiber_eq :
    let _ : IsAlgClosed (HahnSeries ℝ ℂ) := isAlgClosed_hahnSeries_real_complex
    let f := (HahnSeries.addVal ℝ ℂ).toMaxTropHyperHom
    HyperPoly.HasMultiplicityEquality (DiscreteHyper (HahnSeries ℝ ℂ)) ∧
      HyperPoly.HasInheritance (DiscreteHyper (HahnSeries ℝ ℂ)) ∧
      HyperPoly.HasMultiplicityBound (MaxTropHyper ℝ) ∧
      Function.Surjective f ∧
      IsRelAlgClosed f ∧
      (∀ p : HyperPoly (DiscreteHyper (HahnSeries ℝ ℂ)), ∀ b : MaxTropHyper ℝ,
        ((p.map f).rootMult b : ℕ∞) =
          ∑' a : {a : DiscreteHyper (HahnSeries ℝ ℂ) // f a = b}, (p.rootMult a.1 : ℕ∞)) ∧
      IsRelAlgClosed (KrasnerHyper.ofHyperfield KrasnerHyper) := by
  let _ : IsAlgClosed (HahnSeries ℝ ℂ) := isAlgClosed_hahnSeries_real_complex
  let f := (HahnSeries.addVal ℝ ℂ).toMaxTropHyperHom
  have heq : HyperPoly.HasMultiplicityEquality (DiscreteHyper (HahnSeries ℝ ℂ)) :=
    DiscreteHyper.hasMultiplicityEquality
  have hinh : HyperPoly.HasInheritance (DiscreteHyper (HahnSeries ℝ ℂ)) :=
    DiscreteHyper.hasInheritance
  have hbnd : HyperPoly.HasMultiplicityBound (MaxTropHyper ℝ) := maxTropHyper_hasMultiplicityBound
  exact ⟨heq, hinh, hbnd, surjective_hahnSeries_toMaxTropHyperHom,
    isRelAlgClosed_of_hasMultiplicityEquality_and_hasInheritance heq hinh hbnd f,
    fiber_rootMult_eq_of_hasMultiplicityEquality_and_hasInheritance heq hinh hbnd f,
    isRelAlgClosed_of_hasMultiplicityEquality_and_hasInheritance
      krasnerHyper_hasMultiplicityEquality krasnerHyper_hasInheritance
      krasnerHyper_hasMultiplicityBound (KrasnerHyper.ofHyperfield KrasnerHyper)⟩

/-! ### Section 3: Example 4.10 (`TropComplex` Violates the Multiplicity Bound) -/

/-- Over `TropComplex`, the degree-`2` polynomial `p = X² ⊞ X ⊞ 1` has three pairwise distinct
roots `-1`, `⟨Complex.I⟩`, and `⟨-Complex.I⟩`, so `3 ≤ p.totalRootMult`. -/
theorem tropComplex_quadratic_three_roots :
    let p : HyperPoly TropComplex := HyperPoly.ofFin ![1, 1, 1]
    p.natDegree = 2 ∧
      (-1 : TropComplex) ∈ p.variety ∧
      (⟨Complex.I⟩ : TropComplex) ∈ p.variety ∧
      (⟨-Complex.I⟩ : TropComplex) ∈ p.variety ∧
      (-1 : TropComplex) ≠ ⟨Complex.I⟩ ∧
      (-1 : TropComplex) ≠ ⟨-Complex.I⟩ ∧
      (⟨Complex.I⟩ : TropComplex) ≠ ⟨-Complex.I⟩ ∧
      (3 : ℕ∞) ≤ p.totalRootMult := by
  classical
  let p : HyperPoly TropComplex := HyperPoly.ofFin ![1, 1, 1]
  have hp_ne : p ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun r ↦ r.coeff 0) h
    simp [p] at h0
  have hp_deg : p.natDegree = 2 := le_antisymm (natDegree_ofFin_le _)
    (HyperPoly.le_natDegree_of_ne_zero (by simp [p]))
  have hr_neg1 : (-1 : TropComplex) ∈ p.variety := by
    rw [HyperPoly.mem_variety_iff, eval_ofFin_three, one_mul, neg_one_sq, one_mul,
      mem_haddLeft_iff]
    refine ⟨-1, TropComplex.left_mem_hadd_of_norm_eq ?_, Polygroup.zero_mem_hadd_neg 1⟩
    simp
  have hr_i : (⟨Complex.I⟩ : TropComplex) ∈ p.variety := by
    have hsq : (⟨Complex.I⟩ : TropComplex) ^ 2 = -1 := by
      ext
      simp [TropComplex.val_pow]
    rw [HyperPoly.mem_variety_iff, eval_ofFin_three, one_mul, hsq, one_mul, mem_haddLeft_iff]
    refine ⟨-1, TropComplex.right_mem_hadd_of_norm_eq ?_, Polygroup.zero_mem_hadd_neg 1⟩
    simp
  have hr_negi : (⟨-Complex.I⟩ : TropComplex) ∈ p.variety := by
    have hsq : (⟨-Complex.I⟩ : TropComplex) ^ 2 = -1 := by
      ext
      simp [TropComplex.val_pow]
    rw [HyperPoly.mem_variety_iff, eval_ofFin_three, one_mul, hsq, one_mul, mem_haddLeft_iff]
    refine ⟨-1, TropComplex.right_mem_hadd_of_norm_eq ?_, Polygroup.zero_mem_hadd_neg 1⟩
    simp
  have hne1 : (-1 : TropComplex) ≠ ⟨Complex.I⟩ := fun h ↦ by
    have him := congrArg (fun z : TropComplex ↦ z.val.im) h
    simp at him
  have hne2 : (-1 : TropComplex) ≠ ⟨-Complex.I⟩ := fun h ↦ by
    have him := congrArg (fun z : TropComplex ↦ z.val.im) h
    simp at him
  have hne3 : (⟨Complex.I⟩ : TropComplex) ≠ ⟨-Complex.I⟩ := fun h ↦ by
    have him := congrArg (fun z : TropComplex ↦ z.val.im) h
    norm_num at him
  let S : Finset TropComplex :=
    insert (-1 : TropComplex) (insert (⟨Complex.I⟩ : TropComplex) {⟨-Complex.I⟩})
  have hS_card : S.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne3]
    · simp [hne1, hne2]
  have h3_le : (3 : ℕ∞) ≤ p.totalRootMult := by
    rw [HyperPoly.totalRootMult_def]
    calc (3 : ℕ∞) = ∑ _a ∈ S, (1 : ℕ∞) := by simp [hS_card]
      _ ≤ ∑ a ∈ S, (p.rootMult a : ℕ∞) := Finset.sum_le_sum fun a ha ↦ by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact Nat.cast_le.mpr ((HyperPoly.rootMult_pos_iff hp_ne).mpr hr_neg1)
        · exact Nat.cast_le.mpr ((HyperPoly.rootMult_pos_iff hp_ne).mpr hr_i)
        · exact Nat.cast_le.mpr ((HyperPoly.rootMult_pos_iff hp_ne).mpr hr_negi)
      _ ≤ ∑' a : TropComplex, (p.rootMult a : ℕ∞) := sum_le_tsum S
  exact ⟨hp_deg, hr_neg1, hr_i, hr_negi, hne1, hne2, hne3, h3_le⟩

/-- The tropical complex hyperfield `TropComplex` (`𝕋ℂ`) does not satisfy the multiplicity bound
`HyperPoly.HasMultiplicityBound`. -/
theorem not_hasMultiplicityBound_tropComplex : ¬ HyperPoly.HasMultiplicityBound TropComplex := by
  intro hbnd
  let p : HyperPoly TropComplex := HyperPoly.ofFin ![1, 1, 1]
  have hp_ne : p ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun r ↦ r.coeff 0) h
    simp [p] at h0
  obtain ⟨hp_deg, -, -, -, -, -, -, h3_le⟩ := tropComplex_quadratic_three_roots
  have hle_deg := HyperPoly.hasMultiplicityBound_iff.mp hbnd p hp_ne
  rw [hp_deg] at hle_deg
  have h32 : (3 : ℕ) ≤ 2 := Nat.cast_le.mp (h3_le.trans hle_deg)
  omega

end Papers.arxiv_2108_01524
