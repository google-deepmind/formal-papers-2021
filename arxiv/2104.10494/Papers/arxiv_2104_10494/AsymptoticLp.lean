module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoël Perreau, "On the embeddability of
   countably branching bundle graphs into dual spaces", arXiv:2104.10494,
   https://arxiv.org/abs/2104.10494. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10494.Defs

import PaperLib.Analysis.BanachLocalTheory.LpBlockNondistortability
import Papers.arxiv_2104_10494.AsymptoticTrees
import Papers.arxiv_2104_10494.SubspaceApprox

/-!
# Section 1, Lemma 1.4: Constant Optimization for `ℓ_p^n` (`arXiv:2104.10494v1`)

Formalizes Lemma 1.4 (and its weak counterpart) from Yoël Perreau, *On the embeddability of
countably branching bundle graphs into dual spaces* (`arXiv:2104.10494v1`): if `ℓ_p^n` belongs to
the `n`-th weak$^*$ asymptotic structure of `StrongDual ℝ X` (for separable `X`) or to the `n`-th
weak asymptotic structure of `X` (for `X` with separable dual) up to a uniform constant `C ≥ 1`
for all `n ≥ 1`, then `ℓ_p^n` belongs to the exact (`C = 1`) asymptotic structure for all `n ≥ 1`.

The proof follows the two-step strategy of the paper:
1. **Ramsey stabilization**: a nested tree-Ramsey extraction on finite nets of the unit sphere of
   `ℓ_p^n` stabilizes a norm `ν` on `ℝ^n` that is `2C`-equivalent to `ℓ_p^n` and belongs to the
   exact `n`-th asymptotic structure.
2. **Block-basis game reduction**: applying finite nondistortability of `c₀` (Theorem 1.2) or
   `ℓ_p` (Theorem 1.3, using `NormedSpace.exists_ellOne_blockBasis` for `p = 1` and
   `NormedSpace.exists_lp_blockBasis` for `1 < p < ∞`, all proved under standard Lean axioms in
   `PaperLib`) produces a nearly isometric normalized block basis, whose support blocks are
   realized by advancing the `n`-step asymptotic game repeatedly inside each chosen
   finite-codimensional subspace.

## Main declarations

- `Papers.arxiv_2104_10494.inWeakStarAsymptoticStructureExact_lp_of_bounded`: weak$^*$ Lemma 1.4
  for `1 ≤ p ≤ ∞` and separable `X`.
- `Papers.arxiv_2104_10494.inWeakAsymptoticStructureExact_lp_of_bounded`: weak counterpart of
  Lemma 1.4 for `1 ≤ p ≤ ∞` and separable `StrongDual ℝ X`.

## Source correspondence

* `cbbg_in_dual_spaces.tex`:
  - Section 1.3 (`L238–255`): Lemma 1.4 (`inWeakStarAsymptoticStructureExact_lp_of_bounded` and
    weak counterpart `inWeakAsymptoticStructureExact_lp_of_bounded`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2104_10494

open NormedSpace

section Helpers

private def pullbackUnrootedTree {n : ℕ} {T : Set (CountableTreeSeq n)}
    (φ : FullSubtreeEmb n T) {E : Type*} (x : NonRootTreeSeq n → E) :
    NonRootTreeSeq n → E :=
  fun s ↦ x ⟨φ.toFun s.1, fun h ↦ s.2 (φ.injective (h.trans φ.map_root.symm))⟩

private theorem pullbackUnrootedTree_branch {n : ℕ} {T : Set (CountableTreeSeq n)}
    (φ : FullSubtreeEmb n T) {E : Type*} (x : NonRootTreeSeq n → E)
    (s : CountableTreeSeq n) (hs : s.1.length = n) (i : Fin n) :
    pullbackUnrootedTree φ x ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩ =
      x ⟨truncTreeSeq (φ.toFun s) (i.1 + 1),
        truncTreeSeq_succ_ne_root (by rw [φ.length_eq]; omega)⟩ := by
  dsimp only [pullbackUnrootedTree]
  exact congrArg x (Subtype.ext (φ.map_trunc s (i.1 + 1)))

private theorem game_congr {n : ℕ} {E : Type*}
    (G : (k : ℕ) → k ≤ n → (Fin (n - k) → E) → Prop)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) (h₁ : k₁ ≤ n) (h₂ : k₂ ≤ n)
    {acc₁ : Fin (n - k₁) → E} {acc₂ : Fin (n - k₂) → E}
    (hacc : ∀ i : Fin (n - k₁), acc₁ i = acc₂ ⟨i.1, by omega⟩) :
    G k₁ h₁ acc₁ → G k₂ h₂ acc₂ := by
  subst hk
  have hfun : acc₁ = acc₂ := funext fun i ↦ hacc i
  subst hfun
  exact id

private theorem norm_lpBasis (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} (i : Fin n) :
    ‖lpBasis p n i‖ = 1 := by
  rw [lpBasis_apply, PiLp.toLp_single, PiLp.norm_single]
  simp

private theorem norm_apply_le_lp (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    |a i| ≤ ‖WithLp.toLp p a‖ := by
  have h := PiLp.norm_apply_le (WithLp.toLp p a) i
  simpa only [WithLp.ofLp_toLp, Real.norm_eq_abs] using h

private theorem areEquivTuples_symmetric_bounds {n : ℕ} {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {K : ℝ} {x : Fin n → E} {e : Fin n → F} (hn : 1 ≤ n)
    (hx : ∀ i, ‖x i‖ = 1) (he : ∀ i, ‖e i‖ = 1) (hEq : AreEquivTuples K x e) :
    ∀ a : Fin n → ℝ,
      K⁻¹ * ‖∑ i : Fin n, a i • e i‖ ≤ ‖∑ i : Fin n, a i • x i‖ ∧
        ‖∑ i : Fin n, a i • x i‖ ≤ K * ‖∑ i : Fin n, a i • e i‖ := by
  obtain ⟨A, B, hA, hB, hAB, hbounds⟩ := areEquivTuples_iff.mp hEq
  let i₀ : Fin n := ⟨0, by omega⟩
  have hb0 := hbounds (Pi.single i₀ 1)
  have hsum_x : ∑ i : Fin n, (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) i • x i = x i₀ := by
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro b _ hb'; simp [Pi.single_eq_of_ne hb']
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hsum_e : ∑ i : Fin n, (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) i • e i = e i₀ := by
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro b _ hb'; simp [Pi.single_eq_of_ne hb']
    · intro h; exact absurd (Finset.mem_univ i₀) h
  rw [hsum_x, hsum_e, hx i₀, he i₀, mul_one, mul_one] at hb0
  have hB1 : 1 ≤ B := hb0.2
  have hA1 : 1 ≤ A := (inv_le_one_iff₀.mp hb0.1).resolve_left (not_le_of_gt hA)
  have hAK : A ≤ K := by nlinarith
  have hBK : B ≤ K := by nlinarith
  have hK_pos : 0 < K := lt_of_lt_of_le hA hAK
  intro a
  refine ⟨?_, ?_⟩
  · calc K⁻¹ * ‖∑ i : Fin n, a i • e i‖
        ≤ A⁻¹ * ‖∑ i : Fin n, a i • e i‖ :=
          mul_le_mul_of_nonneg_right ((inv_le_inv₀ hK_pos hA).mpr hAK) (norm_nonneg _)
      _ ≤ ‖∑ i : Fin n, a i • x i‖ := (hbounds a).1
  · calc ‖∑ i : Fin n, a i • x i‖
        ≤ B * ‖∑ i : Fin n, a i • e i‖ := (hbounds a).2
      _ ≤ K * ‖∑ i : Fin n, a i • e i‖ :=
          mul_le_mul_of_nonneg_right hBK (norm_nonneg _)

/-- Bundled norm on `Fin n → ℝ` used to construct the stabilized finite-dimensional model space. -/
private structure FinNorm (n : ℕ) where
  toFun : (Fin n → ℝ) → ℝ
  nonneg : ∀ a, 0 ≤ toFun a
  smul : ∀ (r : ℝ) (a : Fin n → ℝ), toFun (r • a) = |r| * toFun a
  triangle : ∀ a b, toFun (a + b) ≤ toFun a + toFun b
  eq_zero : ∀ a, toFun a = 0 ↔ a = 0

private structure FinNormSpace {n : ℕ} (_ν : FinNorm n) where
  val : Fin n → ℝ

private theorem FinNormSpace.ext {n : ℕ} {ν : FinNorm n} {a b : FinNormSpace ν}
    (h : a.val = b.val) : a = b := by
  cases a; cases b; exact congrArg FinNormSpace.mk h

private local instance instFinNormSpaceAddCommGroup {n : ℕ} {ν : FinNorm n} :
    AddCommGroup (FinNormSpace ν) where
  add a b := ⟨a.val + b.val⟩
  add_assoc a b c := FinNormSpace.ext (add_assoc a.val b.val c.val)
  zero := ⟨0⟩
  zero_add a := FinNormSpace.ext (zero_add a.val)
  add_zero a := FinNormSpace.ext (add_zero a.val)
  nsmul k a := ⟨k • a.val⟩
  nsmul_zero a := FinNormSpace.ext (zero_nsmul a.val)
  nsmul_succ k a := FinNormSpace.ext (succ_nsmul a.val k)
  neg a := ⟨-a.val⟩
  zsmul k a := ⟨k • a.val⟩
  zsmul_zero' a := FinNormSpace.ext (zero_zsmul a.val)
  zsmul_succ' k a := FinNormSpace.ext (by
    change (((k : ℤ) + 1) • a.val) = (k : ℤ) • a.val + a.val
    rw [add_smul, one_smul])
  zsmul_neg' k a := FinNormSpace.ext (by
    ext i
    change (Int.negSucc k : ℤ) • a.val i = -(((k + 1 : ℕ) : ℤ) • a.val i)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel a := FinNormSpace.ext (neg_add_cancel a.val)
  add_comm a b := FinNormSpace.ext (add_comm a.val b.val)

private local instance instFinNormSpaceModule {n : ℕ} {ν : FinNorm n} :
    Module ℝ (FinNormSpace ν) where
  smul r a := ⟨r • a.val⟩
  one_smul a := FinNormSpace.ext (one_smul ℝ a.val)
  mul_smul r s a := FinNormSpace.ext (mul_smul r s a.val)
  smul_zero r := FinNormSpace.ext (smul_zero r)
  smul_add r a b := FinNormSpace.ext (smul_add r a.val b.val)
  add_smul r s a := FinNormSpace.ext (add_smul r s a.val)
  zero_smul a := FinNormSpace.ext (zero_smul ℝ a.val)

private local instance instFinNormSpaceNorm {n : ℕ} {ν : FinNorm n} :
    Norm (FinNormSpace ν) := ⟨fun a ↦ ν.toFun a.val⟩

private theorem finNormSpaceCore {n : ℕ} (ν : FinNorm n) :
    NormedSpace.Core ℝ (FinNormSpace ν) where
  norm_nonneg a := ν.nonneg a.val
  norm_smul r a := by
    change ν.toFun (r • a.val) = ‖r‖ * ν.toFun a.val
    rw [ν.smul, Real.norm_eq_abs]
  norm_triangle a b := ν.triangle a.val b.val
  norm_eq_zero_iff a := by
    change ν.toFun a.val = 0 ↔ a = ⟨0⟩
    rw [ν.eq_zero]
    exact ⟨fun h ↦ FinNormSpace.ext h, fun h ↦ congrArg FinNormSpace.val h⟩

private local instance instFinNormSpaceNormedAddCommGroup {n : ℕ} {ν : FinNorm n} :
    NormedAddCommGroup (FinNormSpace ν) :=
  NormedAddCommGroup.ofCore (finNormSpaceCore ν)

private local instance instFinNormSpaceNormedSpace {n : ℕ} {ν : FinNorm n} :
    NormedSpace ℝ (FinNormSpace ν) :=
  NormedSpace.ofCore (finNormSpaceCore ν)

private theorem finNormSpace_smul_val {n : ℕ} {ν : FinNorm n} (r : ℝ) (a : FinNormSpace ν) :
    (r • a).val = r • a.val := rfl

private theorem finNormSpace_sum_val {n : ℕ} {ν : FinNorm n} {ι : Type*} (s : Finset ι)
    (f : ι → FinNormSpace ν) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a).val + ·) ih

private def finNormBasis {n : ℕ} (ν : FinNorm n) : Fin n → FinNormSpace ν :=
  fun i ↦ ⟨Pi.single i (1 : ℝ)⟩

private theorem finNormBasis_sum {n : ℕ} (ν : FinNorm n) (a : Fin n → ℝ) :
    (∑ i : Fin n, a i • finNormBasis ν i) = ⟨a⟩ := by
  apply FinNormSpace.ext
  rw [finNormSpace_sum_val]
  ext j
  simp [finNormBasis, finNormSpace_smul_val, Finset.sum_apply, Pi.single_apply]

private theorem norm_sum_finNormBasis {n : ℕ} (ν : FinNorm n) (a : Fin n → ℝ) :
    ‖∑ i : Fin n, a i • finNormBasis ν i‖ = ν.toFun a := by
  rw [finNormBasis_sum]
  rfl

private theorem linearIndependent_finNormBasis {n : ℕ} (ν : FinNorm n) :
    LinearIndependent ℝ (finNormBasis ν) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  rw [finNormBasis_sum] at ha
  exact congrFun (congrArg FinNormSpace.val ha) i

private theorem floor_eq_imp_abs_sub_le {K r₁ r₂ : ℝ} (hK : 0 < K) (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂)
    (hfl : Nat.floor (K * r₁) = Nat.floor (K * r₂)) :
    |r₁ - r₂| ≤ 1 / K := by
  have hlo1 : (Nat.floor (K * r₁) : ℝ) ≤ K * r₁ := Nat.floor_le (mul_nonneg hK.le h₁)
  have hhi1 : K * r₁ < (Nat.floor (K * r₁) : ℝ) + 1 := Nat.lt_floor_add_one (K * r₁)
  have hlo2 : (Nat.floor (K * r₁) : ℝ) ≤ K * r₂ := by
    rw [hfl]; exact Nat.floor_le (mul_nonneg hK.le h₂)
  have hhi2 : K * r₂ < (Nat.floor (K * r₁) : ℝ) + 1 := by
    rw [hfl]; exact Nat.lt_floor_add_one (K * r₂)
  have habs : |K * r₁ - K * r₂| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hmul : K * |r₁ - r₂| ≤ 1 := by
    rw [← abs_of_pos hK, ← abs_mul, mul_sub]
    exact habs
  exact (le_div_iff₀ hK).mpr (by linarith)

/-- Step 1 (Ramsey stabilization): given a normalized tree in `E` whose branches are all
`K`-equivalent to `lpBasis p n` (`n ≥ 1`, `K ≥ 1`) and a pullback-closed tree predicate `P`,
extracts a stabilized norm `ν : FinNorm n` that is `K`-equivalent to `lpBasis p n`, has unit
basis vectors, and admits normalized `P`-trees whose branches are `(1 + ε)`-equivalent to
`finNormBasis ν` for every `ε > 0`. -/
private theorem stabilize_tree_lp {n : ℕ} (hn : 1 ≤ n) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : (NonRootTreeSeq n → E) → Prop}
    (hP_pull : ∀ x {T : Set (CountableTreeSeq n)} (φ : FullSubtreeEmb n T),
      P x → P (pullbackUnrootedTree φ x))
    {K : ℝ} (hK : 1 ≤ K) (x₀ : NonRootTreeSeq n → E)
    (hx₀_P : P x₀) (hx₀_norm : ∀ s, ‖x₀ s‖ = 1)
    (hx₀_branch : ∀ (s : CountableTreeSeq n) (hs : s.1.length = n),
      AreEquivTuples K
        (fun i : Fin n ↦ x₀ ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩)
        (lpBasis p n)) :
    ∃ ν : FinNorm n,
      (∀ a : Fin n → ℝ,
        K⁻¹ * ‖WithLp.toLp p a‖ ≤ ν.toFun a ∧ ν.toFun a ≤ K * ‖WithLp.toLp p a‖) ∧
      (∀ i : Fin n, ν.toFun (Pi.single i 1) = 1) ∧
      (∀ ε : ℝ, 0 < ε → ∃ x : NonRootTreeSeq n → E,
        P x ∧ (∀ s, ‖x s‖ = 1) ∧
        ∀ (s : CountableTreeSeq n) (hs : s.1.length = n),
          AreEquivTuples (1 + ε)
            (fun i : Fin n ↦ x ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩)
            (finNormBasis ν)) := by
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hcomp : IsCompact (Metric.sphere (0 : WithLp p (Fin n → ℝ)) 1) := isCompact_sphere 0 1
  have hnet_ex : ∀ j : ℕ, ∃ F : Set (WithLp p (Fin n → ℝ)),
      F ⊆ Metric.sphere (0 : WithLp p (Fin n → ℝ)) 1 ∧ F.Finite ∧
      Metric.sphere (0 : WithLp p (Fin n → ℝ)) 1 ⊆
        ⋃ b ∈ F, Metric.ball b (1 / ((j : ℝ) + 1)) := fun j ↦
    Metric.finite_approx_of_totallyBounded hcomp.totallyBounded (1 / ((j : ℝ) + 1)) (by positivity)
  choose F hF_sub hF_fin hF_cov using hnet_ex
  let GoodTree : Type _ :=
    {x : NonRootTreeSeq n → E //
      P x ∧ (∀ s, ‖x s‖ = 1) ∧
      ∀ (s : CountableTreeSeq n) (hs : s.1.length = n),
        AreEquivTuples K
          (fun i : Fin n ↦ x ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩)
          (lpBasis p n)}
  have hstep : ∀ (j : ℕ) (g : GoodTree),
      ∃ (T : Set (CountableTreeSeq n)) (_ : IsFullSubtree T) (φ : FullSubtreeEmb n T),
        ∀ (s₁ s₂ : CountableTreeSeq n) (h₁ : s₁.1.length = n) (h₂ : s₂.1.length = n)
          (b : WithLp p (Fin n → ℝ)), b ∈ F j →
          |‖∑ i : Fin n, b.ofLp i •
              pullbackUnrootedTree φ g.1 ⟨truncTreeSeq s₁ (i.1 + 1),
                truncTreeSeq_succ_ne_root (by omega)⟩‖ -
            ‖∑ i : Fin n, b.ofLp i •
              pullbackUnrootedTree φ g.1 ⟨truncTreeSeq s₂ (i.1 + 1),
                truncTreeSeq_succ_ne_root (by omega)⟩‖| ≤ 1 / ((j : ℝ) + 1) := by
    intro j g
    let R : ℝ := (j : ℝ) + 1
    have hR : 0 < R := by positivity
    let M : ℕ := Nat.ceil (K * R) + 1
    have : Finite (F j) := (hF_fin j).to_subtype
    let col : {s : CountableTreeSeq n // s.1.length = n} → (F j → Fin M) := fun s b ↦
      let val : ℝ := ‖∑ i : Fin n, b.1.ofLp i •
        g.1 ⟨truncTreeSeq s.1 (i.1 + 1), truncTreeSeq_succ_ne_root (by have := s.2; omega)⟩‖
      ⟨min (M - 1) (Nat.floor (R * val)), by omega⟩
    obtain ⟨T, hT, φ, c₀, hc₀⟩ := exists_fullSubtreeEmb_monochromatic col
    refine ⟨T, hT, φ, fun s₁ s₂ h₁ h₂ b hb ↦ ?_⟩
    have hb_norm : ‖b‖ = 1 := mem_sphere_zero_iff_norm.mp (hF_sub j hb)
    have hle_M : ∀ (s : CountableTreeSeq n) (hs : s.1.length = n),
        Nat.floor (R * ‖∑ i : Fin n, b.ofLp i •
          g.1 ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩‖) ≤ M - 1 := by
      intro s hs
      have hsym := areEquivTuples_symmetric_bounds hn (fun i ↦ g.2.2.1 _)
        (norm_lpBasis p) (g.2.2.2 s hs) b.ofLp
      have hv_le : ‖∑ i : Fin n, b.ofLp i •
          g.1 ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩‖ ≤ K := by
        simpa only [sum_smul_lpBasis, WithLp.toLp_ofLp, hb_norm, mul_one] using hsym.2
      have hfloor_le : (Nat.floor (R * ‖∑ i : Fin n, b.ofLp i •
          g.1 ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩‖) : ℝ) ≤
          (Nat.ceil (K * R) : ℝ) := by
        calc (Nat.floor _ : ℝ)
            ≤ R * ‖∑ i : Fin n, b.ofLp i •
                g.1 ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩‖ :=
              Nat.floor_le (mul_nonneg hR.le (norm_nonneg _))
          _ ≤ R * K := mul_le_mul_of_nonneg_left hv_le hR.le
          _ = K * R := mul_comm R K
          _ ≤ (Nat.ceil (K * R) : ℝ) := Nat.le_ceil _
      have hnat : Nat.floor (R * ‖∑ i : Fin n, b.ofLp i •
          g.1 ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩‖) ≤
          Nat.ceil (K * R) := Nat.cast_le.mp hfloor_le
      omega
    have heq_fin : (col ⟨φ.toFun s₁, by rw [φ.length_eq]; exact h₁⟩ ⟨b, hb⟩).1 =
        (col ⟨φ.toFun s₂, by rw [φ.length_eq]; exact h₂⟩ ⟨b, hb⟩).1 :=
      congrArg Fin.val (by rw [hc₀ s₁ h₁, hc₀ s₂ h₂])
    have hfl : Nat.floor (R * ‖∑ i : Fin n, b.ofLp i •
          g.1 ⟨truncTreeSeq (φ.toFun s₁) (i.1 + 1),
            truncTreeSeq_succ_ne_root (by rw [φ.length_eq]; omega)⟩‖) =
        Nat.floor (R * ‖∑ i : Fin n, b.ofLp i •
          g.1 ⟨truncTreeSeq (φ.toFun s₂) (i.1 + 1),
            truncTreeSeq_succ_ne_root (by rw [φ.length_eq]; omega)⟩‖) := by
      dsimp only [col] at heq_fin
      rw [min_eq_right (hle_M (φ.toFun s₁) (by rw [φ.length_eq]; exact h₁)),
        min_eq_right (hle_M (φ.toFun s₂) (by rw [φ.length_eq]; exact h₂))] at heq_fin
      exact heq_fin
    have hbr₁ : (∑ i : Fin n, b.ofLp i • pullbackUnrootedTree φ g.1
        ⟨truncTreeSeq s₁ (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩) =
        ∑ i : Fin n, b.ofLp i • g.1 ⟨truncTreeSeq (φ.toFun s₁) (i.1 + 1),
          truncTreeSeq_succ_ne_root (by rw [φ.length_eq]; omega)⟩ :=
      Finset.sum_congr rfl fun i _ ↦ by rw [pullbackUnrootedTree_branch φ g.1 s₁ h₁ i]
    have hbr₂ : (∑ i : Fin n, b.ofLp i • pullbackUnrootedTree φ g.1
        ⟨truncTreeSeq s₂ (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩) =
        ∑ i : Fin n, b.ofLp i • g.1 ⟨truncTreeSeq (φ.toFun s₂) (i.1 + 1),
          truncTreeSeq_succ_ne_root (by rw [φ.length_eq]; omega)⟩ :=
      Finset.sum_congr rfl fun i _ ↦ by rw [pullbackUnrootedTree_branch φ g.1 s₂ h₂ i]
    rw [hbr₁, hbr₂]
    exact floor_eq_imp_abs_sub_le hR (norm_nonneg _) (norm_nonneg _) hfl
  let nextGood : (j : ℕ) → GoodTree → GoodTree := fun j g ↦
    let h := hstep j g
    let φ := h.choose_spec.choose_spec.choose
    ⟨pullbackUnrootedTree φ g.1,
      hP_pull g.1 φ g.2.1,
      fun s ↦ g.2.2.1 _,
      fun s hs ↦ by
        have hbr := g.2.2.2 (φ.toFun s) (by rw [φ.length_eq]; exact hs)
        refine areEquivTuples_iff.mpr ?_
        obtain ⟨A, B, hA, hB, hAB, hbd⟩ := areEquivTuples_iff.mp hbr
        refine ⟨A, B, hA, hB, hAB, fun a ↦ ?_⟩
        have hsum : (∑ i : Fin n, a i • pullbackUnrootedTree φ g.1
            ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩) =
            ∑ i : Fin n, a i • g.1 ⟨truncTreeSeq (φ.toFun s) (i.1 + 1),
              truncTreeSeq_succ_ne_root (by rw [φ.length_eq]; omega)⟩ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [pullbackUnrootedTree_branch φ g.1 s hs i]
        rw [hsum]
        exact hbd a⟩
  let seq : ℕ → GoodTree := Nat.rec ⟨x₀, hx₀_P, hx₀_norm, hx₀_branch⟩ nextGood
  have hosc : ∀ (j : ℕ) (s₁ s₂ : CountableTreeSeq n) (h₁ : s₁.1.length = n)
      (h₂ : s₂.1.length = n) (b : WithLp p (Fin n → ℝ)), b ∈ F j →
      |‖∑ i : Fin n, b.ofLp i • (seq (j + 1)).1
          ⟨truncTreeSeq s₁ (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩‖ -
        ‖∑ i : Fin n, b.ofLp i • (seq (j + 1)).1
          ⟨truncTreeSeq s₂ (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩‖| ≤
        1 / ((j : ℝ) + 1) := fun j ↦ (hstep j (seq j)).choose_spec.choose_spec.choose_spec
  have hmem_branch : ∀ {j k : ℕ}, j ≤ k → ∀ (s : CountableTreeSeq n) (_hs : s.1.length = n),
      ∃ (s' : CountableTreeSeq n) (hs' : s'.1.length = n),
        ∀ i : Fin n,
          (seq k).1 ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩ =
            (seq j).1 ⟨truncTreeSeq s' (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩ := by
    intro j k hjk
    induction k with
    | zero =>
      have hj0 : j = 0 := by omega
      subst hj0
      intro s hs
      exact ⟨s, hs, fun _ ↦ rfl⟩
    | succ k ih =>
      by_cases hjeq : j = k + 1
      · subst hjeq
        intro s hs
        exact ⟨s, hs, fun _ ↦ rfl⟩
      · have hle : j ≤ k := by omega
        intro s hs
        let φ := (hstep k (seq k)).choose_spec.choose_spec.choose
        obtain ⟨s', hs', hbr⟩ := ih hle (φ.toFun s) (by rw [φ.length_eq]; exact hs)
        refine ⟨s', hs', fun i ↦ ?_⟩
        exact (pullbackUnrootedTree_branch φ (seq k).1 s hs i).trans (hbr i)
  let s₀ : CountableTreeSeq n := ⟨List.replicate n 0, by simp⟩
  have hs₀ : s₀.1.length = n := by simp [s₀]
  let νSeq : ℕ → (Fin n → ℝ) → ℝ := fun k a ↦
    ‖∑ i : Fin n, a i • (seq k).1 ⟨truncTreeSeq s₀ (i.1 + 1),
      truncTreeSeq_succ_ne_root (by omega)⟩‖
  have hlip : ∀ (g : GoodTree) (s : CountableTreeSeq n) (hs : s.1.length = n) (a b : Fin n → ℝ),
      |‖∑ i : Fin n, a i • g.1 ⟨truncTreeSeq s (i.1 + 1),
          truncTreeSeq_succ_ne_root (by omega)⟩‖ -
        ‖∑ i : Fin n, b i • g.1 ⟨truncTreeSeq s (i.1 + 1),
          truncTreeSeq_succ_ne_root (by omega)⟩‖| ≤ K * ‖WithLp.toLp p (a - b)‖ := by
    intro g s hs a b
    have htri := abs_norm_sub_norm_le
      (∑ i : Fin n, a i • g.1 ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩)
      (∑ i : Fin n, b i • g.1 ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩)
    have hrew : (∑ i : Fin n, a i • g.1 ⟨truncTreeSeq s (i.1 + 1),
          truncTreeSeq_succ_ne_root (by omega)⟩) -
        (∑ i : Fin n, b i • g.1 ⟨truncTreeSeq s (i.1 + 1),
          truncTreeSeq_succ_ne_root (by omega)⟩) =
        ∑ i : Fin n, (a - b) i • g.1 ⟨truncTreeSeq s (i.1 + 1),
          truncTreeSeq_succ_ne_root (by omega)⟩ := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (sub_smul (a i) (b i) _).symm
    rw [hrew] at htri
    have hsym := areEquivTuples_symmetric_bounds hn (fun i ↦ g.2.2.1 _)
      (norm_lpBasis p) (g.2.2.2 s hs) (a - b)
    rw [sum_smul_lpBasis] at hsym
    exact htri.trans hsym.2
  have hdiff : ∀ (j k : ℕ), j + 1 ≤ k → ∀ (s : CountableTreeSeq n) (hs : s.1.length = n)
      (a : Fin n → ℝ), ‖WithLp.toLp p a‖ = 1 →
      |‖∑ i : Fin n, a i • (seq (j + 1)).1 ⟨truncTreeSeq s (i.1 + 1),
          truncTreeSeq_succ_ne_root (by omega)⟩‖ - νSeq k a| ≤
        (2 * K + 1) / ((j : ℝ) + 1) := by
    intro j k hjk s hs a ha
    have hmem_sp : WithLp.toLp p a ∈ Metric.sphere (0 : WithLp p (Fin n → ℝ)) 1 :=
      mem_sphere_zero_iff_norm.mpr ha
    have hcov := hF_cov j hmem_sp
    simp only [mem_iUnion, exists_prop] at hcov
    obtain ⟨b, hbF, hdist⟩ := hcov
    rw [Metric.mem_ball, dist_eq_norm] at hdist
    have hab : ‖WithLp.toLp p (a - b.ofLp)‖ ≤ 1 / ((j : ℝ) + 1) := by
      have heq : WithLp.toLp p (a - b.ofLp) = WithLp.toLp p a - b := by
        ext i; simp
      rw [heq]; exact le_of_lt hdist
    obtain ⟨s', hs', hs'_br⟩ := hmem_branch hjk s₀ hs₀
    have hνk : νSeq k a = ‖∑ i : Fin n, a i • (seq (j + 1)).1
        ⟨truncTreeSeq s' (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩‖ := by
      dsimp only [νSeq]
      exact congrArg norm (Finset.sum_congr rfl fun i _ ↦ by rw [hs'_br i])
    rw [hνk]
    have h1 := hlip (seq (j + 1)) s hs a b.ofLp
    have h2 := hosc j s s' hs hs' b hbF
    have h3 := hlip (seq (j + 1)) s' hs' b.ofLp a
    have hba : ‖WithLp.toLp p (b.ofLp - a)‖ ≤ 1 / ((j : ℝ) + 1) := by
      have : WithLp.toLp p (b.ofLp - a) = -WithLp.toLp p (a - b.ofLp) := by ext i; simp
      rw [this, norm_neg]; exact hab
    have h1' : |‖∑ i : Fin n, a i • (seq (j + 1)).1 ⟨truncTreeSeq s (i.1 + 1),
          truncTreeSeq_succ_ne_root (by omega)⟩‖ -
        ‖∑ i : Fin n, b.ofLp i • (seq (j + 1)).1 ⟨truncTreeSeq s (i.1 + 1),
          truncTreeSeq_succ_ne_root (by omega)⟩‖| ≤ K / ((j : ℝ) + 1) := by
      calc _ ≤ K * ‖WithLp.toLp p (a - b.ofLp)‖ := h1
        _ ≤ K * (1 / ((j : ℝ) + 1)) := mul_le_mul_of_nonneg_left hab hK_pos.le
        _ = K / ((j : ℝ) + 1) := by ring
    have h3' : |‖∑ i : Fin n, b.ofLp i • (seq (j + 1)).1 ⟨truncTreeSeq s' (i.1 + 1),
          truncTreeSeq_succ_ne_root (by omega)⟩‖ -
        ‖∑ i : Fin n, a i • (seq (j + 1)).1 ⟨truncTreeSeq s' (i.1 + 1),
          truncTreeSeq_succ_ne_root (by omega)⟩‖| ≤ K / ((j : ℝ) + 1) := by
      calc _ ≤ K * ‖WithLp.toLp p (b.ofLp - a)‖ := h3
        _ ≤ K * (1 / ((j : ℝ) + 1)) := mul_le_mul_of_nonneg_left hba hK_pos.le
        _ = K / ((j : ℝ) + 1) := by ring
    have htri1 := abs_sub_le
      ‖∑ i : Fin n, a i • (seq (j + 1)).1 ⟨truncTreeSeq s (i.1 + 1),
        truncTreeSeq_succ_ne_root (by omega)⟩‖
      ‖∑ i : Fin n, b.ofLp i • (seq (j + 1)).1 ⟨truncTreeSeq s (i.1 + 1),
        truncTreeSeq_succ_ne_root (by omega)⟩‖
      ‖∑ i : Fin n, a i • (seq (j + 1)).1 ⟨truncTreeSeq s' (i.1 + 1),
        truncTreeSeq_succ_ne_root (by omega)⟩‖
    have htri2 := abs_sub_le
      ‖∑ i : Fin n, b.ofLp i • (seq (j + 1)).1 ⟨truncTreeSeq s (i.1 + 1),
        truncTreeSeq_succ_ne_root (by omega)⟩‖
      ‖∑ i : Fin n, b.ofLp i • (seq (j + 1)).1 ⟨truncTreeSeq s' (i.1 + 1),
        truncTreeSeq_succ_ne_root (by omega)⟩‖
      ‖∑ i : Fin n, a i • (seq (j + 1)).1 ⟨truncTreeSeq s' (i.1 + 1),
        truncTreeSeq_succ_ne_root (by omega)⟩‖
    have hsum_eq : K / ((j : ℝ) + 1) + 1 / ((j : ℝ) + 1) + K / ((j : ℝ) + 1) =
        (2 * K + 1) / ((j : ℝ) + 1) := by ring
    linarith
  have hconv_sphere : ∀ a : Fin n → ℝ, ‖WithLp.toLp p a‖ = 1 →
      ∃ L : ℝ, Tendsto (fun k ↦ νSeq k a) atTop (𝓝 L) := by
    intro a ha
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun η hη ↦ ?_)
    obtain ⟨j, hj⟩ := exists_nat_gt ((4 * K + 2) / η)
    refine ⟨j + 1, fun k₁ hk₁ k₂ hk₂ ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 : |νSeq (j + 1) a - νSeq k₁ a| ≤ (2 * K + 1) / ((j : ℝ) + 1) :=
      hdiff j k₁ hk₁ s₀ hs₀ a ha
    have h2 : |νSeq (j + 1) a - νSeq k₂ a| ≤ (2 * K + 1) / ((j : ℝ) + 1) :=
      hdiff j k₂ hk₂ s₀ hs₀ a ha
    have htri := abs_sub_le (νSeq k₁ a) (νSeq (j + 1) a) (νSeq k₂ a)
    rw [abs_sub_comm (νSeq k₁ a) (νSeq (j + 1) a)] at htri
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hbound : (4 * K + 2) / ((j : ℝ) + 1) < η := by
      rw [div_lt_iff₀ hj_pos]
      have hmul : (4 * K + 2) < (j : ℝ) * η := (div_lt_iff₀ hη).mp hj
      linarith
    have hadd : (2 * K + 1) / ((j : ℝ) + 1) + (2 * K + 1) / ((j : ℝ) + 1) =
        (4 * K + 2) / ((j : ℝ) + 1) := by ring
    linarith
  have hνSeq_smul : ∀ (k : ℕ) (r : ℝ) (a : Fin n → ℝ), νSeq k (r • a) = |r| * νSeq k a := by
    intro k r a
    dsimp only [νSeq]
    have hsum : (∑ i : Fin n, (r • a) i • (seq k).1 ⟨truncTreeSeq s₀ (i.1 + 1),
        truncTreeSeq_succ_ne_root (by omega)⟩) =
        r • ∑ i : Fin n, a i • (seq k).1 ⟨truncTreeSeq s₀ (i.1 + 1),
          truncTreeSeq_succ_ne_root (by omega)⟩ := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_smul]
    rw [hsum, norm_smul, Real.norm_eq_abs]
  have hconv : ∀ a : Fin n → ℝ, ∃ L : ℝ, Tendsto (fun k ↦ νSeq k a) atTop (𝓝 L) := by
    intro a
    by_cases ha : a = 0
    · subst ha
      refine ⟨0, ?_⟩
      have h0 : ∀ k, νSeq k 0 = 0 := fun k ↦ by simp [νSeq]
      simp [h0]
    · set r : ℝ := ‖WithLp.toLp p a‖
      have hr : 0 < r := norm_pos_iff.mpr fun h ↦ ha (by
        ext i; have := congrArg (fun v : WithLp p (Fin n → ℝ) ↦ v.ofLp i) h; simpa using this)
      have ha' : ‖WithLp.toLp p (r⁻¹ • a)‖ = 1 := by
        have : WithLp.toLp p (r⁻¹ • a) = r⁻¹ • WithLp.toLp p a := rfl
        rw [this, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_cancel₀ hr.ne']
      obtain ⟨L, hL⟩ := hconv_sphere (r⁻¹ • a) ha'
      refine ⟨r * L, ?_⟩
      have hrew : (fun k ↦ νSeq k a) = (fun k ↦ r * νSeq k (r⁻¹ • a)) := by
        funext k
        rw [hνSeq_smul, abs_of_pos (inv_pos.mpr hr), ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
      rw [hrew]
      exact hL.const_mul r
  let νFun : (Fin n → ℝ) → ℝ := fun a ↦ limUnder atTop (fun k ↦ νSeq k a)
  have hν_tendsto : ∀ a : Fin n → ℝ, Tendsto (fun k ↦ νSeq k a) atTop (𝓝 (νFun a)) :=
    fun a ↦ tendsto_nhds_limUnder (hconv a)
  have hν_bounds : ∀ a : Fin n → ℝ,
      K⁻¹ * ‖WithLp.toLp p a‖ ≤ νFun a ∧ νFun a ≤ K * ‖WithLp.toLp p a‖ := by
    intro a
    have hseq_bd : ∀ k,
        K⁻¹ * ‖WithLp.toLp p a‖ ≤ νSeq k a ∧ νSeq k a ≤ K * ‖WithLp.toLp p a‖ := by
      intro k
      have hsym := areEquivTuples_symmetric_bounds hn (fun i ↦ (seq k).2.2.1 _)
        (norm_lpBasis p) ((seq k).2.2.2 s₀ hs₀) a
      simpa only [sum_smul_lpBasis] using hsym
    exact ⟨ge_of_tendsto (hν_tendsto a) (Filter.Eventually.of_forall fun k ↦ (hseq_bd k).1),
      le_of_tendsto (hν_tendsto a) (Filter.Eventually.of_forall fun k ↦ (hseq_bd k).2)⟩
  let ν : FinNorm n :=
    { toFun := νFun
      nonneg := fun a ↦
        ge_of_tendsto (hν_tendsto a) (Filter.Eventually.of_forall fun k ↦ norm_nonneg _)
      smul := fun r a ↦ by
        have h1 := hν_tendsto (r • a)
        have h2 := (hν_tendsto a).const_mul |r|
        have hrew : (fun k ↦ νSeq k (r • a)) = (fun k ↦ |r| * νSeq k a) :=
          funext fun k ↦ hνSeq_smul k r a
        rw [hrew] at h1
        exact tendsto_nhds_unique h1 h2
      triangle := fun a b ↦ by
        refine le_of_tendsto_of_tendsto (hν_tendsto (a + b)) ((hν_tendsto a).add (hν_tendsto b))
          (Filter.Eventually.of_forall fun k ↦ ?_)
        dsimp only [νSeq]
        have hsum : (∑ i : Fin n, (a + b) i • (seq k).1 ⟨truncTreeSeq s₀ (i.1 + 1),
            truncTreeSeq_succ_ne_root (by omega)⟩) =
            (∑ i : Fin n, a i • (seq k).1 ⟨truncTreeSeq s₀ (i.1 + 1),
              truncTreeSeq_succ_ne_root (by omega)⟩) +
            (∑ i : Fin n, b i • (seq k).1 ⟨truncTreeSeq s₀ (i.1 + 1),
              truncTreeSeq_succ_ne_root (by omega)⟩) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ add_smul (a i) (b i) _
        rw [hsum]
        exact norm_add_le _ _
      eq_zero := fun a ↦ by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have hlo := (hν_bounds a).1
          rw [h] at hlo
          have hnorm0 : ‖WithLp.toLp p a‖ = 0 :=
            le_antisymm (nonpos_of_mul_nonpos_right hlo (inv_pos.mpr hK_pos)) (norm_nonneg _)
          have hlp0 : WithLp.toLp p a = 0 := norm_eq_zero.mp hnorm0
          ext i
          have := congrArg (fun v : WithLp p (Fin n → ℝ) ↦ v.ofLp i) hlp0
          simpa using this
        · subst h
          have hhi := (hν_bounds 0).2
          have hlo : 0 ≤ νFun 0 :=
            ge_of_tendsto (hν_tendsto 0) (Filter.Eventually.of_forall fun k ↦ norm_nonneg _)
          simp only [show WithLp.toLp p (0 : Fin n → ℝ) = 0 from rfl, norm_zero, mul_zero] at hhi
          exact le_antisymm hhi hlo }
  have hν_unit : ∀ i : Fin n, ν.toFun (Pi.single i 1) = 1 := by
    intro i
    have hconst : ∀ k, νSeq k (Pi.single i 1) = 1 := by
      intro k
      dsimp only [νSeq]
      rw [Finset.sum_eq_single i]
      · simpa using (seq k).2.2.1 _
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h1 : Tendsto (fun k ↦ νSeq k (Pi.single i 1)) atTop (𝓝 1) := by
      simp [hconst]
    exact tendsto_nhds_unique (hν_tendsto (Pi.single i 1)) h1
  refine ⟨ν, hν_bounds, hν_unit, fun ε hε ↦ ?_⟩
  let δ : ℝ := min (ε / 3) 1
  have hδ : 0 < δ := lt_min (by linarith) one_pos
  have hsq : (1 + δ) * (1 + δ) ≤ 1 + ε := by
    have h1 : δ ≤ ε / 3 := min_le_left _ _
    have h2 : δ ≤ 1 := min_le_right _ _
    nlinarith
  have hη_pos : 0 < K⁻¹ * (δ / (1 + δ)) := by positivity
  obtain ⟨j, hj⟩ := exists_nat_gt ((2 * K + 1) / (K⁻¹ * (δ / (1 + δ))))
  refine ⟨(seq (j + 1)).1, (seq (j + 1)).2.1, (seq (j + 1)).2.2.1, fun s hs ↦ ?_⟩
  refine areEquivTuples_iff.mpr ⟨1 + δ, 1 + δ, by linarith, by linarith, hsq, fun a ↦ ?_⟩
  rw [norm_sum_finNormBasis]
  by_cases ha : a = 0
  · subst ha
    have h0 : ν.toFun 0 = 0 := (ν.eq_zero 0).mpr rfl
    simp [h0]
  · set r : ℝ := ‖WithLp.toLp p a‖
    have hr : 0 < r := norm_pos_iff.mpr fun h ↦ ha (by
      ext i; have := congrArg (fun v : WithLp p (Fin n → ℝ) ↦ v.ofLp i) h; simpa using this)
    set a' : Fin n → ℝ := r⁻¹ • a
    have ha' : ‖WithLp.toLp p a'‖ = 1 := by
      have : WithLp.toLp p a' = r⁻¹ • WithLp.toLp p a := rfl
      rw [this, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_cancel₀ hr.ne']
    have hlim_diff : |‖∑ i : Fin n, a' i • (seq (j + 1)).1
        ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩‖ - ν.toFun a'| ≤
        (2 * K + 1) / ((j : ℝ) + 1) := by
      have ht := ((tendsto_const_nhds
        (x := ‖∑ i : Fin n, a' i • (seq (j + 1)).1
          ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩‖)).sub
        (hν_tendsto a')).abs
      refine le_of_tendsto ht ?_
      filter_upwards [Filter.eventually_ge_atTop (j + 1)] with k hk
      exact hdiff j k hk s hs a' ha'
    have hsmall : (2 * K + 1) / ((j : ℝ) + 1) ≤ K⁻¹ * (δ / (1 + δ)) := by
      have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hj_pos]
      have hmul := (div_lt_iff₀ hη_pos).mp hj
      linarith
    have hνa'_lo : K⁻¹ ≤ ν.toFun a' := by
      have := (hν_bounds a').1
      simpa only [ha', mul_one] using this
    have hclose : |‖∑ i : Fin n, a' i • (seq (j + 1)).1
        ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩‖ - ν.toFun a'| ≤
        ν.toFun a' * (δ / (1 + δ)) := by
      calc _ ≤ (2 * K + 1) / ((j : ℝ) + 1) := hlim_diff
        _ ≤ K⁻¹ * (δ / (1 + δ)) := hsmall
        _ ≤ ν.toFun a' * (δ / (1 + δ)) :=
          mul_le_mul_of_nonneg_right hνa'_lo (by positivity)
    have habs_bd := abs_le.mp hclose
    have h1_sub : 1 - δ / (1 + δ) = (1 + δ)⁻¹ := by
      field_simp [show (1 + δ : ℝ) ≠ 0 by linarith]; ring
    have hδ_div : δ / (1 + δ) ≤ δ := div_le_self hδ.le (by linarith)
    have hlo' : (1 + δ)⁻¹ * ν.toFun a' ≤ ‖∑ i : Fin n, a' i • (seq (j + 1)).1
        ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩‖ := by
      have : ν.toFun a' * (1 - δ / (1 + δ)) = (1 + δ)⁻¹ * ν.toFun a' := by rw [h1_sub]; ring
      linarith
    have hhi' : ‖∑ i : Fin n, a' i • (seq (j + 1)).1
        ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩‖ ≤
        (1 + δ) * ν.toFun a' := by
      have : ν.toFun a' * (δ / (1 + δ)) ≤ ν.toFun a' * δ :=
        mul_le_mul_of_nonneg_left hδ_div (ν.nonneg a')
      linarith
    have hscale_x : ‖∑ i : Fin n, a i • (seq (j + 1)).1
        ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩‖ =
        r * ‖∑ i : Fin n, a' i • (seq (j + 1)).1
          ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩‖ := by
      have hsum : (∑ i : Fin n, a i • (seq (j + 1)).1
          ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩) =
          r • ∑ i : Fin n, a' i • (seq (j + 1)).1
            ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩ := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [a', smul_smul, ← mul_assoc, mul_inv_cancel₀ hr.ne']
      rw [hsum, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have hscale_ν : ν.toFun a = r * ν.toFun a' := by
      have : a = r • a' := by ext i; simp [a', ← mul_assoc, mul_inv_cancel₀ hr.ne']
      conv_lhs => rw [this]
      rw [ν.smul, abs_of_pos hr]
    rw [hscale_x, hscale_ν]
    exact ⟨by nlinarith, by nlinarith⟩

private theorem advance_game_const {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Submodule ℝ E)}
    (G : (k : ℕ) → k ≤ n → (Fin (n - k) → E) → Prop)
    (hG_succ : ∀ (k : ℕ) (hk : k + 1 ≤ n) (acc : Fin (n - (k + 1)) → E),
      G (k + 1) hk acc → ∀ Z ∈ S, ∃ x : Z, ‖(x : E)‖ = 1 ∧
        G k (by omega) (Fin.snoc (α := fun _ ↦ E) acc (x : E) ∘ Fin.cast (by omega)))
    {Z : Submodule ℝ E} (hZ : Z ∈ S) :
    ∀ (d : ℕ) (t : ℕ) (hdt : t + d ≤ n) (acc : Fin t → E),
      (∀ i : Fin t, ‖acc i‖ = 1) →
      G (n - t) (Nat.sub_le n t) (acc ∘ Fin.cast (by omega)) →
      ∃ acc' : Fin (t + d) → E,
        (∀ i : Fin t, acc' ⟨i.1, by omega⟩ = acc i) ∧
        (∀ i : Fin (t + d), ‖acc' i‖ = 1) ∧
        (∀ i : Fin (t + d), t ≤ i.1 → acc' i ∈ Z) ∧
        G (n - (t + d)) (Nat.sub_le n (t + d)) (acc' ∘ Fin.cast (by omega)) := by
  intro d
  induction d with
  | zero =>
    intro t hdt acc hnorm hgame
    exact ⟨acc, fun _ ↦ rfl, hnorm, fun i hi ↦ by omega, hgame⟩
  | succ d ih =>
    intro t hdt acc hnorm hgame
    let m : ℕ := n - (t + 1)
    have hm_le : m + 1 ≤ n := by omega
    have hm_eq : n - t = m + 1 := by omega
    have hcast_t : n - (m + 1) = t := by omega
    have hstep : G (m + 1) hm_le (acc ∘ Fin.cast hcast_t) :=
      game_congr G hm_eq (Nat.sub_le n t) hm_le (fun _ ↦ rfl) hgame
    obtain ⟨x, hx_norm, hx_game⟩ := hG_succ m hm_le (acc ∘ Fin.cast hcast_t) hstep Z hZ
    let acc1 : Fin (t + 1) → E := Fin.snoc (α := fun _ ↦ E) acc (x : E)
    have hacc1_norm : ∀ i : Fin (t + 1), ‖acc1 i‖ = 1 := fun i ↦ by
      refine Fin.lastCases ?_ ?_ i
      · simpa [acc1] using hx_norm
      · intro j; simpa [acc1] using hnorm j
    have hacc1_game : G (n - (t + 1)) (Nat.sub_le n (t + 1)) (acc1 ∘ Fin.cast (by omega)) := by
      refine game_congr G (by omega : m = n - (t + 1)) (by omega) (Nat.sub_le n (t + 1))
        (fun i ↦ ?_) hx_game
      dsimp only [Function.comp_apply, acc1]
      have hi_lt : i.1 < t + 1 := by omega
      by_cases hi : i.1 < t
      · have h1 : Fin.cast (by omega : n - m = n - (m + 1) + 1) i =
            Fin.castSucc ⟨i.1, by omega⟩ := Fin.ext rfl
        have h2 : Fin.cast (by omega : n - (n - (t + 1)) = t + 1) ⟨i.1, by omega⟩ =
            Fin.castSucc ⟨i.1, hi⟩ := Fin.ext rfl
        rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
      · have hi_eq : i.1 = t := by omega
        have h1 : Fin.cast (by omega : n - m = n - (m + 1) + 1) i =
            Fin.last (n - (m + 1)) := Fin.ext (by simp [hi_eq, m]; omega)
        have h2 : Fin.cast (by omega : n - (n - (t + 1)) = t + 1) ⟨i.1, by omega⟩ =
            Fin.last t := Fin.ext (by simp [hi_eq])
        rw [h1, h2, Fin.snoc_last, Fin.snoc_last]
    obtain ⟨acc', hagree, hnorm', hmem', hgame'⟩ :=
      ih (t + 1) (by omega) acc1 hacc1_norm hacc1_game
    refine ⟨acc' ∘ Fin.cast (by omega), fun i ↦ ?_, fun i ↦ hnorm' _, fun i hi ↦ ?_,
      game_congr G (by omega) (Nat.sub_le n _) (Nat.sub_le n _) (fun _ ↦ rfl) hgame'⟩
    · dsimp only [Function.comp_apply]
      have h1 := hagree ⟨i.1, by omega⟩
      have hcs : (⟨i.1, by omega⟩ : Fin (t + 1)) = Fin.castSucc i := Fin.ext rfl
      rw [hcs] at h1
      simpa [acc1, Fin.snoc_castSucc] using h1
    · dsimp only [Function.comp_apply]
      by_cases hi_eq : i.1 = t
      · have hcast : Fin.cast (by omega : t + (d + 1) = t + 1 + d) i = ⟨t, by omega⟩ :=
          Fin.ext hi_eq
        rw [hcast]
        have h1 := hagree (Fin.last t)
        simp only [Fin.val_last] at h1
        have hlast : acc1 (Fin.last t) = (x : E) := Fin.snoc_last _ _
        rw [h1, hlast]
        exact x.2
      · exact hmem' _ (by simp; omega)

/-- Step 2 (block-basis game reduction): given a stabilized norm `ν : FinNorm n`, a normalized
block basis `f : Fin m → FinNormSpace ν` `(1 + ε₁)`-equivalent to `lpBasis p m`, and a winning
`n`-step game for `finNormBasis ν` at precision `1 + δ`, constructs a winning `m`-step game for
`lpBasis p m` at precision `1 * (1 + ε)`. -/
private theorem block_game_of_finNorm_game {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Submodule ℝ E)} (htop : (⊤ : Submodule ℝ E) ∈ S)
    {ν : FinNorm n} (hν_unit : ∀ i : Fin n, ν.toFun (Pi.single i 1) = 1)
    {ε ε₁ δ : ℝ} (hε₁ : 0 < ε₁) (hε₁_le : ε₁ ≤ 1)
    (hε_pow : ((1 + ε₁) * (1 + ε₁)) * ((1 + ε₁) * (1 + ε₁)) ≤ 1 + ε)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ ε₁ / (2 * (2 * (m : ℝ) + 1)))
    {f : Fin m → FinNormSpace ν} (hf_block : IsNormalizedBlockBasis (finNormBasis ν) f)
    (hf_eq : AreEquivTuples (1 + ε₁) f (lpBasis p m))
    (Gn : (k : ℕ) → k ≤ n → (Fin (n - k) → E) → Prop)
    (hGn_zero : ∀ (h0 : 0 ≤ n) (acc : Fin (n - 0) → E),
      Gn 0 h0 acc → AreEquivTuples (1 + δ) (fun i : Fin n ↦ acc ⟨i.1, by omega⟩) (finNormBasis ν))
    (hGn_succ : ∀ (k : ℕ) (hk : k + 1 ≤ n) (acc : Fin (n - (k + 1)) → E),
      Gn (k + 1) hk acc → ∀ Z ∈ S, ∃ x : Z, ‖(x : E)‖ = 1 ∧
        Gn k (by omega) (Fin.snoc (α := fun _ ↦ E) acc (x : E) ∘ Fin.cast (by omega)))
    (hGn_init : Gn n (le_refl n) (fun i : Fin (n - n) ↦ Fin.elim0 (Fin.cast (by omega) i)))
    (Gm : (k : ℕ) → k ≤ m → (Fin (m - k) → E) → Prop)
    (hGm_zero : ∀ (h0 : 0 ≤ m) (acc : Fin (m - 0) → E),
      AreEquivTuples (1 * (1 + ε)) (fun j : Fin m ↦ acc ⟨j.1, by omega⟩) (lpBasis p m) →
      Gm 0 h0 acc)
    (hGm_succ : ∀ (k : ℕ) (hk : k + 1 ≤ m) (acc : Fin (m - (k + 1)) → E),
      (∀ Z ∈ S, ∃ x : Z, ‖(x : E)‖ = 1 ∧
        Gm k (by omega) (Fin.snoc (α := fun _ ↦ E) acc (x : E) ∘ Fin.cast (by omega))) →
      Gm (k + 1) hk acc) :
    Gm m (le_refl m) (fun j : Fin (m - m) ↦ Fin.elim0 (Fin.cast (by omega) j)) := by
  obtain ⟨hf_norm, supp, coeff, hsupp_ord, hf_def⟩ := isNormalizedBlockBasis_iff.mp hf_block
  obtain ⟨hsupp_ne, hsupp_lt⟩ := isOrderedBlockSupport_iff.mp hsupp_ord
  let cut : ℕ → ℕ := fun r ↦
    if hr : 0 < r ∧ r ≤ m then ((supp ⟨r - 1, by omega⟩).max' (hsupp_ne _)).1 + 1 else 0
  have hcut_zero : cut 0 = 0 := by simp [cut]
  have hcut_le_n : ∀ r ≤ m, cut r ≤ n := by
    intro r hr
    dsimp only [cut]
    split_ifs with h
    · exact ((supp ⟨r - 1, by omega⟩).max' (hsupp_ne _)).2
    · exact Nat.zero_le n
  have hcut_mono : ∀ r (hr : r < m), cut r ≤ cut (r + 1) := by
    intro r hr
    dsimp only [cut]
    split_ifs with h1 h2 h2
    · have hlt := hsupp_lt (show (⟨r - 1, by omega⟩ : Fin m) < ⟨r, hr⟩ by simp; omega)
        (Finset.max'_mem (supp ⟨r - 1, by omega⟩) (hsupp_ne _))
        (Finset.max'_mem (supp ⟨r, hr⟩) (hsupp_ne _))
      exact Nat.succ_le_succ hlt.le
    · omega
    · exact Nat.zero_le _
    · exact le_rfl
  have hcut_mono_le : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → r₂ ≤ m → cut r₁ ≤ cut r₂ := by
    intro r₁ r₂ hle hm2
    induction r₂ with
    | zero =>
      have : r₁ = 0 := by omega
      subst this; exact le_rfl
    | succ r₂ ih =>
      by_cases heq : r₁ = r₂ + 1
      · subst heq; exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hcut_mono r₂ (by omega))
  have hmem_cut : ∀ (r : ℕ) (hr : r < m) (i : Fin n), i ∈ supp ⟨r, hr⟩ →
      cut r ≤ i.1 ∧ i.1 < cut (r + 1) := by
    intro r hr i hi
    refine ⟨?_, ?_⟩
    · dsimp only [cut]
      split_ifs with h
      · exact hsupp_lt (show (⟨r - 1, by omega⟩ : Fin m) < ⟨r, hr⟩ by simp; omega)
          (Finset.max'_mem (supp ⟨r - 1, by omega⟩) (hsupp_ne _)) hi
      · exact Nat.zero_le _
    · dsimp only [cut]
      split_ifs with h
      · have hle : i ≤ (supp ⟨r, hr⟩).max' (hsupp_ne _) := Finset.le_max' _ i hi
        exact Nat.lt_succ_of_le hle
      · omega
  have hblock_coeff : ∀ (b : Fin m → ℝ) (x : Fin n → E),
      let a : Fin n → ℝ := fun i ↦ ∑ j : Fin m, if i ∈ supp j then b j * coeff i else 0
      (∑ j : Fin m, b j • (∑ i ∈ supp j, coeff i • x i)) = ∑ i : Fin n, a i • x i := by
    intro b x a
    calc ∑ j : Fin m, b j • (∑ i ∈ supp j, coeff i • x i)
        = ∑ j : Fin m, ∑ i ∈ supp j, (b j * coeff i) • x i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ smul_smul (b j) (coeff i) (x i)
      _ = ∑ j : Fin m, ∑ i : Fin n, (if i ∈ supp j then b j * coeff i else 0) • x i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          symm
          rw [← Finset.sum_subset (Finset.subset_univ (supp j))]
          · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
          · intro i _ hi; simp [hi]
      _ = ∑ i : Fin n, ∑ j : Fin m, (if i ∈ supp j then b j * coeff i else 0) • x i :=
          Finset.sum_comm
      _ = ∑ i : Fin n, a i • x i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_smul]
  have hblock_coeff_f : ∀ b : Fin m → ℝ,
      let a : Fin n → ℝ := fun i ↦ ∑ j : Fin m, if i ∈ supp j then b j * coeff i else 0
      (∑ j : Fin m, b j • f j) = ∑ i : Fin n, a i • finNormBasis ν i := by
    intro b a
    have hrew : (∑ j : Fin m, b j • f j) =
        ∑ j : Fin m, b j • (∑ i ∈ supp j, coeff i • finNormBasis ν i) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hf_def j]
    rw [hrew]
    calc ∑ j : Fin m, b j • (∑ i ∈ supp j, coeff i • finNormBasis ν i)
        = ∑ j : Fin m, ∑ i ∈ supp j, (b j * coeff i) • finNormBasis ν i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ smul_smul (b j) (coeff i) (finNormBasis ν i)
      _ = ∑ j : Fin m, ∑ i : Fin n,
            (if i ∈ supp j then b j * coeff i else 0) • finNormBasis ν i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          symm
          rw [← Finset.sum_subset (Finset.subset_univ (supp j))]
          · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
          · intro i _ hi; simp [hi]
      _ = ∑ i : Fin n, ∑ j : Fin m,
            (if i ∈ supp j then b j * coeff i else 0) • finNormBasis ν i := Finset.sum_comm
      _ = ∑ i : Fin n, a i • finNormBasis ν i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_smul]
  have hcomplete : ∀ (t : ℕ) (ht : t ≤ n) (acc_n : Fin t → E),
      (∀ i, ‖acc_n i‖ = 1) →
      Gn (n - t) (Nat.sub_le n t) (acc_n ∘ Fin.cast (by omega)) →
      ∃ x : Fin n → E,
        (∀ i : Fin t, x ⟨i.1, by omega⟩ = acc_n i) ∧
        (∀ i : Fin n, ‖x i‖ = 1) ∧
        AreEquivTuples (1 + δ) x (finNormBasis ν) := by
    intro t ht acc_n hnorm hgame
    obtain ⟨acc', hagree, hnorm', _, hgame'⟩ :=
      advance_game_const Gn hGn_succ htop (n - t) t (by omega) acc_n hnorm hgame
    refine ⟨fun i : Fin n ↦ acc' ⟨i.1, by omega⟩, fun i ↦ hagree i, fun i ↦ hnorm' _, ?_⟩
    have h0 : Gn 0 (Nat.zero_le n) (acc' ∘ Fin.cast (by omega)) :=
      game_congr Gn (by omega) (Nat.sub_le n (t + (n - t))) (Nat.zero_le n) (fun _ ↦ rfl) hgame'
    exact hGn_zero (Nat.zero_le n) _ h0
  have hblock_norm_bounds : ∀ {x : Fin n → E},
      (∀ i, ‖x i‖ = 1) → AreEquivTuples (1 + δ) x (finNormBasis ν) →
      ∀ j : Fin m, (1 + δ)⁻¹ ≤ ‖∑ i ∈ supp j, coeff i • x i‖ ∧
        ‖∑ i ∈ supp j, coeff i • x i‖ ≤ 1 + δ := by
    intro x hx_norm hx_eq j
    let a : Fin n → ℝ := fun i ↦ if i ∈ supp j then coeff i else 0
    have hsum_x : (∑ i : Fin n, a i • x i) = ∑ i ∈ supp j, coeff i • x i := by
      rw [← Finset.sum_subset (Finset.subset_univ (supp j))]
      · exact Finset.sum_congr rfl fun i hi ↦ by simp [a, hi]
      · intro i _ hi; simp [a, hi]
    have hsum_e : (∑ i : Fin n, a i • finNormBasis ν i) = f j := by
      rw [hf_def j, ← Finset.sum_subset (Finset.subset_univ (supp j))]
      · exact Finset.sum_congr rfl fun i hi ↦ by simp [a, hi]
      · intro i _ hi; simp [a, hi]
    have hsym := areEquivTuples_symmetric_bounds hn hx_norm
      (fun i ↦ by change ν.toFun (Pi.single i 1) = 1; exact hν_unit i) hx_eq a
    rw [hsum_x, hsum_e, hf_norm j, mul_one, mul_one] at hsym
    exact hsym
  let extVec : {t : ℕ} → (Fin t → E) → Fin n → E :=
    fun {t} acc i ↦ if h : i.1 < t then acc ⟨i.1, h⟩ else 0
  have extVec_of_lt : ∀ {t : ℕ} (acc : Fin t → E) {i : Fin n} (h : i.1 < t),
      extVec acc i = acc ⟨i.1, h⟩ := by
    intro t acc i h
    dsimp only [extVec]
    split_ifs
    rfl
  have hrec : ∀ (k : ℕ) (hk : k ≤ m) (acc_n : Fin (cut (m - k)) → E),
      (∀ i, ‖acc_n i‖ = 1) →
      Gn (n - cut (m - k)) (Nat.sub_le n _)
        (acc_n ∘ Fin.cast (by have := hcut_le_n (m - k) (by omega); omega)) →
      ∀ (acc_m : Fin (m - k) → E),
        (∀ j : Fin (m - k),
          let u : E := ∑ i ∈ supp ⟨j.1, by omega⟩, coeff i • extVec acc_n i
          acc_m j = ‖u‖⁻¹ • u) →
        Gm k hk acc_m := by
    intro k
    induction k with
    | zero =>
      intro hk acc_n hacc_n_norm hGn acc_m hacc_m
      have hcm : cut (m - 0) ≤ n := hcut_le_n (m - 0) (by omega)
      obtain ⟨x, hx_agree, hx_norm, hx_eq⟩ := hcomplete (cut (m - 0)) hcm acc_n hacc_n_norm hGn
      refine hGm_zero hk acc_m ?_
      let u : Fin m → E := fun j ↦ ∑ i ∈ supp j, coeff i • x i
      have hu_eq : ∀ j : Fin m,
          u j = ∑ i ∈ supp j, coeff i • extVec acc_n i := by
        intro j
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i.1 < cut (m - 0) :=
          lt_of_lt_of_le (hmem_cut j.1 j.2 i hi).2 (hcut_mono_le (by omega) (by omega))
        rw [extVec_of_lt acc_n hi_lt, ← hx_agree ⟨i.1, hi_lt⟩]
      have hu_dist : ∀ j : Fin m, ‖acc_m ⟨j.1, by omega⟩ - u j‖ ≤ δ := by
        intro j
        have hbd := hblock_norm_bounds hx_norm hx_eq j
        have hu_pos : 0 < ‖u j‖ := lt_of_lt_of_le (inv_pos.mpr (by linarith)) hbd.1
        have hacc_eq : acc_m ⟨j.1, by omega⟩ = ‖u j‖⁻¹ • u j := by
          have := hacc_m ⟨j.1, by omega⟩
          simpa only [← hu_eq j] using this
        rw [hacc_eq]
        have hsub : ‖u j‖⁻¹ • u j - u j = (‖u j‖⁻¹ - 1) • u j := by rw [sub_smul, one_smul]
        rw [hsub, norm_smul, Real.norm_eq_abs]
        have hnorm_eq : |‖u j‖⁻¹ - 1| * ‖u j‖ = |1 - ‖u j‖| := by
          calc |‖u j‖⁻¹ - 1| * ‖u j‖
              = |‖u j‖⁻¹ - 1| * |‖u j‖| := by rw [abs_of_pos hu_pos]
            _ = |(‖u j‖⁻¹ - 1) * ‖u j‖| := (abs_mul _ _).symm
            _ = |1 - ‖u j‖| := by rw [sub_mul, inv_mul_cancel₀ hu_pos.ne', one_mul]
        rw [hnorm_eq, abs_le]
        have h1_sub : 1 - δ ≤ (1 + δ)⁻¹ := by
          have hpos : 0 < 1 + δ := by linarith
          rw [← one_div, le_div_iff₀ hpos]
          nlinarith
        exact ⟨by linarith [hbd.2], by linarith [hbd.1]⟩
      have hsym_f : ∀ b : Fin m → ℝ,
          (1 + ε₁)⁻¹ * ‖WithLp.toLp p b‖ ≤ ‖∑ j : Fin m, b j • f j‖ ∧
            ‖∑ j : Fin m, b j • f j‖ ≤ (1 + ε₁) * ‖WithLp.toLp p b‖ := fun b ↦ by
        simpa only [sum_smul_lpBasis] using
          areEquivTuples_symmetric_bounds hm hf_norm (norm_lpBasis p) hf_eq b
      have hA_pos : 0 < (1 + ε₁) * (1 + ε₁) := by positivity
      refine areEquivTuples_iff.mpr ⟨(1 + ε₁) * (1 + ε₁), (1 + ε₁) * (1 + ε₁),
        hA_pos, hA_pos, by simpa only [one_mul] using hε_pow, fun b ↦ ?_⟩
      rw [sum_smul_lpBasis]
      have hsym_u : (1 + δ)⁻¹ * ‖∑ j : Fin m, b j • f j‖ ≤ ‖∑ j : Fin m, b j • u j‖ ∧
          ‖∑ j : Fin m, b j • u j‖ ≤ (1 + δ) * ‖∑ j : Fin m, b j • f j‖ := by
        let a : Fin n → ℝ := fun i ↦ ∑ j : Fin m, if i ∈ supp j then b j * coeff i else 0
        have hsym := areEquivTuples_symmetric_bounds hn hx_norm
          (fun i ↦ by change ν.toFun (Pi.single i 1) = 1; exact hν_unit i) hx_eq a
        rw [← hblock_coeff b x, ← hblock_coeff_f b] at hsym
        exact hsym
      have hsum_abs : ∑ j : Fin m, |b j| ≤ (m : ℝ) * (1 + ε₁) * ‖∑ j : Fin m, b j • f j‖ := by
        calc ∑ j : Fin m, |b j|
            ≤ ∑ _j : Fin m, ‖WithLp.toLp p b‖ :=
              Finset.sum_le_sum fun j _ ↦ norm_apply_le_lp p b j
          _ = (m : ℝ) * ‖WithLp.toLp p b‖ := by simp
          _ ≤ (m : ℝ) * ((1 + ε₁) * ‖∑ j : Fin m, b j • f j‖) := by
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
              have h1 := (hsym_f b).1
              have hpos : 0 < 1 + ε₁ := by linarith
              have := mul_le_mul_of_nonneg_left h1 hpos.le
              rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this
          _ = (m : ℝ) * (1 + ε₁) * ‖∑ j : Fin m, b j • f j‖ := by ring
      have hpert : ‖(∑ j : Fin m, b j • acc_m ⟨j.1, by omega⟩) - ∑ j : Fin m, b j • u j‖ ≤
          δ * (m : ℝ) * (1 + ε₁) * ‖∑ j : Fin m, b j • f j‖ := by
        calc ‖(∑ j : Fin m, b j • acc_m ⟨j.1, by omega⟩) - ∑ j : Fin m, b j • u j‖
            = ‖∑ j : Fin m, b j • (acc_m ⟨j.1, by omega⟩ - u j)‖ := by
              rw [← Finset.sum_sub_distrib]
              exact congrArg norm (Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm)
          _ ≤ ∑ j : Fin m, ‖b j • (acc_m ⟨j.1, by omega⟩ - u j)‖ := norm_sum_le _ _
          _ = ∑ j : Fin m, |b j| * ‖acc_m ⟨j.1, by omega⟩ - u j‖ :=
              Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ∑ j : Fin m, |b j| * δ :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hu_dist j) (abs_nonneg _)
          _ = δ * ∑ j : Fin m, |b j| := by rw [← Finset.sum_mul, mul_comm]
          _ ≤ δ * ((m : ℝ) * (1 + ε₁) * ‖∑ j : Fin m, b j • f j‖) :=
              mul_le_mul_of_nonneg_left hsum_abs hδ_pos.le
          _ = δ * (m : ℝ) * (1 + ε₁) * ‖∑ j : Fin m, b j • f j‖ := by ring
      have hδm : δ * (2 * (m : ℝ) + 1) ≤ ε₁ / 2 := by
        have hpos : (0 : ℝ) < 2 * (2 * (m : ℝ) + 1) := by positivity
        have hmul := (le_div_iff₀ hpos).mp hδ_le
        linarith
      have hδ_err : δ + δ * (m : ℝ) * (1 + ε₁) ≤ ε₁ / 2 := by
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hδm0 : 0 ≤ δ * (m : ℝ) := mul_nonneg hδ_pos.le hm0
        have : δ + δ * (m : ℝ) * (1 + ε₁) ≤ δ * (2 * (m : ℝ) + 1) := by nlinarith
        linarith
      have hlo_coef : (1 + ε₁)⁻¹ ≤ (1 + δ)⁻¹ - δ * (m : ℝ) * (1 + ε₁) := by
        have h1 : 1 - δ ≤ (1 + δ)⁻¹ := by
          have hpos : 0 < 1 + δ := by linarith
          rw [← one_div, le_div_iff₀ hpos]; nlinarith
        have h2 : (1 + ε₁)⁻¹ ≤ 1 - ε₁ / 2 := by
          have hpos : 0 < 1 + ε₁ := by linarith
          rw [inv_le_iff_one_le_mul₀ hpos]; nlinarith
        linarith
      have hlo_f : (1 + ε₁)⁻¹ * ‖∑ j : Fin m, b j • f j‖ ≤
          ‖∑ j : Fin m, b j • acc_m ⟨j.1, by omega⟩‖ := by
        have htri := norm_sub_norm_le (∑ j : Fin m, b j • u j)
          (∑ j : Fin m, b j • acc_m ⟨j.1, by omega⟩)
        rw [norm_sub_rev] at htri
        have hmul := mul_le_mul_of_nonneg_right hlo_coef (norm_nonneg (∑ j : Fin m, b j • f j))
        linarith [hsym_u.1]
      have hhi_f : ‖∑ j : Fin m, b j • acc_m ⟨j.1, by omega⟩‖ ≤
          (1 + ε₁) * ‖∑ j : Fin m, b j • f j‖ := by
        have htri := norm_sub_norm_le (∑ j : Fin m, b j • acc_m ⟨j.1, by omega⟩)
          (∑ j : Fin m, b j • u j)
        have hhi_coef : (1 + δ) + δ * (m : ℝ) * (1 + ε₁) ≤ 1 + ε₁ := by linarith
        have hmul := mul_le_mul_of_nonneg_right hhi_coef (norm_nonneg (∑ j : Fin m, b j • f j))
        linarith [hsym_u.2]
      refine ⟨?_, ?_⟩
      · calc ((1 + ε₁) * (1 + ε₁))⁻¹ * ‖WithLp.toLp p b‖
            = (1 + ε₁)⁻¹ * ((1 + ε₁)⁻¹ * ‖WithLp.toLp p b‖) := by rw [mul_inv, mul_assoc]
          _ ≤ (1 + ε₁)⁻¹ * ‖∑ j : Fin m, b j • f j‖ :=
              mul_le_mul_of_nonneg_left (hsym_f b).1 (by positivity)
          _ ≤ ‖∑ j : Fin m, b j • acc_m ⟨j.1, by omega⟩‖ := hlo_f
      · calc ‖∑ j : Fin m, b j • acc_m ⟨j.1, by omega⟩‖
            ≤ (1 + ε₁) * ‖∑ j : Fin m, b j • f j‖ := hhi_f
          _ ≤ (1 + ε₁) * ((1 + ε₁) * ‖WithLp.toLp p b‖) :=
              mul_le_mul_of_nonneg_left (hsym_f b).2 (by linarith)
          _ = (1 + ε₁) * (1 + ε₁) * ‖WithLp.toLp p b‖ := by ring
    | succ k ih =>
      intro hk acc_n hacc_n_norm hGn acc_m hacc_m
      refine hGm_succ k hk acc_m fun Z hZ ↦ ?_
      let r : ℕ := m - (k + 1)
      have hr_lt : r < m := by omega
      have hmk_eq : m - k = r + 1 := by omega
      have hcut_r_le : cut r ≤ cut (r + 1) := hcut_mono r hr_lt
      have hcut_r1_le : cut (r + 1) ≤ n := hcut_le_n (r + 1) (by omega)
      let d : ℕ := cut (r + 1) - cut r
      obtain ⟨acc_raw, hagree_raw, hnorm_raw, hmem_raw, hgame_raw⟩ :=
        advance_game_const Gn hGn_succ hZ d (cut r) (by omega) acc_n hacc_n_norm hGn
      let acc_n' : Fin (cut (m - k)) → E := acc_raw ∘ Fin.cast (by rw [hmk_eq]; omega)
      have hacc_n'_norm : ∀ i, ‖acc_n' i‖ = 1 := fun i ↦ hnorm_raw _
      have hacc_n'_game : Gn (n - cut (m - k)) (Nat.sub_le n _)
          (acc_n' ∘ Fin.cast (by have := hcut_le_n (m - k) (by omega); omega)) :=
        game_congr Gn (by rw [hmk_eq]; omega) (Nat.sub_le n _) (Nat.sub_le n _)
          (fun _ ↦ rfl) hgame_raw
      let u : E := ∑ i ∈ supp ⟨r, hr_lt⟩, coeff i • extVec acc_n' i
      have hu_mem : u ∈ Z := by
        refine Z.sum_mem fun i hi ↦ Z.smul_mem (coeff i) ?_
        have hcut_i := hmem_cut r hr_lt i hi
        have hi_lt : i.1 < cut (m - k) := by rw [hmk_eq]; exact hcut_i.2
        rw [extVec_of_lt acc_n' hi_lt]
        exact hmem_raw ⟨i.1, by omega⟩ hcut_i.1
      obtain ⟨x_comp, hx_comp_agree, hx_comp_norm, hx_comp_eq⟩ :=
        hcomplete (cut (m - k)) (hcut_le_n (m - k) (by omega)) acc_n' hacc_n'_norm hacc_n'_game
      have hu_comp : u = ∑ i ∈ supp ⟨r, hr_lt⟩, coeff i • x_comp i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i.1 < cut (m - k) := by rw [hmk_eq]; exact (hmem_cut r hr_lt i hi).2
        rw [extVec_of_lt acc_n' hi_lt, ← hx_comp_agree ⟨i.1, hi_lt⟩]
      have hu_pos : 0 < ‖u‖ := by
        rw [hu_comp]
        exact lt_of_lt_of_le (inv_pos.mpr (by linarith))
          (hblock_norm_bounds hx_comp_norm hx_comp_eq ⟨r, hr_lt⟩).1
      let y : Z := ⟨‖u‖⁻¹ • u, Z.smul_mem (‖u‖⁻¹) hu_mem⟩
      have hy_norm : ‖(y : E)‖ = 1 := by
        change ‖‖u‖⁻¹ • u‖ = 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos),
          inv_mul_cancel₀ hu_pos.ne']
      refine ⟨y, hy_norm, ih (by omega) acc_n' hacc_n'_norm hacc_n'_game
        (Fin.snoc (α := fun _ ↦ E) acc_m (y : E) ∘ Fin.cast (by omega)) fun j ↦ ?_⟩
      dsimp only [Function.comp_apply]
      by_cases hj : j.1 < r
      · have hcast : Fin.cast (by omega : m - k = m - (k + 1) + 1) j =
            Fin.castSucc ⟨j.1, hj⟩ := Fin.ext rfl
        rw [hcast, Fin.snoc_castSucc]
        have hu_same : (∑ i ∈ supp ⟨j.1, by omega⟩, coeff i • extVec acc_n' i) =
            ∑ i ∈ supp ⟨j.1, by omega⟩, coeff i • extVec acc_n i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_lt_r : i.1 < cut r :=
            lt_of_lt_of_le (hmem_cut j.1 (by omega) i hi).2 (hcut_mono_le (by omega) (by omega))
          have hi_lt_mk : i.1 < cut (m - k) := by rw [hmk_eq]; omega
          rw [extVec_of_lt acc_n' hi_lt_mk, extVec_of_lt acc_n hi_lt_r]
          exact congrArg (coeff i • ·) (hagree_raw ⟨i.1, hi_lt_r⟩)
        rw [hu_same]
        exact hacc_m ⟨j.1, hj⟩
      · have hj_eq : j.1 = r := by omega
        have hcast : Fin.cast (by omega : m - k = m - (k + 1) + 1) j =
            Fin.last (m - (k + 1)) := Fin.ext (by simp [hj_eq, r])
        rw [hcast, Fin.snoc_last]
        have hfin : (⟨j.1, by omega⟩ : Fin m) = ⟨r, hr_lt⟩ := Fin.ext hj_eq
        simp only [hfin, y, u]
  have hcm0 : cut (m - m) = 0 := by simp [hcut_zero]
  exact hrec m (le_refl m)
    (fun i : Fin (cut (m - m)) ↦ Fin.elim0 (Fin.cast hcm0 i))
    (fun i ↦ Fin.elim0 (Fin.cast hcm0 i))
    (game_congr Gn (by omega) (le_refl n) (Nat.sub_le n _)
      (fun i ↦ Fin.elim0 (Fin.cast (by omega) i)) hGn_init)
    (fun j : Fin (m - m) ↦ Fin.elim0 (Fin.cast (by omega) j))
    (fun j ↦ Fin.elim0 (Fin.cast (by omega) j))

/-- Unified finite `ℓ_p` block nondistortability for all `1 ≤ p ≤ ∞` (combining Theorems 1.2 &
1.3). -/
private theorem exists_lp_blockBasis_any (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) (hm : 1 ≤ m)
    (K : ℝ) (hK : 1 ≤ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : Fin n → E),
        AreEquivTuples K e (lpBasis p n) →
        ∃ f : Fin m → E, IsNormalizedBlockBasis e f ∧ AreEquivTuples (1 + ε) f (lpBasis p m) := by
  by_cases hp : p = ⊤
  · subst hp
    exact james_c0_nondistortability m hm K hK ε hε
  · exact krivine_rosenthal_lp_nondistortability p hp m hm K hK ε hε

/-- Unified Lemma 1.4 engine parameterized over an abstract subspace family `S`, pullback-closed
tree predicate `P`, and asymptotic game `Game`. -/
private theorem asymptotic_lp_exact_engine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set (Submodule ℝ E)) (htop : (⊤ : Submodule ℝ E) ∈ S)
    (P : ∀ {n : ℕ}, (NonRootTreeSeq n → E) → Prop)
    (hP_pull : ∀ {n : ℕ} (x : NonRootTreeSeq n → E) {T : Set (CountableTreeSeq n)}
      (φ : FullSubtreeEmb n T), P x → P (pullbackUnrootedTree φ x))
    (Game : ∀ {n : ℕ} {F : Type} [SeminormedAddCommGroup F] [NormedSpace ℝ F],
      ℝ → (Fin n → F) → (k : ℕ) → k ≤ n → (Fin (n - k) → E) → Prop)
    (hGame_zero : ∀ {n : ℕ} {F : Type} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
      (K : ℝ) (e : Fin n → F) (h0 : 0 ≤ n) (acc : Fin (n - 0) → E),
      Game K e 0 h0 acc ↔ AreEquivTuples K (fun i : Fin n ↦ acc ⟨i.1, by omega⟩) e)
    (hGame_succ : ∀ {n : ℕ} {F : Type} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
      (K : ℝ) (e : Fin n → F) (k : ℕ) (hk : k + 1 ≤ n) (acc : Fin (n - (k + 1)) → E),
      Game K e (k + 1) hk acc ↔
        ∀ Z ∈ S, ∃ x : Z, ‖(x : E)‖ = 1 ∧
          Game K e k (by omega) (Fin.snoc (α := fun _ ↦ E) acc (x : E) ∘ Fin.cast (by omega)))
    (hTree_of_game : ∀ {n : ℕ} {F : Type} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
      {K : ℝ} {e : Fin n → F},
      (∀ ε : ℝ, 0 < ε → Game (K * (1 + ε)) e n (le_refl n)
        (fun i : Fin (n - n) ↦ Fin.elim0 (Fin.cast (by omega) i))) →
      ∀ ε : ℝ, 0 < ε → ∃ x : NonRootTreeSeq n → E,
        P x ∧ (∀ s, ‖x s‖ = 1) ∧
        ∀ (s : CountableTreeSeq n) (hs : s.1.length = n),
          AreEquivTuples (K * (1 + ε))
            (fun i : Fin n ↦ x ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩)
            e)
    (hGame_of_tree : ∀ {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {e : Fin n → F}, LinearIndependent ℝ e → (∀ i, ‖e i‖ = 1) →
      (∀ ε : ℝ, 0 < ε → ∃ x : NonRootTreeSeq n → E,
        P x ∧ (∀ s, ‖x s‖ = 1) ∧
        ∀ (s : CountableTreeSeq n) (hs : s.1.length = n),
          AreEquivTuples (1 * (1 + ε))
            (fun i : Fin n ↦ x ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩)
            e) →
      ∀ ε : ℝ, 0 < ε → Game (1 * (1 + ε)) e n (le_refl n)
        (fun i : Fin (n - n) ↦ Fin.elim0 (Fin.cast (by omega) i)))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {C : ℝ} (hC : 1 ≤ C)
    (hIn : ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
      Game (C * (1 + ε)) (lpBasis p n) n (le_refl n)
        (fun i : Fin (n - n) ↦ Fin.elim0 (Fin.cast (by omega) i))) :
    ∀ m : ℕ, 1 ≤ m → ∀ ε : ℝ, 0 < ε →
      Game (1 * (1 + ε)) (lpBasis p m) m (le_refl m)
        (fun j : Fin (m - m) ↦ Fin.elim0 (Fin.cast (by omega) j)) := by
  intro m hm ε hε
  let ε₁ : ℝ := min (ε / 15) 1
  have hε₁_pos : 0 < ε₁ := lt_min (by linarith) one_pos
  have hε₁_le : ε₁ ≤ 1 := min_le_right _ _
  have hε_pow : ((1 + ε₁) * (1 + ε₁)) * ((1 + ε₁) * (1 + ε₁)) ≤ 1 + ε := by
    have h1 : ε₁ ≤ ε / 15 := min_le_left _ _
    have hsq : ε₁ * ε₁ ≤ ε₁ := by nlinarith
    have hcu : ε₁ * ε₁ * ε₁ ≤ ε₁ := by nlinarith
    have hqu : ε₁ * ε₁ * ε₁ * ε₁ ≤ ε₁ := by nlinarith
    nlinarith
  let K : ℝ := 2 * C
  have hK : 1 ≤ K := by linarith
  have hK_pos : 0 < K := by linarith
  have hKsq : 1 ≤ K * K := by nlinarith
  obtain ⟨n, hn, hblock⟩ := exists_lp_blockBasis_any p m hm (K * K) hKsq ε₁ hε₁_pos
  obtain ⟨x₀, hx₀_P, hx₀_norm, hx₀_br⟩ := hTree_of_game (hIn n hn) 1 zero_lt_one
  have hx₀_K : ∀ (s : CountableTreeSeq n) (hs : s.1.length = n),
      AreEquivTuples K
        (fun i : Fin n ↦ x₀ ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩)
        (lpBasis p n) := fun s hs ↦ by
    have hbr := hx₀_br s hs
    have hC2 : C * (1 + 1) = K := by ring
    rwa [hC2] at hbr
  obtain ⟨ν, hν_bd, hν_unit, hν_tree⟩ :=
    stabilize_tree_lp hn p hP_pull hK x₀ hx₀_P hx₀_norm hx₀_K
  have hν_eq_lp : AreEquivTuples (K * K) (finNormBasis ν) (lpBasis p n) := by
    refine areEquivTuples_iff.mpr ⟨K, K, hK_pos, hK_pos, le_rfl, fun a ↦ ?_⟩
    rw [norm_sum_finNormBasis, sum_smul_lpBasis]
    exact hν_bd a
  obtain ⟨f, hf_block, hf_eq⟩ := hblock (finNormBasis ν) hν_eq_lp
  have hν_game : ∀ δ : ℝ, 0 < δ →
      Game (1 * (1 + δ)) (finNormBasis ν) n (le_refl n)
        (fun i : Fin (n - n) ↦ Fin.elim0 (Fin.cast (by omega) i)) :=
    hGame_of_tree (linearIndependent_finNormBasis ν)
      (fun i ↦ by change ν.toFun (Pi.single i 1) = 1; exact hν_unit i)
      (fun η hη ↦ by
        obtain ⟨x, hxP, hxN, hxB⟩ := hν_tree η hη
        exact ⟨x, hxP, hxN, fun s hs ↦ by simpa only [one_mul] using hxB s hs⟩)
  let δ : ℝ := ε₁ / (2 * (2 * (m : ℝ) + 1))
  have hδ_pos : 0 < δ := div_pos hε₁_pos (by positivity)
  have hGn_init : Game (1 + δ) (finNormBasis ν) n (le_refl n)
      (fun i : Fin (n - n) ↦ Fin.elim0 (Fin.cast (by omega) i)) := by
    simpa only [one_mul] using hν_game δ hδ_pos
  exact block_game_of_finNorm_game hn hm p htop hν_unit hε₁_pos hε₁_le hε_pow hδ_pos le_rfl
    hf_block hf_eq
    (Game (1 + δ) (finNormBasis ν))
    (fun h0 acc h ↦ (hGame_zero (1 + δ) (finNormBasis ν) h0 acc).mp h)
    (fun k hk acc h ↦ (hGame_succ (1 + δ) (finNormBasis ν) k hk acc).mp h)
    hGn_init
    (Game (1 * (1 + ε)) (lpBasis p m))
    (fun h0 acc h ↦ (hGame_zero (1 * (1 + ε)) (lpBasis p m) h0 acc).mpr h)
    (fun k hk acc h ↦ (hGame_succ (1 * (1 + ε)) (lpBasis p m) k hk acc).mpr h)

end Helpers

/-! ### Lemma 1.4: Constant Optimization for `ℓ_p^n` (`1 ≤ p ≤ ∞`) -/

section Lemma14

/-- **Lemma 1.4 (weak$^*$ constant optimization for `ℓ_p^n`)**: for a separable Banach space `X`
and `1 ≤ p ≤ ∞`, if there exists `C ≥ 1` such that `ℓ_p^n` belongs to the `n`-th weak$^*$
asymptotic structure of `StrongDual ℝ X` up to `C` for all `n ≥ 1`, then `ℓ_p^n` belongs to the
exact `n`-th weak$^*$ asymptotic structure of `StrongDual ℝ X` for all `n ≥ 1`. -/
theorem inWeakStarAsymptoticStructureExact_lp_of_bounded {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ} (hC : 1 ≤ C)
    (hIn : ∀ n : ℕ, 1 ≤ n → InWeakStarAsymptoticStructure (X := X) C (lpBasis p n)) :
    ∀ n : ℕ, 1 ≤ n → InWeakStarAsymptoticStructureExact (X := X) (lpBasis p n) := by
  intro m hm
  rw [inWeakStarAsymptoticStructureExact_iff, inWeakStarAsymptoticStructure_iff]
  exact asymptotic_lp_exact_engine
    (E := StrongDual ℝ X)
    (AsymptoticConvexity.weakStarCofSubspaces ℝ X)
    (AsymptoticConvexity.top_mem_weakStarCofSubspaces ℝ X)
    (fun {_n} x ↦ IsWeakStarNullUnrootedTree x)
    (fun {_n} x {_T} φ hx ↦ φ.isWeakStarNullUnrootedTree_comp hx)
    (fun {_n _F} _ _ K e k hk acc ↦ WeakStarAsymptoticGame (X := X) K e k hk acc)
    (fun K e h0 acc ↦ weakStarAsymptoticGame_zero h0 acc)
    (fun K e k hk acc ↦ weakStarAsymptoticGame_succ hk acc)
    (fun hG ↦ exists_tree_of_inWeakStarAsymptoticStructure
      (inWeakStarAsymptoticStructure_iff.mpr hG))
    (fun he he_norm htree ↦ inWeakStarAsymptoticStructure_iff.mp
      (inWeakStarAsymptoticStructure_of_exists_tree le_rfl he he_norm htree))
    p hC
    (fun n hn ↦ inWeakStarAsymptoticStructure_iff.mp (hIn n hn))
    m hm

/-- **Lemma 1.4 (weak constant optimization for `ℓ_p^n`)**: for a Banach space `X` with separable
dual `StrongDual ℝ X` and `1 ≤ p ≤ ∞`, if there exists `C ≥ 1` such that `ℓ_p^n` belongs to the
`n`-th weak asymptotic structure of `X` up to `C` for all `n ≥ 1`, then `ℓ_p^n` belongs to the
exact `n`-th weak asymptotic structure of `X` for all `n ≥ 1`. -/
theorem inWeakAsymptoticStructureExact_lp_of_bounded {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace (StrongDual ℝ X)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ} (hC : 1 ≤ C)
    (hIn : ∀ n : ℕ, 1 ≤ n → InWeakAsymptoticStructure (X := X) C (lpBasis p n)) :
    ∀ n : ℕ, 1 ≤ n → InWeakAsymptoticStructureExact (X := X) (lpBasis p n) := by
  intro m hm
  rw [inWeakAsymptoticStructureExact_iff, inWeakAsymptoticStructure_iff]
  exact asymptotic_lp_exact_engine
    (E := X)
    (AsymptoticConvexity.cofSubspaces ℝ X)
    (AsymptoticConvexity.top_mem_cofSubspaces ℝ X)
    (fun {_n} x ↦ IsWeakNullUnrootedTree x)
    (fun {_n} x {_T} φ hx ↦ φ.isWeakNullUnrootedTree_comp hx)
    (fun {_n _F} _ _ K e k hk acc ↦ WeakAsymptoticGame (X := X) K e k hk acc)
    (fun K e h0 acc ↦ weakAsymptoticGame_zero h0 acc)
    (fun K e k hk acc ↦ weakAsymptoticGame_succ hk acc)
    (fun hG ↦ exists_tree_of_inWeakAsymptoticStructure
      (inWeakAsymptoticStructure_iff.mpr hG))
    (fun he he_norm htree ↦ inWeakAsymptoticStructure_iff.mp
      (inWeakAsymptoticStructure_of_exists_tree le_rfl he he_norm htree))
    p hC
    (fun n hn ↦ inWeakAsymptoticStructure_iff.mp (hIn n hn))
    m hm

end Lemma14

end Papers.arxiv_2104_10494

end
