module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill Ivanov, Rüdiger Urbanke, "On the
   efficiency of polar-like decoding for symmetric codes", arXiv:2104.06084 (v4),
   https://arxiv.org/abs/2104.06084. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2104_06084.ListDecodingBound
public import TauCeti.Combinatorics.Network.Flow
public import TauCeti.InformationTheory.Coding.ParityExtension

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Topology.Order.IntermediateValue

/-!
# Source Discrepancy Counterexamples and Repaired Statements for `arXiv:2104.06084v4`

This module formalizes concrete counterexamples and repaired statements for three statement
discrepancies in Kirill Ivanov and Rüdiger Urbanke, *"On the efficiency of polar-like decoding
for symmetric codes"*, `arXiv:2104.06084v4`:

1. **Extended narrow-sense BCH parity-check index range** (`background.tex`, Section "Background",
   subsection "Extended BCH codes"): the parity-check matrix is written as $H_{j,i} = \alpha_i^j$
   for $0 \le i < 2^m$ and $0 \le j < \delta - 1$ with distinct $\alpha_i \in \mathbb{F}_{2^m}^*$,
   followed by adding an overall parity-check symbol. First, $|\mathbb{F}_{2^m}^*| = 2^m - 1 < 2^m$
   for $m \ne 0$, so $2^m$ distinct nonzero elements do not exist. Second, including $j = 0$
   already enforces zero coordinate sum on the unextended code; appending an overall parity-check
   bit forces every codeword $w$ (for $\delta \ge 2$) to vanish at $0$, breaking affine and
   translation invariance at $(m, \delta) = (3, 3)$. Shifting the exponent range to
   $1 \le j \le \delta - 1$ restores full $GA_1(2^m)$ affine invariance and yields codewords
   nonzero at $0$.
2. **Bipartite flow network capacities and biregular subgraph selection** (`fulsim.tex`, Section
   "Fully symmetric codes", subsection "Proof of Proposition for monomial codes"): for $(m, l) =
   (4, 2)$ and $j = 1$, the stated source-to-left capacities $\mathrm{lcm}(l, m)/l = 2$ and
   right-to-sink capacities $m = 4$ permit an integral flow of value $6 > 4 = 2 \cdot
   \mathrm{lcm}(2, 4)/2$. Moreover, even after correcting the source-to-left capacities to
   $j \cdot (\mathrm{lcm}(l, m)/m) = 1$ and right-to-sink capacities to $l = 2$, the maximum flow
   value is $4$ and is attained by an integral flow supported on $4$ right vertices with net flow
   $1 \notin \{0, 2\}$, so the induced support is not $(\cdot, 2)$-biregular unless an
   all-or-nothing right-vertex constraint is imposed.
3. **List-size exponent block length** (`background.tex`, Section "Background", subsection
   "Decoding efficiency"): the list-decoding lower bound for $\mathcal{C}^{(-)}$ uses the parent
   block length $n = 2^m$ in $2^{n(R(\mathcal{C}^{(-)}) - I(W^{(-)}))}$ instead of the
   half-length $n/2 = 2^{m-1}$. At $m = 2$ ($n = 4$), a binary symmetric channel $W$ with
   $I(W^{(-)}) = 1/8$ and the rate-$1$ code $\mathcal{C} = \top$ satisfy $R(\mathcal{C}^{(-)}) = 1
   > 1/8$, while the full-codebook list decoder on $\mathcal{C}^{(-)}$ of size $L = 4 = 2^{n/2}$
   achieves zero error with $4 < 2^{7/2} = 2^{4(1 - 1/8)}$.

## Main declarations

- Section 1 (Extended narrow-sense BCH codes):
  `card_units_galoisField_two_pow_lt`, `not_injective_fin_two_pow_units_galoisField`,
  `unitsOptionEquiv`, `unitsOptionEquiv_def`, `unitsOptionEquiv_none`, `unitsOptionEquiv_some`,
  `unitsOptionEquiv_symm_zero`, `unitsOptionEquiv_symm_units`, `bchSyndromeMap`,
  `bchSyndromeMap_def`, `bchSyndromeMap_apply`, `bchPaperUnextended`, `bchPaperUnextended_def`,
  `mem_bchPaperUnextended_iff`, `bchPaperExtended`, `bchPaperExtended_def`,
  `mem_bchPaperExtended_iff`, `bchPaperExtended_apply_zero_eq_zero`,
  `exists_not_affineInvariant_bchPaperExtended_three`, `bchRepairedUnextended`,
  `bchRepairedUnextended_def`, `mem_bchRepairedUnextended_iff`, `bchRepairedExtended`,
  `bchRepairedExtended_def`, `mem_bchRepairedExtended_iff`, `bchRepairedExtended_affineInvariant`,
  `exists_mem_bchRepairedExtended_nonzero_at_zero`.
- Section 2 (Bipartite flow network capacities): `BipartiteFlowVert`, `flowSource`, `flowLeft`,
  `flowRight`, `flowSink`, `BipartiteFlowEdge`, `BipartiteFlowEdge_def`,
  `decidableRelBipartiteFlowEdge`, `BipartiteFlowHom`, `srcLeftArrow`, `leftRightArrow`,
  `rightSinkArrow`, `mkBipartiteAssign`, `mkBipartiteAssign_def`, `mkBipartiteAssign_srcLeftArrow`,
  `mkBipartiteAssign_leftRightArrow`, `mkBipartiteAssign_rightSinkArrow`, `bipartitePaperCap`,
  `bipartitePaperCap_def`, `bipartiteFixedCap`, `bipartiteFixedCap_def`, `rightFlowOut`,
  `rightFlowOut_def`, `rightFlowOut_apply`, `rightFlowSupport`, `rightFlowSupport_def`,
  `mem_rightFlowSupport_iff`, `activeBipartiteEdges`, `activeBipartiteEdges_def`,
  `mem_activeBipartiteEdges_iff`, `IsBiregularFlowSupport`, `isBiregularFlowSupport_def`,
  `isBiregularFlowSupport_iff`, `bipartiteFixedCap_flow_val_le_four`,
  `exists_paper_flow_exceeds_target_four_two`, `exists_integral_maxFlow_non_biregular_four_two`,
  `exists_biregular_integral_flow_four_two`.
- Section 3 (List-decoding exponent block length): `zmodTwoEquivBool`, `zmodTwoEquivBool_def`,
  `zmodTwoEquivBool_zero`, `zmodTwoEquivBool_one`, `zmodTwoEquivBool_symm_false`,
  `zmodTwoEquivBool_symm_true`, `bscZMod2`, `bscZMod2_def`, `bscZMod2_apply`,
  `toReal_bscZMod2_apply`, `isBMSChannel_bscZMod2`,
  `symChannelMutualInfo_arikanMinus_bscZMod2`,
  `exists_bscZMod2_arikanMinus_mutualInfo_eq_one_eighth`, `minusLinearMap`, `minusLinearMap_def`,
  `minusLinearMap_apply`, `minusCode`, `minusCode_def`, `mem_minusCode_iff`, `fullListDecoder`,
  `fullListDecoder_def`, `fullListDecoder_decode`, `fullListDecoder_listSize`,
  `avgListError_fullListDecoder`, `exists_zero_error_list_decoder_lt_paper_bound`.

## Source correspondence

- `background.tex` (Section "Background", subsections "Extended BCH
  codes", "List and permutation decoding", and "Decoding efficiency").
- `fulsim.tex` (Section "Fully symmetric codes", subsection
  "Proof of Proposition for monomial codes", and `subgraph.tex`).

## Formalization notes

See `Papers/arxiv_2104_06084/README.md` (`## Formalization Notes`) for full prose documentation
of the three compiled-source discrepancies formalized in this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2104_06084

/-! ### Section 1: Extended narrow-sense BCH parity-check index range -/

section ExtendedBCH

/-- For every nonzero extension degree `m`, the multiplicative group `(GaloisField 2 m)ˣ` has
cardinality `2 ^ m - 1 < 2 ^ m`. -/
theorem card_units_galoisField_two_pow_lt (m : ℕ) [Fintype (GaloisField 2 m)ˣ] (hm : m ≠ 0) :
    Fintype.card (GaloisField 2 m)ˣ < 2 ^ m := by
  rw [← Nat.card_eq_fintype_card, Nat.card_units, GaloisField.card 2 m hm]
  exact Nat.sub_lt (Nat.two_pow_pos m) Nat.zero_lt_one

/-- For every nonzero extension degree `m`, there is no injective map from `Fin (2 ^ m)` into
`(GaloisField 2 m)ˣ`. -/
theorem not_injective_fin_two_pow_units_galoisField (m : ℕ) (hm : m ≠ 0)
    (f : Fin (2 ^ m) → (GaloisField 2 m)ˣ) : ¬Function.Injective f := by
  let _ : Fintype (GaloisField 2 m)ˣ := Fintype.ofFinite (GaloisField 2 m)ˣ
  intro hf
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin] at hcard
  exact (card_units_galoisField_two_pow_lt m hm).not_ge hcard

/-- Canonical bijection between `Option (GaloisField 2 m)ˣ` and `GaloisField 2 m`, sending `none`
to `0` and `some u` to `u.1`. -/
def unitsOptionEquiv (m : ℕ) : Option (GaloisField 2 m)ˣ ≃ GaloisField 2 m where
  toFun o := o.elim 0 Units.val
  invFun x := by
    classical
    exact if hx : x = 0 then none else some (Units.mk0 x hx)
  left_inv o := by
    classical
    cases o with
    | none => simp
    | some u => simp [u.ne_zero]
  right_inv x := by
    classical
    by_cases hx : x = 0 <;> simp [hx]

/-- Definitional unfolding of `unitsOptionEquiv`. -/
lemma unitsOptionEquiv_def (m : ℕ) :
    unitsOptionEquiv m =
      { toFun := fun o ↦ o.elim 0 Units.val
        invFun := fun x ↦ by
          classical
          exact if hx : x = 0 then none else some (Units.mk0 x hx)
        left_inv := fun o ↦ by
          classical
          cases o with
          | none => simp
          | some u => simp [u.ne_zero]
        right_inv := fun x ↦ by
          classical
          by_cases hx : x = 0 <;> simp [hx] } := rfl

/-- `unitsOptionEquiv m` maps `none` to `0`. -/
@[simp, grind =]
theorem unitsOptionEquiv_none (m : ℕ) : unitsOptionEquiv m none = 0 := rfl

/-- `unitsOptionEquiv m` maps `some u` to `u.1`. -/
@[simp, grind =]
theorem unitsOptionEquiv_some (m : ℕ) (u : (GaloisField 2 m)ˣ) :
    unitsOptionEquiv m (some u) = u.1 := rfl

/-- `(unitsOptionEquiv m).symm` maps `0` to `none`. -/
@[simp, grind =]
theorem unitsOptionEquiv_symm_zero (m : ℕ) : (unitsOptionEquiv m).symm 0 = none := by
  classical
  change (if hx : (0 : GaloisField 2 m) = 0 then none else some (Units.mk0 0 hx)) = none
  simp

/-- `(unitsOptionEquiv m).symm` maps a unit value `u.1` to `some u`. -/
@[simp, grind =]
theorem unitsOptionEquiv_symm_units (m : ℕ) (u : (GaloisField 2 m)ˣ) :
    (unitsOptionEquiv m).symm u.1 = some u := by
  classical
  change (if hx : u.1 = 0 then none else some (Units.mk0 u.1 hx)) = some u
  simp [u.ne_zero]

/-- Syndrome evaluation `ZMod 2`-linear map for narrow-sense BCH codes with exponent shift
`offset`. -/
def bchSyndromeMap (m δ offset : ℕ) [Fintype (GaloisField 2 m)ˣ] :
    ((GaloisField 2 m)ˣ → ZMod 2) →ₗ[ZMod 2] (Fin (δ - 1) → GaloisField 2 m) where
  toFun w j :=
    ∑ u : (GaloisField 2 m)ˣ,
      algebraMap (ZMod 2) (GaloisField 2 m) (w u) * (u : GaloisField 2 m) ^ (j.1 + offset)
  map_add' w₁ w₂ := by
    ext j
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' a w := by
    ext j
    simp [Algebra.smul_def, mul_assoc, Finset.mul_sum]

/-- Definitional unfolding of `bchSyndromeMap`. -/
lemma bchSyndromeMap_def (m δ offset : ℕ) [Fintype (GaloisField 2 m)ˣ] :
    bchSyndromeMap m δ offset =
      { toFun := fun w j ↦
          ∑ u : (GaloisField 2 m)ˣ,
            algebraMap (ZMod 2) (GaloisField 2 m) (w u) * (u : GaloisField 2 m) ^ (j.1 + offset)
        map_add' := fun w₁ w₂ ↦ by ext j; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun a w ↦ by ext j; simp [Algebra.smul_def, mul_assoc, Finset.mul_sum] } :=
  rfl

/-- Pointwise evaluation of `bchSyndromeMap m δ offset`. -/
@[simp, grind =]
theorem bchSyndromeMap_apply (m δ offset : ℕ) [Fintype (GaloisField 2 m)ˣ]
    (w : (GaloisField 2 m)ˣ → ZMod 2) (j : Fin (δ - 1)) :
    bchSyndromeMap m δ offset w j =
      ∑ u : (GaloisField 2 m)ˣ,
        algebraMap (ZMod 2) (GaloisField 2 m) (w u) * (u : GaloisField 2 m) ^ (j.1 + offset) :=
  rfl

/-- Unextended narrow-sense BCH code with the source's exponent range `0 ≤ j < δ - 1` on
`(GaloisField 2 m)ˣ`. -/
def bchPaperUnextended (m δ : ℕ) : TauCeti.LinearCode (ZMod 2) (GaloisField 2 m)ˣ :=
  let _ : Fintype (GaloisField 2 m)ˣ := Fintype.ofFinite (GaloisField 2 m)ˣ
  LinearMap.ker (bchSyndromeMap m δ 0)

/-- Definitional unfolding of `bchPaperUnextended`. -/
lemma bchPaperUnextended_def (m δ : ℕ) [inst : Fintype (GaloisField 2 m)ˣ] :
    bchPaperUnextended m δ = LinearMap.ker (bchSyndromeMap m δ 0) := by
  dsimp [bchPaperUnextended]
  rw [Subsingleton.elim (Fintype.ofFinite (GaloisField 2 m)ˣ) inst]

/-- Membership characterization for `bchPaperUnextended`. -/
@[simp, grind =]
theorem mem_bchPaperUnextended_iff (m δ : ℕ) [Fintype (GaloisField 2 m)ˣ]
    {w : (GaloisField 2 m)ˣ → ZMod 2} :
    w ∈ bchPaperUnextended m δ ↔
      ∀ j : Fin (δ - 1),
        ∑ u : (GaloisField 2 m)ˣ,
          algebraMap (ZMod 2) (GaloisField 2 m) (w u) * (u : GaloisField 2 m) ^ j.1 = 0 := by
  rw [bchPaperUnextended_def, LinearMap.mem_ker, funext_iff]
  simp

/-- Extended narrow-sense BCH code obtained by appending an overall parity-check bit at `0` to
`bchPaperUnextended m δ`. -/
def bchPaperExtended (m δ : ℕ) : TauCeti.LinearCode (ZMod 2) (GaloisField 2 m) :=
  let _ : Fintype (GaloisField 2 m)ˣ := Fintype.ofFinite (GaloisField 2 m)ˣ
  TauCeti.reindex (TauCeti.parityExtension (bchPaperUnextended m δ)) (unitsOptionEquiv m).symm

/-- Definitional unfolding of `bchPaperExtended`. -/
lemma bchPaperExtended_def (m δ : ℕ) [inst : Fintype (GaloisField 2 m)ˣ] :
    bchPaperExtended m δ =
      TauCeti.reindex (TauCeti.parityExtension (bchPaperUnextended m δ))
        (unitsOptionEquiv m).symm := by
  dsimp [bchPaperExtended]
  rw [Subsingleton.elim (Fintype.ofFinite (GaloisField 2 m)ˣ) inst]

/-- Membership characterization for `bchPaperExtended`. -/
@[simp, grind =]
theorem mem_bchPaperExtended_iff (m δ : ℕ) [Fintype (GaloisField 2 m)]
    [Fintype (GaloisField 2 m)ˣ] {w : GaloisField 2 m → ZMod 2} :
    w ∈ bchPaperExtended m δ ↔
      (∑ x : GaloisField 2 m, w x = 0) ∧
        ∀ j : Fin (δ - 1),
          ∑ u : (GaloisField 2 m)ˣ,
            algebraMap (ZMod 2) (GaloisField 2 m) (w u.1) * (u : GaloisField 2 m) ^ j.1 = 0 := by
  rw [bchPaperExtended_def, TauCeti.mem_reindex]
  constructor
  · rintro ⟨y, hy, hyw⟩
    have hy_eq : ∀ o : Option (GaloisField 2 m)ˣ, y o = w (unitsOptionEquiv m o) := fun o ↦ by
      simpa using hyw (unitsOptionEquiv m o)
    obtain ⟨hyC, hysum⟩ := TauCeti.mem_parityExtension.mp hy
    refine ⟨?_, ?_⟩
    · rw [← Equiv.sum_comp (unitsOptionEquiv m) w]
      simpa [hy_eq] using hysum
    · have hcomp : (y ∘ some) = fun u : (GaloisField 2 m)ˣ ↦ w u.1 := by
        ext u
        simp [hy_eq]
      rw [hcomp] at hyC
      exact (mem_bchPaperUnextended_iff m δ).mp hyC
  · rintro ⟨hsum, hcheck⟩
    refine ⟨fun o ↦ w (unitsOptionEquiv m o), TauCeti.mem_parityExtension.mpr ⟨?_, ?_⟩, ?_⟩
    · exact (mem_bchPaperUnextended_iff m δ).mpr hcheck
    · rw [Equiv.sum_comp (unitsOptionEquiv m) w]
      exact hsum
    · intro x
      simp

/-- For `2 ≤ δ`, the `j = 0` check forces every codeword in `bchPaperExtended m δ` to vanish at
`0`. -/
theorem bchPaperExtended_apply_zero_eq_zero {m δ : ℕ} (hδ : 2 ≤ δ)
    {w : GaloisField 2 m → ZMod 2} (hw : w ∈ bchPaperExtended m δ) : w 0 = 0 := by
  let _ : Fintype (GaloisField 2 m) := Fintype.ofFinite (GaloisField 2 m)
  let _ : Fintype (GaloisField 2 m)ˣ := Fintype.ofFinite (GaloisField 2 m)ˣ
  obtain ⟨hsum, hcheck⟩ := (mem_bchPaperExtended_iff m δ).mp hw
  have h0 := hcheck ⟨0, by omega⟩
  simp only [pow_zero, mul_one, ← map_sum] at h0
  have hunits : ∑ u : (GaloisField 2 m)ˣ, w u.1 = 0 :=
    (algebraMap (ZMod 2) (GaloisField 2 m)).injective (by simpa using h0)
  rw [← Equiv.sum_comp (unitsOptionEquiv m) w, Fintype.sum_option, unitsOptionEquiv_none] at hsum
  simpa [hunits] using hsum

private lemma exists_ne_zero_ne_one_galoisField_two_three :
    ∃ u : GaloisField 2 3, u ≠ 0 ∧ u ≠ 1 := by
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  classical
  by_contra h
  push Not at h
  have hsub :
      (Finset.univ : Finset (GaloisField 2 3)) ⊆ ({0, 1} : Finset (GaloisField 2 3)) := by
    intro x _
    by_cases hx0 : x = 0
    · simp [hx0]
    · simp [h x hx0]
  have hcard : Fintype.card (GaloisField 2 3) ≤ 2 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have h8 : Fintype.card (GaloisField 2 3) = 8 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
    norm_num
  omega

private lemma sum_univ_galoisField_two_three :
    let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
    (∑ x : GaloisField 2 3, x) = 0 := by
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  obtain ⟨u, hu0, hu1⟩ := exists_ne_zero_ne_one_galoisField_two_three
  have hmul : ∑ x : GaloisField 2 3, u * x = ∑ x : GaloisField 2 3, x :=
    Equiv.sum_comp (Equiv.mulLeft₀ u hu0) id
  rw [← Finset.mul_sum] at hmul
  have hsub : (u - 1) * ∑ x : GaloisField 2 3, x = 0 := by linear_combination hmul
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hu1)

private lemma exists_affinePlane_galoisField_two_three :
    ∃ A : Finset (GaloisField 2 3),
      (0 : GaloisField 2 3) ∈ A ∧ A.card = 4 ∧
        (∑ x ∈ A, x) = 0 ∧ (∑ x ∈ A, x ^ 2) = 0 := by
  classical
  obtain ⟨u, hu0, hu1⟩ := exists_ne_zero_ne_one_galoisField_two_three
  have h2 : (2 : GaloisField 2 3) = 0 := CharP.cast_eq_zero (GaloisField 2 3) 2
  have h01 : (0 : GaloisField 2 3) ≠ 1 := zero_ne_one
  have h0u : (0 : GaloisField 2 3) ≠ u := hu0.symm
  have h01u : (0 : GaloisField 2 3) ≠ 1 + u := by
    intro h
    exact hu1 (by linear_combination -h - h2)
  have h1u : (1 : GaloisField 2 3) ≠ u := hu1.symm
  have h11u : (1 : GaloisField 2 3) ≠ 1 + u := by
    intro h
    exact hu0 (by linear_combination -h)
  have hu1u : u ≠ 1 + u := by
    intro h
    exact one_ne_zero (by linear_combination -h)
  refine ⟨{0, 1, u, 1 + u}, by simp, ?_, ?_, ?_⟩
  · simp [h01, h0u, h01u, h1u, h11u, hu1u]
  · simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h0u, h01u,
      h1u, h11u, hu1u, or_self, not_false_eq_true, Finset.sum_singleton]
    have hlin : (0 : GaloisField 2 3) + (1 + (u + (1 + u))) = 2 * (1 + u) := by ring
    rw [hlin, h2, zero_mul]
  · simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h0u, h01u,
      h1u, h11u, hu1u, or_self, not_false_eq_true, Finset.sum_singleton]
    have hsq : (0 : GaloisField 2 3) ^ 2 + (1 ^ 2 + (u ^ 2 + (1 + u) ^ 2)) =
        2 * (1 + u + u ^ 2) := by ring
    rw [hsq, h2, zero_mul]

/-- At `m = 3, δ = 3`, `bchPaperExtended 3 3` is not translation-invariant (and hence not
affine-invariant): translating a codeword supported outside a 2-dimensional `ZMod 2`-subspace
produces a word nonzero at `0`. -/
theorem exists_not_affineInvariant_bchPaperExtended_three :
    ∃ w ∈ bchPaperExtended 3 3, ∃ b : GaloisField 2 3,
      (fun x ↦ w (x + b)) ∉ bchPaperExtended 3 3 := by
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  let _ : Fintype (GaloisField 2 3)ˣ := Fintype.ofFinite (GaloisField 2 3)ˣ
  classical
  obtain ⟨A, h0A, hcardA, hsumA, _⟩ := exists_affinePlane_galoisField_two_three
  let Ac : Finset (GaloisField 2 3) := Finset.univ.filter fun x ↦ x ∉ A
  have h8 : Fintype.card (GaloisField 2 3) = 8 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
    norm_num
  have hpart : A.card + Ac.card = 8 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun x : GaloisField 2 3 ↦ x ∈ A)
    have hfilt : Finset.univ.filter (fun x : GaloisField 2 3 ↦ x ∈ A) = A := by
      ext x
      simp
    rw [hfilt, Finset.card_univ, h8] at h1
    exact h1
  have hcardAc : Ac.card = 4 := by omega
  have hsumAc : (∑ x ∈ Ac, x) = 0 := by
    have h1 := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun x : GaloisField 2 3 ↦ x ∈ A) (f := fun x : GaloisField 2 3 ↦ x)
    have hfilt : Finset.univ.filter (fun x : GaloisField 2 3 ↦ x ∈ A) = A := by
      ext x
      simp
    rw [hfilt, hsumA, zero_add] at h1
    simpa [Subsingleton.elim (Fintype.ofFinite (GaloisField 2 3)) ‹_›] using
      h1.trans sum_univ_galoisField_two_three
  let w : GaloisField 2 3 → ZMod 2 := fun x ↦ if x ∈ Ac then 1 else 0
  have h0Ac : (0 : GaloisField 2 3) ∉ Ac := by simp [Ac, h0A]
  have hw0 : w 0 = 0 := by simp [w, h0Ac]
  have hw_mem : w ∈ bchPaperExtended 3 3 := by
    rw [mem_bchPaperExtended_iff]
    refine ⟨?_, ?_⟩
    · have hsum_w : (∑ x : GaloisField 2 3, w x) = (Ac.card : ZMod 2) := by
        simp [w]
      rw [hsum_w, hcardAc]
      decide
    · intro j
      fin_cases j
      · simp only [pow_zero, mul_one, ← map_sum]
        have hu_sum : (∑ u : (GaloisField 2 3)ˣ, w u.1) = ∑ x : GaloisField 2 3, w x := by
          rw [← Equiv.sum_comp (unitsOptionEquiv 3) w, Fintype.sum_option, unitsOptionEquiv_none,
            hw0, zero_add]
          rfl
        have hsum_w : (∑ x : GaloisField 2 3, w x) = (Ac.card : ZMod 2) := by
          simp [w]
        rw [hu_sum, hsum_w, hcardAc]
        have hz : ((4 : ℕ) : ZMod 2) = 0 := by decide
        rw [hz, map_zero]
      · simp only [pow_one]
        have hu_sum :
            (∑ u : (GaloisField 2 3)ˣ, algebraMap (ZMod 2) (GaloisField 2 3) (w u.1) * u.1) =
              ∑ x : GaloisField 2 3, algebraMap (ZMod 2) (GaloisField 2 3) (w x) * x := by
          rw [← Equiv.sum_comp (unitsOptionEquiv 3)
            (fun x ↦ algebraMap (ZMod 2) (GaloisField 2 3) (w x) * x), Fintype.sum_option,
            unitsOptionEquiv_none, hw0, map_zero, zero_mul, zero_add]
          rfl
        have hfilter :
            (∑ x : GaloisField 2 3, algebraMap (ZMod 2) (GaloisField 2 3) (w x) * x) =
              ∑ x ∈ Ac, x := by
          have hterm : ∀ x : GaloisField 2 3,
              algebraMap (ZMod 2) (GaloisField 2 3) (w x) * x = if x ∈ Ac then x else 0 := by
            intro x
            by_cases hx : x ∈ Ac <;> simp [w, hx]
          simp_rw [hterm]
          simp
        rw [hu_sum, hfilter, hsumAc]
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < Ac.card)
  refine ⟨w, hw_mem, b, fun hshift ↦ ?_⟩
  have hzero := bchPaperExtended_apply_zero_eq_zero (by decide : 2 ≤ 3) hshift
  simp [w, hb] at hzero

/-- Repaired unextended narrow-sense BCH code with exponent range `1 ≤ j ≤ δ - 1` on
`(GaloisField 2 m)ˣ`. -/
def bchRepairedUnextended (m δ : ℕ) : TauCeti.LinearCode (ZMod 2) (GaloisField 2 m)ˣ :=
  let _ : Fintype (GaloisField 2 m)ˣ := Fintype.ofFinite (GaloisField 2 m)ˣ
  LinearMap.ker (bchSyndromeMap m δ 1)

/-- Definitional unfolding of `bchRepairedUnextended`. -/
lemma bchRepairedUnextended_def (m δ : ℕ) [inst : Fintype (GaloisField 2 m)ˣ] :
    bchRepairedUnextended m δ = LinearMap.ker (bchSyndromeMap m δ 1) := by
  dsimp [bchRepairedUnextended]
  rw [Subsingleton.elim (Fintype.ofFinite (GaloisField 2 m)ˣ) inst]

/-- Membership characterization for `bchRepairedUnextended`. -/
@[simp, grind =]
theorem mem_bchRepairedUnextended_iff (m δ : ℕ) [Fintype (GaloisField 2 m)ˣ]
    {w : (GaloisField 2 m)ˣ → ZMod 2} :
    w ∈ bchRepairedUnextended m δ ↔
      ∀ j : Fin (δ - 1),
        ∑ u : (GaloisField 2 m)ˣ,
          algebraMap (ZMod 2) (GaloisField 2 m) (w u) * (u : GaloisField 2 m) ^ (j.1 + 1) = 0 := by
  rw [bchRepairedUnextended_def, LinearMap.mem_ker, funext_iff]
  simp

/-- Repaired extended narrow-sense BCH code obtained by appending an overall parity-check bit at
`0` to `bchRepairedUnextended m δ`. -/
def bchRepairedExtended (m δ : ℕ) : TauCeti.LinearCode (ZMod 2) (GaloisField 2 m) :=
  let _ : Fintype (GaloisField 2 m)ˣ := Fintype.ofFinite (GaloisField 2 m)ˣ
  TauCeti.reindex (TauCeti.parityExtension (bchRepairedUnextended m δ)) (unitsOptionEquiv m).symm

/-- Definitional unfolding of `bchRepairedExtended`. -/
lemma bchRepairedExtended_def (m δ : ℕ) [inst : Fintype (GaloisField 2 m)ˣ] :
    bchRepairedExtended m δ =
      TauCeti.reindex (TauCeti.parityExtension (bchRepairedUnextended m δ))
        (unitsOptionEquiv m).symm := by
  dsimp [bchRepairedExtended]
  rw [Subsingleton.elim (Fintype.ofFinite (GaloisField 2 m)ˣ) inst]

/-- Membership characterization for `bchRepairedExtended`. -/
@[simp, grind =]
theorem mem_bchRepairedExtended_iff (m δ : ℕ) [Fintype (GaloisField 2 m)]
    {w : GaloisField 2 m → ZMod 2} :
    w ∈ bchRepairedExtended m δ ↔
      (∑ x : GaloisField 2 m, w x = 0) ∧
        ∀ j : Fin (δ - 1),
          ∑ x : GaloisField 2 m,
            algebraMap (ZMod 2) (GaloisField 2 m) (w x) * x ^ (j.1 + 1) = 0 := by
  let _ : Fintype (GaloisField 2 m)ˣ := Fintype.ofFinite (GaloisField 2 m)ˣ
  rw [bchRepairedExtended_def, TauCeti.mem_reindex]
  have hsum_eq : ∀ j : Fin (δ - 1),
      (∑ x : GaloisField 2 m, algebraMap (ZMod 2) (GaloisField 2 m) (w x) * x ^ (j.1 + 1)) =
        ∑ u : (GaloisField 2 m)ˣ,
          algebraMap (ZMod 2) (GaloisField 2 m) (w u.1) * (u : GaloisField 2 m) ^ (j.1 + 1) := by
    intro j
    rw [← Equiv.sum_comp (unitsOptionEquiv m)
      (fun x ↦ algebraMap (ZMod 2) (GaloisField 2 m) (w x) * x ^ (j.1 + 1)),
      Fintype.sum_option, unitsOptionEquiv_none, zero_pow (Nat.succ_ne_zero j.1), mul_zero,
      zero_add]
    simp
  constructor
  · rintro ⟨y, hy, hyw⟩
    have hy_eq : ∀ o : Option (GaloisField 2 m)ˣ, y o = w (unitsOptionEquiv m o) := fun o ↦ by
      simpa using hyw (unitsOptionEquiv m o)
    obtain ⟨hyC, hysum⟩ := TauCeti.mem_parityExtension.mp hy
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [← Equiv.sum_comp (unitsOptionEquiv m) w]
      simpa [hy_eq] using hysum
    · have hcomp : (y ∘ some) = fun u : (GaloisField 2 m)ˣ ↦ w u.1 := by
        ext u
        simp [hy_eq]
      rw [hcomp] at hyC
      rw [hsum_eq j]
      exact (mem_bchRepairedUnextended_iff (m := m) (δ := δ)).mp hyC j
  · rintro ⟨hsum, hcheck⟩
    refine ⟨fun o ↦ w (unitsOptionEquiv m o), TauCeti.mem_parityExtension.mpr ⟨?_, ?_⟩, ?_⟩
    · exact (mem_bchRepairedUnextended_iff (m := m) (δ := δ)).mpr fun j ↦
        (hsum_eq j).symm.trans (hcheck j)
    · rw [Equiv.sum_comp (unitsOptionEquiv m) w]
      exact hsum
    · intro x
      simp

/-- The repaired extended narrow-sense BCH code `bchRepairedExtended m δ` is invariant under the
full 1-dimensional general affine group `x ↦ a * x + b` (`a ∈ (GaloisField 2 m)ˣ`,
`b ∈ GaloisField 2 m`). -/
theorem bchRepairedExtended_affineInvariant (m δ : ℕ) (a : (GaloisField 2 m)ˣ)
    (b : GaloisField 2 m) {w : GaloisField 2 m → ZMod 2}
    (hw : w ∈ bchRepairedExtended m δ) :
    (fun x ↦ w (a * x + b)) ∈ bchRepairedExtended m δ := by
  let _ : Fintype (GaloisField 2 m) := Fintype.ofFinite (GaloisField 2 m)
  let _ : Fintype (GaloisField 2 m)ˣ := Fintype.ofFinite (GaloisField 2 m)ˣ
  obtain ⟨hsum, hcheck⟩ := (mem_bchRepairedExtended_iff (m := m) (δ := δ)).mp hw
  let σ : GaloisField 2 m ≃ GaloisField 2 m :=
    (Equiv.mulLeft₀ a.1 a.ne_zero).trans (Equiv.addRight b)
  rw [mem_bchRepairedExtended_iff]
  refine ⟨?_, ?_⟩
  · exact (Equiv.sum_comp σ w).trans hsum
  · intro j
    let r := j.1 + 1
    have hre :
        (∑ x : GaloisField 2 m,
          algebraMap (ZMod 2) (GaloisField 2 m) (w (a * x + b)) * x ^ r) =
        ∑ y : GaloisField 2 m,
          algebraMap (ZMod 2) (GaloisField 2 m) (w y) * (a⁻¹.1 * (y + (-b))) ^ r := by
      rw [← Equiv.sum_comp σ
        (fun y ↦ algebraMap (ZMod 2) (GaloisField 2 m) (w y) * (a⁻¹.1 * (y + (-b))) ^ r)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [σ]
    rw [hre]
    have hexpand : ∀ y : GaloisField 2 m,
        algebraMap (ZMod 2) (GaloisField 2 m) (w y) * (a⁻¹.1 * (y + (-b))) ^ r =
          ∑ k ∈ Finset.range (r + 1),
            (a⁻¹.1 ^ r * (-b) ^ (r - k) * (Nat.choose r k : GaloisField 2 m)) *
              (algebraMap (ZMod 2) (GaloisField 2 m) (w y) * y ^ k) := by
      intro y
      rw [mul_pow, add_pow, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [← Finset.mul_sum]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [pow_zero, mul_one, ← map_sum, hsum, map_zero, mul_zero]
    · have hk_lt : k - 1 < δ - 1 := by
        have hkr : k < r + 1 := Finset.mem_range.mp hk
        omega
      have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk_pos
      have hinner := hcheck ⟨k - 1, hk_lt⟩
      simp only [hk_eq] at hinner
      rw [hinner, mul_zero]

/-- At `m = 3, δ = 3`, `bchRepairedExtended 3 3` contains codewords that are nonzero at `0`. -/
theorem exists_mem_bchRepairedExtended_nonzero_at_zero :
    ∃ w ∈ bchRepairedExtended 3 3, w 0 ≠ 0 := by
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  let _ : Fintype (GaloisField 2 3)ˣ := Fintype.ofFinite (GaloisField 2 3)ˣ
  classical
  obtain ⟨A, h0A, hcardA, hsumA, hsqA⟩ := exists_affinePlane_galoisField_two_three
  let w : GaloisField 2 3 → ZMod 2 := fun x ↦ if x ∈ A then 1 else 0
  refine ⟨w, (mem_bchRepairedExtended_iff (m := 3) (δ := 3)).mpr ⟨?_, ?_⟩, ?_⟩
  · have hsum_w : (∑ x : GaloisField 2 3, w x) = (A.card : ZMod 2) := by
      simp [w]
    rw [hsum_w, hcardA]
    decide
  · intro j
    have hfilter : ∀ e : ℕ,
        (∑ x : GaloisField 2 3, algebraMap (ZMod 2) (GaloisField 2 3) (w x) * x ^ e) =
          ∑ x ∈ A, x ^ e := fun e ↦ by
      have hterm : ∀ x : GaloisField 2 3,
          algebraMap (ZMod 2) (GaloisField 2 3) (w x) * x ^ e =
            if x ∈ A then x ^ e else 0 := fun x ↦ by
        by_cases hx : x ∈ A <;> simp [w, hx]
      simp_rw [hterm]
      simp
    fin_cases j
    · have h1 := hfilter 1
      simp only [pow_one] at h1
      simpa [h1] using hsumA
    · simpa [hfilter 2] using hsqA
  · simp [w, h0A]

end ExtendedBCH

/-! ### Section 2: Bipartite flow network capacities and biregular subgraph selection -/

section BipartiteFlow

/-- Vertex type of the bipartite flow network on `m` left vertices and `l`-element subsets of
`Fin m` as right vertices, together with a source and a sink. -/
abbrev BipartiteFlowVert (m l : ℕ) : Type :=
  Unit ⊕ Fin m ⊕ {S : Finset (Fin m) // S.card = l} ⊕ Unit

/-- Source vertex of the bipartite flow network. -/
abbrev flowSource (m l : ℕ) : BipartiteFlowVert m l := Sum.inl ()

/-- Left vertex corresponding to variable index `i : Fin m`. -/
abbrev flowLeft {m l : ℕ} (i : Fin m) : BipartiteFlowVert m l := Sum.inr (Sum.inl i)

/-- Right vertex corresponding to an `l`-element subset `S` of `Fin m`. -/
abbrev flowRight {m l : ℕ} (S : {S : Finset (Fin m) // S.card = l}) : BipartiteFlowVert m l :=
  Sum.inr (Sum.inr (Sum.inl S))

/-- Sink vertex of the bipartite flow network. -/
abbrev flowSink (m l : ℕ) : BipartiteFlowVert m l := Sum.inr (Sum.inr (Sum.inr ()))

/-- Directed adjacency relation of the bipartite flow network. -/
def BipartiteFlowEdge (m l : ℕ) (x y : BipartiteFlowVert m l) : Prop :=
  match x, y with
  | Sum.inl (), Sum.inr (Sum.inl _) => True
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (Sum.inl S)) => i ∈ S.1
  | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr (Sum.inr (Sum.inr ())) => True
  | _, _ => False

/-- Definitional unfolding of `BipartiteFlowEdge`. -/
lemma BipartiteFlowEdge_def (m l : ℕ) (x y : BipartiteFlowVert m l) :
    BipartiteFlowEdge m l x y =
      match x, y with
      | Sum.inl (), Sum.inr (Sum.inl _) => True
      | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (Sum.inl S)) => i ∈ S.1
      | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr (Sum.inr (Sum.inr ())) => True
      | _, _ => False := rfl

/-- Decidability of `BipartiteFlowEdge m l`. -/
instance decidableRelBipartiteFlowEdge (m l : ℕ) : DecidableRel (BipartiteFlowEdge m l) :=
  fun x y ↦ match x, y with
  | Sum.inl (), Sum.inr (Sum.inl _) => isTrue trivial
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (Sum.inl S)) => inferInstanceAs (Decidable (i ∈ S.1))
  | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr (Sum.inr (Sum.inr ())) => isTrue trivial
  | Sum.inl (), Sum.inl ()
  | Sum.inl (), Sum.inr (Sum.inr _)
  | Sum.inr (Sum.inl _), Sum.inl ()
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _)
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr (Sum.inr _))
  | Sum.inr (Sum.inr (Sum.inl _)), Sum.inl ()
  | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr (Sum.inl _)
  | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr (Sum.inr (Sum.inl _))
  | Sum.inr (Sum.inr (Sum.inr ())), _ => isFalse not_false

/-- Arrow family of the bipartite flow network. -/
abbrev BipartiteFlowHom (m l : ℕ) (x y : BipartiteFlowVert m l) : Type :=
  PLift (BipartiteFlowEdge m l x y)

/-- Source-to-left arrow for `i : Fin m`. -/
abbrev srcLeftArrow {m l : ℕ} (i : Fin m) :
    BipartiteFlowHom m l (flowSource m l) (flowLeft i) :=
  PLift.up trivial

/-- Left-to-right internal arrow from `i` to `S` when `i ∈ S.1`. -/
abbrev leftRightArrow {m l : ℕ} (i : Fin m) (S : {S : Finset (Fin m) // S.card = l})
    (h : i ∈ S.1) : BipartiteFlowHom m l (flowLeft i) (flowRight S) :=
  PLift.up h

/-- Right-to-sink arrow for `S`. -/
abbrev rightSinkArrow {m l : ℕ} (S : {S : Finset (Fin m) // S.card = l}) :
    BipartiteFlowHom m l (flowRight S) (flowSink m l) :=
  PLift.up trivial

/-- Construct an integral arrow assignment on `BipartiteFlowHom m l` from values on the three
edge layers. -/
def mkBipartiteAssign {m l : ℕ}
    (srcL : Fin m → ℤ)
    (mid : ∀ (i : Fin m) (S : {S : Finset (Fin m) // S.card = l}), i ∈ S.1 → ℤ)
    (rSink : {S : Finset (Fin m) // S.card = l} → ℤ) :
    TauCeti.Assignment (BipartiteFlowHom m l) ℤ
  | Sum.inl (), Sum.inr (Sum.inl i), _ => srcL i
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (Sum.inl S)), e => mid i S e.down
  | Sum.inr (Sum.inr (Sum.inl S)), Sum.inr (Sum.inr (Sum.inr ())), _ => rSink S
  | Sum.inl (), Sum.inl (), e
  | Sum.inl (), Sum.inr (Sum.inr _), e
  | Sum.inr (Sum.inl _), Sum.inl (), e
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _), e
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr (Sum.inr ())), e
  | Sum.inr (Sum.inr (Sum.inl _)), Sum.inl (), e
  | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr (Sum.inl _), e
  | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr (Sum.inr (Sum.inl _)), e
  | Sum.inr (Sum.inr (Sum.inr ())), _, e => False.elim e.down

/-- Definitional unfolding of `mkBipartiteAssign`. -/
lemma mkBipartiteAssign_def {m l : ℕ}
    (srcL : Fin m → ℤ)
    (mid : ∀ (i : Fin m) (S : {S : Finset (Fin m) // S.card = l}), i ∈ S.1 → ℤ)
    (rSink : {S : Finset (Fin m) // S.card = l} → ℤ) :
    mkBipartiteAssign srcL mid rSink =
      fun {x y} (e : BipartiteFlowHom m l x y) ↦
        match x, y, e with
        | Sum.inl (), Sum.inr (Sum.inl i), _ => srcL i
        | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (Sum.inl S)), e => mid i S e.down
        | Sum.inr (Sum.inr (Sum.inl S)), Sum.inr (Sum.inr (Sum.inr ())), _ => rSink S
        | Sum.inl (), Sum.inl (), e
        | Sum.inl (), Sum.inr (Sum.inr _), e
        | Sum.inr (Sum.inl _), Sum.inl (), e
        | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _), e
        | Sum.inr (Sum.inl _), Sum.inr (Sum.inr (Sum.inr ())), e
        | Sum.inr (Sum.inr (Sum.inl _)), Sum.inl (), e
        | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr (Sum.inl _), e
        | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr (Sum.inr (Sum.inl _)), e
        | Sum.inr (Sum.inr (Sum.inr ())), _, e => False.elim e.down := rfl

/-- Evaluation of `mkBipartiteAssign` on a source-to-left arrow. -/
@[simp, grind =]
theorem mkBipartiteAssign_srcLeftArrow {m l : ℕ}
    (srcL : Fin m → ℤ)
    (mid : ∀ (i : Fin m) (S : {S : Finset (Fin m) // S.card = l}), i ∈ S.1 → ℤ)
    (rSink : {S : Finset (Fin m) // S.card = l} → ℤ) (i : Fin m) :
    mkBipartiteAssign srcL mid rSink (srcLeftArrow i) = srcL i := rfl

/-- Evaluation of `mkBipartiteAssign` on a left-to-right internal arrow. -/
@[simp, grind =]
theorem mkBipartiteAssign_leftRightArrow {m l : ℕ}
    (srcL : Fin m → ℤ)
    (mid : ∀ (i : Fin m) (S : {S : Finset (Fin m) // S.card = l}), i ∈ S.1 → ℤ)
    (rSink : {S : Finset (Fin m) // S.card = l} → ℤ)
    (i : Fin m) (S : {S : Finset (Fin m) // S.card = l}) (h : i ∈ S.1) :
    mkBipartiteAssign srcL mid rSink (leftRightArrow i S h) = mid i S h := rfl

/-- Evaluation of `mkBipartiteAssign` on a right-to-sink arrow. -/
@[simp, grind =]
theorem mkBipartiteAssign_rightSinkArrow {m l : ℕ}
    (srcL : Fin m → ℤ)
    (mid : ∀ (i : Fin m) (S : {S : Finset (Fin m) // S.card = l}), i ∈ S.1 → ℤ)
    (rSink : {S : Finset (Fin m) // S.card = l} → ℤ)
    (S : {S : Finset (Fin m) // S.card = l}) :
    mkBipartiteAssign srcL mid rSink (rightSinkArrow S) = rSink S := rfl

private lemma mkBipartiteAssign_mem_Icc {m l : ℕ}
    {srcL₁ srcL₂ : Fin m → ℤ}
    {mid₁ mid₂ : ∀ (i : Fin m) (S : {S : Finset (Fin m) // S.card = l}), i ∈ S.1 → ℤ}
    {rSink₁ rSink₂ : {S : Finset (Fin m) // S.card = l} → ℤ}
    (hsrc : ∀ i, srcL₁ i ≤ srcL₂ i)
    (hmid : ∀ i S h, mid₁ i S h ≤ mid₂ i S h)
    (hr : ∀ S, rSink₁ S ≤ rSink₂ S) :
    mkBipartiteAssign srcL₁ mid₁ rSink₁ ≤ mkBipartiteAssign srcL₂ mid₂ rSink₂ := by
  intro x y e
  rcases x with ⟨⟩ | i | S | ⟨⟩ <;> rcases y with ⟨⟩ | j | T | ⟨⟩ <;>
    first | exact False.elim e.down | exact hsrc j | exact hmid i T e.down | exact hr S

private lemma zero_le_mkBipartiteAssign {m l : ℕ}
    {srcL : Fin m → ℤ}
    {mid : ∀ (i : Fin m) (S : {S : Finset (Fin m) // S.card = l}), i ∈ S.1 → ℤ}
    {rSink : {S : Finset (Fin m) // S.card = l} → ℤ}
    (hsrc : ∀ i, 0 ≤ srcL i) (hmid : ∀ i S h, 0 ≤ mid i S h) (hr : ∀ S, 0 ≤ rSink S) :
    (0 : TauCeti.Assignment (BipartiteFlowHom m l) ℤ) ≤ mkBipartiteAssign srcL mid rSink := by
  intro x y e
  rcases x with ⟨⟩ | i | S | ⟨⟩ <;> rcases y with ⟨⟩ | j | T | ⟨⟩ <;>
    first | exact False.elim e.down | exact hsrc j | exact hmid i T e.down | exact hr S

private lemma sum_vert_eq {m l : ℕ} (f : BipartiteFlowVert m l → ℤ) :
    (∑ v : BipartiteFlowVert m l, f v) =
      f (flowSource m l) + (∑ i : Fin m, f (flowLeft i)) +
        (∑ S : {S : Finset (Fin m) // S.card = l}, f (flowRight S)) + f (flowSink m l) := by
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  ring

private lemma sum_hom_eq_zero {m l : ℕ} {x y : BipartiteFlowVert m l}
    (h : ¬BipartiteFlowEdge m l x y) (f : TauCeti.Assignment (BipartiteFlowHom m l) ℤ) :
    (∑ e : BipartiteFlowHom m l x y, f e) = 0 := by
  have _ : IsEmpty (BipartiteFlowHom m l x y) := ⟨fun e ↦ h e.down⟩
  exact Fintype.sum_empty _

private lemma sum_hom_of_edge {m l : ℕ} {x y : BipartiteFlowVert m l}
    (h : BipartiteFlowEdge m l x y) (f : TauCeti.Assignment (BipartiteFlowHom m l) ℤ) :
    (∑ e : BipartiteFlowHom m l x y, f e) = f (PLift.up h) := by
  have _ : Unique (BipartiteFlowHom m l x y) := ⟨⟨PLift.up h⟩, fun e ↦ Subsingleton.elim e _⟩
  exact Fintype.sum_unique _

private lemma sum_hom_left_right {m l : ℕ}
    (srcL : Fin m → ℤ)
    (mid : ∀ (i : Fin m) (S : {S : Finset (Fin m) // S.card = l}), i ∈ S.1 → ℤ)
    (rSink : {S : Finset (Fin m) // S.card = l} → ℤ)
    (i : Fin m) (S : {S : Finset (Fin m) // S.card = l}) :
    (∑ e : BipartiteFlowHom m l (flowLeft i) (flowRight S),
      mkBipartiteAssign srcL mid rSink e) = if h : i ∈ S.1 then mid i S h else 0 := by
  by_cases h : i ∈ S.1
  · rw [sum_hom_of_edge (by exact h : BipartiteFlowEdge m l (flowLeft i) (flowRight S))
      (mkBipartiteAssign srcL mid rSink)]
    split_ifs
    rfl
  · rw [sum_hom_eq_zero (by exact h : ¬BipartiteFlowEdge m l (flowLeft i) (flowRight S))
      (mkBipartiteAssign srcL mid rSink)]
    split_ifs
    rfl

private lemma sum_hom_mkBipartiteAssign {m l : ℕ}
    (srcL : Fin m → ℤ)
    (mid : ∀ (i : Fin m) (S : {S : Finset (Fin m) // S.card = l}), i ∈ S.1 → ℤ)
    (rSink : {S : Finset (Fin m) // S.card = l} → ℤ)
    (x y : BipartiteFlowVert m l) :
    (∑ e : BipartiteFlowHom m l x y, mkBipartiteAssign srcL mid rSink e) =
      match x, y with
      | Sum.inl (), Sum.inr (Sum.inl i) => srcL i
      | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (Sum.inl S)) =>
          if h : i ∈ S.1 then mid i S h else 0
      | Sum.inr (Sum.inr (Sum.inl S)), Sum.inr (Sum.inr (Sum.inr ())) => rSink S
      | _, _ => 0 := by
  rcases x with ⟨⟩ | i | S | ⟨⟩ <;> rcases y with ⟨⟩ | j | T | ⟨⟩ <;>
    first
    | exact sum_hom_eq_zero (by simp [BipartiteFlowEdge]) _
    | exact sum_hom_of_edge (by simp [BipartiteFlowEdge]) _
    | exact sum_hom_left_right srcL mid rSink i T

private lemma excessAt_mkBipartiteAssign_left {m l : ℕ}
    (srcL : Fin m → ℤ)
    (mid : ∀ (i : Fin m) (S : {S : Finset (Fin m) // S.card = l}), i ∈ S.1 → ℤ)
    (rSink : {S : Finset (Fin m) // S.card = l} → ℤ) (i : Fin m) :
    TauCeti.excessAt (mkBipartiteAssign srcL mid rSink) (flowLeft i) =
      srcL i - ∑ S : {S : Finset (Fin m) // S.card = l}, if h : i ∈ S.1 then mid i S h else 0 := by
  rw [TauCeti.excessAt_def, sum_vert_eq, sum_vert_eq]
  simp only [sum_hom_mkBipartiteAssign, Finset.sum_const_zero, add_zero, zero_add]

private lemma excessAt_mkBipartiteAssign_right {m l : ℕ}
    (srcL : Fin m → ℤ)
    (mid : ∀ (i : Fin m) (S : {S : Finset (Fin m) // S.card = l}), i ∈ S.1 → ℤ)
    (rSink : {S : Finset (Fin m) // S.card = l} → ℤ)
    (S : {S : Finset (Fin m) // S.card = l}) :
    TauCeti.excessAt (mkBipartiteAssign srcL mid rSink) (flowRight S) =
      (∑ i : Fin m, if h : i ∈ S.1 then mid i S h else 0) - rSink S := by
  rw [TauCeti.excessAt_def, sum_vert_eq, sum_vert_eq]
  simp only [sum_hom_mkBipartiteAssign, Finset.sum_const_zero, add_zero, zero_add]

private lemma excessAt_mkBipartiteAssign_sink {m l : ℕ}
    (srcL : Fin m → ℤ)
    (mid : ∀ (i : Fin m) (S : {S : Finset (Fin m) // S.card = l}), i ∈ S.1 → ℤ)
    (rSink : {S : Finset (Fin m) // S.card = l} → ℤ) :
    TauCeti.excessAt (mkBipartiteAssign srcL mid rSink) (flowSink m l) =
      ∑ S : {S : Finset (Fin m) // S.card = l}, rSink S := by
  rw [TauCeti.excessAt_def, sum_vert_eq, sum_vert_eq]
  simp only [sum_hom_mkBipartiteAssign, Finset.sum_const_zero, add_zero, zero_add, sub_zero]

/-- Capacities stated in the source paper: source-to-left edges have capacity `Nat.lcm l m / l`,
internal edges have capacity `1`, and right-to-sink edges have capacity `m`. -/
def bipartitePaperCap (m l : ℕ) : TauCeti.Assignment (BipartiteFlowHom m l) ℤ :=
  mkBipartiteAssign (fun _ ↦ ↑(Nat.lcm l m / l)) (fun _ _ _ ↦ 1) (fun _ ↦ (m : ℤ))

/-- Definitional unfolding of `bipartitePaperCap`. -/
lemma bipartitePaperCap_def (m l : ℕ) :
    bipartitePaperCap m l =
      mkBipartiteAssign (fun _ ↦ ↑(Nat.lcm l m / l)) (fun _ _ _ ↦ 1) (fun _ ↦ (m : ℤ)) := rfl

/-- Corrected capacities for selecting `j * (Nat.lcm l m / l)` right vertices of degree `l`:
source-to-left edges have capacity `j * (Nat.lcm l m / m)`, internal edges have capacity `1`,
and right-to-sink edges have capacity `l`. -/
def bipartiteFixedCap (m l j : ℕ) : TauCeti.Assignment (BipartiteFlowHom m l) ℤ :=
  mkBipartiteAssign (fun _ ↦ ↑(j * (Nat.lcm l m / m))) (fun _ _ _ ↦ 1) (fun _ ↦ (l : ℤ))

/-- Definitional unfolding of `bipartiteFixedCap`. -/
lemma bipartiteFixedCap_def (m l j : ℕ) :
    bipartiteFixedCap m l j =
      mkBipartiteAssign (fun _ ↦ ↑(j * (Nat.lcm l m / m))) (fun _ _ _ ↦ 1) (fun _ ↦ (l : ℤ)) :=
  rfl

/-- Net flow leaving right vertex `S` into the sink. -/
def rightFlowOut {m l : ℕ} (f : TauCeti.Assignment (BipartiteFlowHom m l) ℤ)
    (S : {S : Finset (Fin m) // S.card = l}) : ℤ :=
  f (rightSinkArrow S)

/-- Definitional unfolding of `rightFlowOut`. -/
lemma rightFlowOut_def {m l : ℕ} (f : TauCeti.Assignment (BipartiteFlowHom m l) ℤ)
    (S : {S : Finset (Fin m) // S.card = l}) :
    rightFlowOut f S = f (rightSinkArrow S) := rfl

/-- Pointwise evaluation of `rightFlowOut`. -/
@[simp, grind =]
theorem rightFlowOut_apply {m l : ℕ} (f : TauCeti.Assignment (BipartiteFlowHom m l) ℤ)
    (S : {S : Finset (Fin m) // S.card = l}) :
    rightFlowOut f S = f (rightSinkArrow S) := rfl

/-- Finset of right vertices carrying nonzero flow to the sink. -/
def rightFlowSupport {m l : ℕ} (f : TauCeti.Assignment (BipartiteFlowHom m l) ℤ) :
    Finset {S : Finset (Fin m) // S.card = l} :=
  Finset.univ.filter fun S ↦ rightFlowOut f S ≠ 0

/-- Definitional unfolding of `rightFlowSupport`. -/
lemma rightFlowSupport_def {m l : ℕ} (f : TauCeti.Assignment (BipartiteFlowHom m l) ℤ) :
    rightFlowSupport f = Finset.univ.filter fun S ↦ rightFlowOut f S ≠ 0 := rfl

/-- Membership characterization for `rightFlowSupport`. -/
@[simp, grind =]
theorem mem_rightFlowSupport_iff {m l : ℕ} {f : TauCeti.Assignment (BipartiteFlowHom m l) ℤ}
    {S : {S : Finset (Fin m) // S.card = l}} :
    S ∈ rightFlowSupport f ↔ rightFlowOut f S ≠ 0 := by
  rw [rightFlowSupport_def, Finset.mem_filter]
  simp

/-- Finset of active internal bipartite edges `(i, S)` carrying nonzero flow. -/
def activeBipartiteEdges {m l : ℕ} (f : TauCeti.Assignment (BipartiteFlowHom m l) ℤ) :
    Finset (Fin m × {S : Finset (Fin m) // S.card = l}) :=
  Finset.univ.filter fun p ↦ ∃ h : p.1 ∈ p.2.1, f (leftRightArrow p.1 p.2 h) ≠ 0

/-- Definitional unfolding of `activeBipartiteEdges`. -/
lemma activeBipartiteEdges_def {m l : ℕ} (f : TauCeti.Assignment (BipartiteFlowHom m l) ℤ) :
    activeBipartiteEdges f =
      Finset.univ.filter fun p ↦ ∃ h : p.1 ∈ p.2.1, f (leftRightArrow p.1 p.2 h) ≠ 0 := rfl

/-- Membership characterization for `activeBipartiteEdges`. -/
@[simp, grind =]
theorem mem_activeBipartiteEdges_iff {m l : ℕ}
    {f : TauCeti.Assignment (BipartiteFlowHom m l) ℤ}
    {p : Fin m × {S : Finset (Fin m) // S.card = l}} :
    p ∈ activeBipartiteEdges f ↔ ∃ h : p.1 ∈ p.2.1, f (leftRightArrow p.1 p.2 h) ≠ 0 := by
  rw [activeBipartiteEdges_def, Finset.mem_filter]
  simp

/-- Predicate stating that the active bipartite edges of `f` induce a `(dL, dR)`-biregular
subgraph between `Fin m` and `rightFlowSupport f`. -/
def IsBiregularFlowSupport {m l : ℕ} (dL dR : ℕ)
    (f : TauCeti.Assignment (BipartiteFlowHom m l) ℤ) : Prop :=
  (∀ i : Fin m, (activeBipartiteEdges f |>.filter fun p ↦ p.1 = i).card = dL) ∧
    (∀ S ∈ rightFlowSupport f, (activeBipartiteEdges f |>.filter fun p ↦ p.2 = S).card = dR)

/-- Definitional unfolding of `IsBiregularFlowSupport`. -/
lemma isBiregularFlowSupport_def {m l : ℕ} (dL dR : ℕ)
    (f : TauCeti.Assignment (BipartiteFlowHom m l) ℤ) :
    IsBiregularFlowSupport dL dR f =
      ((∀ i : Fin m, (activeBipartiteEdges f |>.filter fun p ↦ p.1 = i).card = dL) ∧
        (∀ S ∈ rightFlowSupport f,
          (activeBipartiteEdges f |>.filter fun p ↦ p.2 = S).card = dR)) := rfl

/-- Equivalence characterization of `IsBiregularFlowSupport`. -/
@[simp, grind =]
theorem isBiregularFlowSupport_iff {m l : ℕ} {dL dR : ℕ}
    {f : TauCeti.Assignment (BipartiteFlowHom m l) ℤ} :
    IsBiregularFlowSupport dL dR f ↔
      (∀ i : Fin m, (activeBipartiteEdges f |>.filter fun p ↦ p.1 = i).card = dL) ∧
        (∀ S ∈ rightFlowSupport f,
          (activeBipartiteEdges f |>.filter fun p ↦ p.2 = S).card = dR) := Iff.rfl

private def mkBipartiteFlow42
    {cap : TauCeti.Assignment (BipartiteFlowHom 4 2) ℤ}
    (srcL : Fin 4 → ℤ)
    (mid : ∀ (i : Fin 4) (S : {S : Finset (Fin 4) // S.card = 2}), i ∈ S.1 → ℤ)
    (rSink : {S : Finset (Fin 4) // S.card = 2} → ℤ)
    (hlo : (0 : TauCeti.Assignment (BipartiteFlowHom 4 2) ℤ) ≤ mkBipartiteAssign srcL mid rSink)
    (hhi : mkBipartiteAssign srcL mid rSink ≤ cap)
    (hL : ∀ i : Fin 4, srcL i = ∑ S : {S : Finset (Fin 4) // S.card = 2},
      if h : i ∈ S.1 then mid i S h else 0)
    (hR : ∀ S : {S : Finset (Fin 4) // S.card = 2},
      (∑ i : Fin 4, if h : i ∈ S.1 then mid i S h else 0) = rSink S)
    (hsink : 0 ≤ ∑ S : {S : Finset (Fin 4) // S.card = 2}, rSink S) :
    TauCeti.Flow cap (flowSource 4 2) (flowSink 4 2) where
  toFun := mkBipartiteAssign srcL mid rSink
  mem_Icc := ⟨hlo, hhi⟩
  conserve v hs ht := by
    rcases v with ⟨⟩ | i | S | ⟨⟩
    · exact absurd rfl hs
    · rw [excessAt_mkBipartiteAssign_left, hL i, sub_self]
    · rw [excessAt_mkBipartiteAssign_right, hR S, sub_self]
    · exact absurd rfl ht
  excessAt_sink_nonneg := by
    rw [excessAt_mkBipartiteAssign_sink]
    exact hsink

/-- Weak duality upper bound: every integral flow for `bipartiteFixedCap 4 2 1` has value at
most `4`. -/
theorem bipartiteFixedCap_flow_val_le_four
    (f : TauCeti.Flow (bipartiteFixedCap 4 2 1) (flowSource 4 2) (flowSink 4 2)) :
    f.val ≤ 4 := by
  have hcut := TauCeti.Flow.val_le_arrowSum f
    (S := {flowSource 4 2}) (Finset.mem_singleton_self _) (by decide)
  have hsum :
      TauCeti.arrowSum (bipartiteFixedCap 4 2 1) {flowSource 4 2} {flowSource 4 2}ᶜ = 4 := by
    rw [TauCeti.arrowSum_def, Finset.sum_singleton]; decide
  exact hcut.trans_eq hsum

/-- With the paper's stated capacities for `(m, l) = (4, 2)` (`Nat.lcm 2 4 / 2 = 2` on
source-to-left edges, `1` on internal edges, `4` on right-to-sink edges), there exists an
integral flow of value `6 > 4 = 2 * (Nat.lcm 2 4 / 2)`. -/
theorem exists_paper_flow_exceeds_target_four_two :
    ∃ f : TauCeti.Flow (bipartitePaperCap 4 2) (flowSource 4 2) (flowSink 4 2),
      f.val = 6 ∧ (2 : ℤ) * ↑(Nat.lcm 2 4 / 2) < f.val := by
  let srcL : Fin 4 → ℤ := fun i ↦ if i.1 < 2 then 2 else 1
  let mid : ∀ (i : Fin 4) (S : {S : Finset (Fin 4) // S.card = 2}), i ∈ S.1 → ℤ :=
    fun i S _ ↦
      if (i = 0 ∧ (S.1 = ({0, 1} : Finset (Fin 4)) ∨ S.1 = ({0, 2} : Finset (Fin 4)))) ∨
          (i = 1 ∧ (S.1 = ({1, 2} : Finset (Fin 4)) ∨ S.1 = ({1, 3} : Finset (Fin 4)))) ∨
          (i = 2 ∧ S.1 = ({2, 3} : Finset (Fin 4))) ∨
          (i = 3 ∧ S.1 = ({0, 3} : Finset (Fin 4))) then 1 else 0
  let rSink : {S : Finset (Fin 4) // S.card = 2} → ℤ := fun _ ↦ 1
  let f := mkBipartiteFlow42 (cap := bipartitePaperCap 4 2) srcL mid rSink
    (zero_le_mkBipartiteAssign (fun i ↦ by fin_cases i <;> decide)
      (fun i S _ ↦ by dsimp [mid]; split_ifs <;> decide) (fun _ ↦ by decide))
    (mkBipartiteAssign_mem_Icc (fun i ↦ by fin_cases i <;> decide)
      (fun i S _ ↦ by dsimp [mid]; split_ifs <;> decide) (fun _ ↦ by decide))
    (fun i ↦ by fin_cases i <;> decide) (fun S ↦ by revert S; decide) (by decide)
  have hval : f.val = 6 := by
    rw [TauCeti.BoundedFlow.val_def]
    change TauCeti.excessAt (mkBipartiteAssign srcL mid rSink) (flowSink 4 2) = 6
    rw [excessAt_mkBipartiteAssign_sink]; decide
  exact ⟨f, hval, by rw [hval]; decide⟩

/-- Even after correcting the capacities to `bipartiteFixedCap 4 2 1` (`1` on source-to-left,
`1` on internal edges, `2` on right-to-sink), the maximum flow value `4` is attained by an
integral flow sending `1` unit through each of the `4` cyclic pairs `{0,1}`, `{1,2}`, `{2,3}`,
`{0,3}`, which is not `(·, 2)`-biregular. -/
theorem exists_integral_maxFlow_non_biregular_four_two :
    ∃ f : TauCeti.Flow (bipartiteFixedCap 4 2 1) (flowSource 4 2) (flowSink 4 2),
      f.val = 4 ∧
      (∀ g : TauCeti.Flow (bipartiteFixedCap 4 2 1) (flowSource 4 2) (flowSink 4 2),
        g.val ≤ f.val) ∧
      (rightFlowSupport f.toFun).card = 4 ∧
      (∃ S, rightFlowOut f.toFun S ≠ 0 ∧ rightFlowOut f.toFun S ≠ 2) ∧
      ¬∃ dL, IsBiregularFlowSupport dL 2 f.toFun := by
  let srcL : Fin 4 → ℤ := fun _ ↦ 1
  let mid : ∀ (i : Fin 4) (S : {S : Finset (Fin 4) // S.card = 2}), i ∈ S.1 → ℤ :=
    fun i S _ ↦ if S.1 = ({i, i + 1} : Finset (Fin 4)) then 1 else 0
  let rSink : {S : Finset (Fin 4) // S.card = 2} → ℤ :=
    fun S ↦ if ∃ i : Fin 4, S.1 = ({i, i + 1} : Finset (Fin 4)) then 1 else 0
  let assign := mkBipartiteAssign srcL mid rSink
  let f := mkBipartiteFlow42 (cap := bipartiteFixedCap 4 2 1) srcL mid rSink
    (zero_le_mkBipartiteAssign (fun _ ↦ by decide)
      (fun i S _ ↦ by dsimp [mid]; split_ifs <;> decide)
      (fun S ↦ by dsimp [rSink]; split_ifs <;> decide))
    (mkBipartiteAssign_mem_Icc (fun _ ↦ by decide)
      (fun i S _ ↦ by dsimp [mid]; split_ifs <;> decide)
      (fun S ↦ by dsimp [rSink]; split_ifs <;> decide))
    (fun i ↦ by fin_cases i <;> decide) (fun S ↦ by revert S; decide) (by decide)
  have hval : f.val = 4 := by
    rw [TauCeti.BoundedFlow.val_def]
    change TauCeti.excessAt assign (flowSink 4 2) = 4
    rw [excessAt_mkBipartiteAssign_sink]; decide
  let S01 : {S : Finset (Fin 4) // S.card = 2} := ⟨{0, 1}, by decide⟩
  have hS01_out : rightFlowOut assign S01 = 1 := by change rSink S01 = 1; decide
  have hS01_supp : S01 ∈ rightFlowSupport f.toFun := by
    rw [mem_rightFlowSupport_iff]; change rightFlowOut assign S01 ≠ 0; rw [hS01_out]; decide
  have hcard_supp : (rightFlowSupport assign).card = 4 := by decide
  have hS01_deg : (activeBipartiteEdges assign |>.filter fun p ↦ p.2 = S01).card = 1 := by decide
  refine ⟨f, hval, fun g ↦ (bipartiteFixedCap_flow_val_le_four g).trans_eq hval.symm,
    hcard_supp, ⟨S01,
      by rw [rightFlowOut_apply]; change rightFlowOut assign S01 ≠ 0; rw [hS01_out]; decide,
      by rw [rightFlowOut_apply]; change rightFlowOut assign S01 ≠ 2; rw [hS01_out]; decide⟩, ?_⟩
  rintro ⟨dL, _, hR⟩
  have hd : (activeBipartiteEdges assign |>.filter fun p ↦ p.2 = S01).card = 2 :=
    hR S01 hS01_supp
  omega

/-- Adding the all-or-nothing right-vertex constraint (`∀ S, rightFlowOut f S = 0 ∨
rightFlowOut f S = 2`) yields an integral maximum flow of value `4` supported on `{0, 1}` and
`{2, 3}`, inducing a `(1, 2)`-biregular subgraph. -/
theorem exists_biregular_integral_flow_four_two :
    ∃ f : TauCeti.Flow (bipartiteFixedCap 4 2 1) (flowSource 4 2) (flowSink 4 2),
      f.val = 4 ∧
      (∀ S, rightFlowOut f.toFun S = 0 ∨ rightFlowOut f.toFun S = 2) ∧
      (rightFlowSupport f.toFun).card = 2 ∧
      IsBiregularFlowSupport 1 2 f.toFun := by
  let srcL : Fin 4 → ℤ := fun _ ↦ 1
  let mid : ∀ (i : Fin 4) (S : {S : Finset (Fin 4) // S.card = 2}), i ∈ S.1 → ℤ :=
    fun _ S _ ↦
      if S.1 = ({0, 1} : Finset (Fin 4)) ∨ S.1 = ({2, 3} : Finset (Fin 4)) then 1 else 0
  let rSink : {S : Finset (Fin 4) // S.card = 2} → ℤ :=
    fun S ↦ if S.1 = ({0, 1} : Finset (Fin 4)) ∨ S.1 = ({2, 3} : Finset (Fin 4)) then 2 else 0
  let assign := mkBipartiteAssign srcL mid rSink
  let f := mkBipartiteFlow42 (cap := bipartiteFixedCap 4 2 1) srcL mid rSink
    (zero_le_mkBipartiteAssign (fun _ ↦ by decide)
      (fun _ S _ ↦ by dsimp [mid]; split_ifs <;> decide)
      (fun S ↦ by dsimp [rSink]; split_ifs <;> decide))
    (mkBipartiteAssign_mem_Icc (fun _ ↦ by decide)
      (fun _ S _ ↦ by dsimp [mid]; split_ifs <;> decide)
      (fun S ↦ by dsimp [rSink]; split_ifs <;> decide))
    (fun i ↦ by fin_cases i <;> decide) (fun S ↦ by revert S; decide) (by decide)
  have hval : f.val = 4 := by
    rw [TauCeti.BoundedFlow.val_def]
    change TauCeti.excessAt assign (flowSink 4 2) = 4
    rw [excessAt_mkBipartiteAssign_sink]; decide
  have hsupp_card : (rightFlowSupport assign).card = 2 := by decide
  have hbireg : IsBiregularFlowSupport 1 2 assign :=
    ⟨fun i ↦ by fin_cases i <;> decide, fun S ↦ by revert S; decide⟩
  refine ⟨f, hval, ?_, hsupp_card, hbireg⟩
  intro S; change rSink S = 0 ∨ rSink S = 2; dsimp [rSink]; split_ifs <;> simp

end BipartiteFlow

/-! ### Section 3: List-size exponent block length -/

section ListDecodingExponent

private lemma sum_zmod_two {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    (∑ x : ZMod 2, f x) = f 0 + f 1 := by
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [hu, Finset.sum_pair (by decide)]

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Canonical equivalence between `ZMod 2` and `Bool` (`0 ↦ false`, `1 ↦ true`). -/
def zmodTwoEquivBool : ZMod 2 ≃ Bool where
  toFun x := decide (x = 1)
  invFun b := if b then 1 else 0
  left_inv x := by fin_cases x <;> rfl
  right_inv b := by cases b <;> rfl

/-- Definitional unfolding of `zmodTwoEquivBool`. -/
lemma zmodTwoEquivBool_def :
    zmodTwoEquivBool =
      { toFun := fun x : ZMod 2 ↦ decide (x = 1)
        invFun := fun b : Bool ↦ if b then 1 else 0
        left_inv := fun x ↦ by fin_cases x <;> rfl
        right_inv := fun b ↦ by cases b <;> rfl } := rfl

/-- `zmodTwoEquivBool` maps `0 : ZMod 2` to `false`. -/
@[simp, grind =]
theorem zmodTwoEquivBool_zero : zmodTwoEquivBool 0 = false := rfl

/-- `zmodTwoEquivBool` maps `1 : ZMod 2` to `true`. -/
@[simp, grind =]
theorem zmodTwoEquivBool_one : zmodTwoEquivBool 1 = true := rfl

/-- `zmodTwoEquivBool.symm` maps `false` to `0 : ZMod 2`. -/
@[simp, grind =]
theorem zmodTwoEquivBool_symm_false : zmodTwoEquivBool.symm false = 0 := rfl

/-- `zmodTwoEquivBool.symm` maps `true` to `1 : ZMod 2`. -/
@[simp, grind =]
theorem zmodTwoEquivBool_symm_true : zmodTwoEquivBool.symm true = 1 := rfl

/-- Binary symmetric channel with crossover probability `p ∈ [0, 1]` on `ZMod 2`, obtained by
transporting `InformationTheory.binarySymmetricChannel p hp0 hp1` along `zmodTwoEquivBool`. -/
def bscZMod2 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    InformationTheory.DiscreteChannel (ZMod 2) (ZMod 2) :=
  fun x ↦ (InformationTheory.binarySymmetricChannel p hp0 hp1 (zmodTwoEquivBool x)).map
    zmodTwoEquivBool.symm

/-- Definitional unfolding of `bscZMod2`. -/
lemma bscZMod2_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bscZMod2 p hp0 hp1 = fun x ↦
      (InformationTheory.binarySymmetricChannel p hp0 hp1 (zmodTwoEquivBool x)).map
        zmodTwoEquivBool.symm := rfl

/-- Pointwise transition mass of `bscZMod2 p hp0 hp1`. -/
@[simp, grind =]
theorem bscZMod2_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : ZMod 2) :
    bscZMod2 p hp0 hp1 x y = ENNReal.ofReal (if y = x then 1 - p else p) := by
  rw [bscZMod2_def, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one y with rfl | rfl <;>
    simp [InformationTheory.binarySymmetricChannel_apply]

/-- Real-valued pointwise transition probability of `bscZMod2 p hp0 hp1`. -/
theorem toReal_bscZMod2_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : ZMod 2) :
    (bscZMod2 p hp0 hp1 x y).toReal = if y = x then 1 - p else p := by
  rw [bscZMod2_apply, ENNReal.toReal_ofReal]
  split_ifs <;> linarith

/-- Every binary symmetric channel `bscZMod2 p hp0 hp1` is a BMS channel in the sense of
`IsBMSChannel`. -/
theorem isBMSChannel_bscZMod2 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsBMSChannel (bscZMod2 p hp0 hp1) := by
  let σ : Equiv.Perm (ZMod 2) := Equiv.addRight (1 : ZMod 2)
  have hσσ : σ ∘ σ = id := funext fun y ↦ by
    rcases zmod_two_eq_zero_or_one y with rfl | rfl <;> decide
  refine ⟨σ, hσσ, fun y ↦ ?_⟩
  rw [bscZMod2_apply, bscZMod2_apply]
  rcases zmod_two_eq_zero_or_one y with rfl | rfl <;> simp [σ]

private lemma toReal_arikanMinus_bscZMod2 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u₀ y₀ y₁ : ZMod 2) :
    (arikanMinus (bscZMod2 p hp0 hp1) u₀ (y₀, y₁)).toReal =
      if y₀ + y₁ = u₀ then (1 - 2 * p * (1 - p)) / 2 else (2 * p * (1 - p)) / 2 := by
  rw [arikanMinus_apply, sum_zmod_two, one_div, ENNReal.toReal_mul,
    ENNReal.toReal_add
      (ENNReal.mul_ne_top ((bscZMod2 _ _ _ _).apply_ne_top _) ((bscZMod2 _ _ _ _).apply_ne_top _))
      (ENNReal.mul_ne_top ((bscZMod2 _ _ _ _).apply_ne_top _) ((bscZMod2 _ _ _ _).apply_ne_top _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, toReal_bscZMod2_apply]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod_two_eq_zero_or_one u₀ with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one y₀ with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one y₁ with rfl | rfl <;>
    simp [h11] <;> ring

/-- Exact symmetric mutual information of Arıkan's minus channel for `bscZMod2 p hp0 hp1`:
$I(W^{(-)}) = 1 - H_2(2p(1 - p)) / \log 2$. -/
theorem symChannelMutualInfo_arikanMinus_bscZMod2
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    symChannelMutualInfo (arikanMinus (bscZMod2 p hp0 hp1)) =
      1 - Real.binEntropy (2 * p * (1 - p)) / Real.log 2 := by
  rw [symChannelMutualInfo_def]
  let W := arikanMinus (bscZMod2 p hp0 hp1)
  let unif := PMF.uniformFintype (ZMod 2)
  let q := 2 * p * (1 - p)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hunif_toReal : ∀ u : ZMod 2, (unif u).toReal = 1 / 2 := fun u ↦ by
    simp [unif, PMF.uniformFintype_apply]
  have hout_toReal : ∀ y : ZMod 2 × ZMod 2,
      (InformationTheory.channelOutputPMF unif W y).toReal = 1 / 4 := by
    rintro ⟨y₀, y₁⟩
    rw [InformationTheory.toReal_channelOutputPMF_apply, sum_zmod_two]
    simp only [hunif_toReal, W, toReal_arikanMinus_bscZMod2]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod_two_eq_zero_or_one y₀ with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one y₁ with rfl | rfl <;>
      simp [h11] <;> ring
  have hneg_half : Real.negMulLog (1 / 2 : ℝ) = (1 / 2 : ℝ) * Real.log 2 := by
    rw [Real.negMulLog_def]
    dsimp only
    rw [one_div, Real.log_inv]
    ring
  have hent_out :
      InformationTheory.pmfShannonEntropyReal (InformationTheory.channelOutputPMF unif W) =
        2 * Real.log 2 := by
    rw [InformationTheory.pmfShannonEntropyReal_def, Fintype.sum_prod_type]
    simp_rw [hout_toReal]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat]
    have h4 : Real.negMulLog (1 / 4 : ℝ) = (1 / 2 : ℝ) * Real.log 2 := by
      have hsq : (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by norm_num
      rw [hsq, Real.negMulLog_mul, hneg_half]
      ring
    rw [h4]
    ring
  have hent_cond_u : ∀ u₀ : ZMod 2,
      InformationTheory.pmfShannonEntropyReal (W u₀) = Real.log 2 + Real.binEntropy q := by
    intro u₀
    rw [InformationTheory.pmfShannonEntropyReal_def, Fintype.sum_prod_type, sum_zmod_two]
    simp only [sum_zmod_two, W, toReal_arikanMinus_bscZMod2]
    have hcomb :
        2 * Real.negMulLog ((1 - q) / 2) + 2 * Real.negMulLog (q / 2) =
          Real.log 2 + Real.binEntropy q := by
      have hd1 : (1 - q) / 2 = (1 - q) * (1 / 2) := by ring
      have hd2 : q / 2 = q * (1 / 2) := by ring
      rw [hd1, hd2, Real.negMulLog_mul, Real.negMulLog_mul, hneg_half,
        Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      ring
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod_two_eq_zero_or_one u₀ with rfl | rfl <;> simp [q, h11] <;> linarith
  rw [InformationTheory.channelMutualInfo_def, hent_out, sum_zmod_two, hunif_toReal 0,
    hunif_toReal 1, hent_cond_u 0, hent_cond_u 1]
  have hnum :
      2 * Real.log 2 - ((1 / 2 : ℝ) * (Real.log 2 + Real.binEntropy q) +
        (1 / 2 : ℝ) * (Real.log 2 + Real.binEntropy q)) = Real.log 2 - Real.binEntropy q := by
    ring
  rw [hnum, sub_div, div_self hlog2.ne']

/-- There exists `p ∈ [0, 1/2]` such that `bscZMod2 p hp0 hp1` has Arıkan minus-channel symmetric
mutual information equal to `1 / 8`. -/
theorem exists_bscZMod2_arikanMinus_mutualInfo_eq_one_eighth :
    ∃ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      p ≤ 1 / 2 ∧
        symChannelMutualInfo (arikanMinus (bscZMod2 p hp0 hp1)) = 1 / 8 := by
  let g : ℝ → ℝ := fun p ↦ Real.binEntropy (2 * p * (1 - p))
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) (1 / 2)) :=
    (Real.binEntropy_continuous.comp (by fun_prop)).continuousOn
  have hg0 : g 0 = 0 := by simp [g]
  have hg_half : g (1 / 2) = Real.log 2 := by
    have harg : (2 : ℝ) * (1 / 2) * (1 - 1 / 2) = 2⁻¹ := by norm_num
    change Real.binEntropy (2 * (1 / 2) * (1 - 1 / 2)) = Real.log 2
    rw [harg, Real.binEntropy_two_inv]
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have htarget_mem : (7 / 8 : ℝ) * Real.log 2 ∈ Set.Icc (g 0) (g (1 / 2)) := by
    rw [hg0, hg_half]
    exact ⟨by positivity, by linarith⟩
  obtain ⟨p, ⟨hp0, hp_half⟩, hgp⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hg_cont htarget_mem
  have hp1 : p ≤ 1 := by linarith
  refine ⟨p, hp0, hp1, hp_half, ?_⟩
  rw [symChannelMutualInfo_arikanMinus_bscZMod2]
  change 1 - g p / Real.log 2 = 1 / 8
  rw [hgp, mul_div_cancel_right₀ _ hlog2.ne']
  norm_num

/-- Linear map taking a length-`2k` binary word `c` to its half-length sum
`c_0^{k-1} + c_k^{2k-1}`. -/
def minusLinearMap (k : ℕ) : (Fin (2 * k) → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) where
  toFun c i := c ⟨i.1, by omega⟩ + c ⟨i.1 + k, by omega⟩
  map_add' c₁ c₂ := by ext i; simp [add_assoc, add_left_comm]
  map_smul' a c := by ext i; simp [mul_add]

/-- Definitional unfolding of `minusLinearMap`. -/
lemma minusLinearMap_def (k : ℕ) :
    minusLinearMap k =
      { toFun := fun c i ↦ c ⟨i.1, by omega⟩ + c ⟨i.1 + k, by omega⟩
        map_add' := fun c₁ c₂ ↦ by ext i; simp [add_assoc, add_left_comm]
        map_smul' := fun a c ↦ by ext i; simp [mul_add] } := rfl

/-- Pointwise evaluation of `minusLinearMap k`. -/
@[simp, grind =]
theorem minusLinearMap_apply (k : ℕ) (c : Fin (2 * k) → ZMod 2) (i : Fin k) :
    minusLinearMap k c i = c ⟨i.1, by omega⟩ + c ⟨i.1 + k, by omega⟩ := rfl

/-- Partial-derivative subcode $\mathcal{C}^{(-)} = \{ \mathbf{c}_0^{k-1} + \mathbf{c}_k^{2k-1}
\mid \mathbf{c} \in \mathcal{C} \}$ of a length-`2k` binary linear code. -/
def minusCode (k : ℕ) (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * k))) :
    TauCeti.LinearCode (ZMod 2) (Fin k) :=
  C.map (minusLinearMap k)

/-- Definitional unfolding of `minusCode`. -/
lemma minusCode_def (k : ℕ) (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * k))) :
    minusCode k C = C.map (minusLinearMap k) := rfl

/-- Membership characterization for `minusCode`. -/
@[simp, grind =]
theorem mem_minusCode_iff {k : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin (2 * k))}
    {v : Fin k → ZMod 2} :
    v ∈ minusCode k C ↔ ∃ c ∈ C, minusLinearMap k c = v :=
  Submodule.mem_map

/-- Full-codebook list decoder returning all `M` message indices for every channel output. -/
def fullListDecoder (Y : Type*) (N M : ℕ) : ListDecoder Y N M where
  decode _ := Finset.univ
  listSize := M
  card_le _ := by simp

/-- Definitional unfolding of `fullListDecoder`. -/
lemma fullListDecoder_def (Y : Type*) (N M : ℕ) :
    fullListDecoder Y N M =
      { decode := fun _ ↦ Finset.univ
        listSize := M
        card_le := fun _ ↦ by simp } := rfl

/-- `fullListDecoder Y N M` outputs `Finset.univ` on every received word. -/
@[simp, grind =]
theorem fullListDecoder_decode (Y : Type*) (N M : ℕ) (y : Fin N → Y) :
    (fullListDecoder Y N M).decode y = Finset.univ := rfl

/-- The list-size bound of `fullListDecoder Y N M` is `M`. -/
@[simp, grind =]
theorem fullListDecoder_listSize (Y : Type*) (N M : ℕ) :
    (fullListDecoder Y N M).listSize = M := rfl

/-- The full-codebook list decoder achieves zero average list-decoding error for any channel and
encoder. -/
@[simp, grind =]
theorem avgListError_fullListDecoder {X Y : Type*} [Fintype Y] {N M : ℕ}
    (W : InformationTheory.DiscreteChannel X Y) (enc : Fin M → (Fin N → X)) :
    avgListError W enc (fullListDecoder Y N M).decode = 0 := by
  simp [avgListError_def]

/-- Counterexample to the parent-length exponent $2^{n(R(\mathcal{C}^{(-)}) - I(W^{(-)}))}$: at
$m = 2$ ($n = 4$, half-length $n/2 = 2$), there exist a BMS channel $W$ with $I(W^{(-)}) = 1/8$,
the rate-$1$ code $\mathcal{C} = \top$ of length $4$ (so $R(\mathcal{C}^{(-)}) = 1 > 1/8$), and a
list decoder of length $n/2 = 2$ and list size $L = 4 = 2^{n/2}$ achieving zero list-decoding
error while $4 < 2^{4(R(\mathcal{C}^{(-)}) - I(W^{(-)}))} = 2^{7/2}$. -/
theorem exists_zero_error_list_decoder_lt_paper_bound :
    ∃ (W : InformationTheory.DiscreteChannel (ZMod 2) (ZMod 2))
      (C : TauCeti.LinearCode (ZMod 2) (Fin 4))
      (e : minusCode 2 C ≃ Fin 4)
      (dec : ListDecoder (ZMod 2 × ZMod 2) 2 4),
      IsBMSChannel W ∧
      symChannelMutualInfo (arikanMinus W) = 1 / 8 ∧
      codeRate (minusCode 2 C) = 1 ∧
      symChannelMutualInfo (arikanMinus W) < codeRate (minusCode 2 C) ∧
      dec.listSize = 4 ∧
      avgListError (arikanMinus W) (fun m ↦ (e.symm m).1) dec.decode = 0 ∧
      (dec.listSize : ℝ) < (2 : ℝ) ^ ((4 : ℝ) * (codeRate (minusCode 2 C) -
        symChannelMutualInfo (arikanMinus W))) := by
  obtain ⟨p, hp0, hp1, _, hmi⟩ := exists_bscZMod2_arikanMinus_mutualInfo_eq_one_eighth
  let W := bscZMod2 p hp0 hp1
  let C : TauCeti.LinearCode (ZMod 2) (Fin 4) := ⊤
  have hminus_top : minusCode 2 C = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [mem_minusCode_iff]
    refine ⟨fun i ↦ if h : i.1 < 2 then v ⟨i.1, h⟩ else 0, Submodule.mem_top, ?_⟩
    ext i
    rw [minusLinearMap_apply]
    have hlo : (⟨i.1, by omega⟩ : Fin 4).1 < 2 := i.2
    have hhi : ¬((⟨i.1 + 2, by omega⟩ : Fin 4).1 < 2) := by dsimp; omega
    simp [hlo, hhi]
  have hrate : codeRate (minusCode 2 C) = 1 := by
    rw [hminus_top, codeRate_def, finrank_top, Module.finrank_fintype_fun_eq_card (ZMod 2),
      Fintype.card_fin]
    norm_num
  have hcard4 : Nat.card (minusCode 2 C) = 4 := by
    rw [hminus_top, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
      finrank_top, Module.finrank_fintype_fun_eq_card (ZMod 2), Fintype.card_fin]
    norm_num
  let e : minusCode 2 C ≃ Fin 4 :=
    let _ : Fintype (minusCode 2 C) := Fintype.ofFinite (minusCode 2 C)
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact hcard4)
  let dec := fullListDecoder (ZMod 2 × ZMod 2) 2 4
  refine ⟨W, C, e, dec, isBMSChannel_bscZMod2 p hp0 hp1, hmi, hrate, ?_, rfl,
    avgListError_fullListDecoder (arikanMinus W) _, ?_⟩
  · linarith
  · rw [hrate, hmi, fullListDecoder_listSize, Nat.cast_ofNat]
    have hpow2 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    conv_lhs => rw [hpow2]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (2 : ℝ) < (4 : ℝ) * (1 - 1 / 8))

end ListDecodingExponent

end Papers.arxiv_2104_06084

end
