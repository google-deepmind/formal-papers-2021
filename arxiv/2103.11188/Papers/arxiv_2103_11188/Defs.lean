module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabella Panaccione, "Attaining Sudan's
   decoding radius with no genus penalty for algebraic geometry codes", arXiv:2103.11188 (v2),
   https://arxiv.org/abs/2103.11188. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.FunctionField.MumfordGeneration
public import PaperLib.InformationTheory.Coding.StarProduct

import TauCeti.FieldTheory.FunctionField.Consequences.Clifford
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.SeparablyGenerated
import TauCeti.FieldTheory.Separable.Regular

/-!
# Preliminaries on Codes, Riemann–Roch Spaces, Goppa Star Products, and Error Divisors

This module formalizes Section 1 and the error-divisor preliminaries of
Isabella Panaccione, *"Attaining Sudan's decoding radius with no genus penalty for algebraic
geometry codes"* (`arXiv:2103.11188v2`).

## Main declarations

- `Papers.arxiv_2103_11188.boundedDecodingSolutions`,
  `Papers.arxiv_2103_11188.subsingleton_boundedDecodingSolutions`,
  `Papers.arxiv_2103_11188.IsReceivedWord`: bounded-distance decoding solutions, uniqueness up
  to `(d(C) - 1) / 2`, and additive error decompositions `y = c + e`.
- `Papers.arxiv_2103_11188.riemannRochSpace_eq_bot_of_neg_deg`,
  `Papers.arxiv_2103_11188.degree_sub_genus_add_one_le_dim`,
  `Papers.arxiv_2103_11188.dim_eq_degree_sub_genus_add_one`,
  `Papers.arxiv_2103_11188.clifford_bound`,
  `Papers.arxiv_2103_11188.riemannRochSpace_inter_eq_inf`,
  `Papers.arxiv_2103_11188.riemannRochSpace_sup_le_sup`,
  `Papers.arxiv_2103_11188.dim_sub_ge_dim_sub_degree`,
  `Papers.arxiv_2103_11188.dim_sub_le_max_dim_sub_dim_add_one`: Riemann–Roch, Clifford, and
  divisor-difference dimension bounds.
- `Papers.arxiv_2103_11188.designedDistance`,
  `Papers.arxiv_2103_11188.goppaDual_realization`,
  `Papers.arxiv_2103_11188.goppaEvalCode_parameters`,
  `Papers.arxiv_2103_11188.goppaEvalCode_starProduct_eq`,
  `Papers.arxiv_2103_11188.isGeometricallyReduced_of_perfectField`,
  `Papers.arxiv_2103_11188.goppaEvalCode_starProduct_eq_of_perfectField`: functional Goppa
  code duality, designed distance, dimension, and star-product equality (note: `[Field k]` +
  `[Finite k]` automatically synthesizes `[PerfectField k]`).
- `Papers.arxiv_2103_11188.errorDivisor`,
  `Papers.arxiv_2103_11188.mem_riemannRochSpace_sub_add_errorDivisor`,
  `Papers.arxiv_2103_11188.ord_and_valuation_eq_of_eval_ne_zero`,
  `Papers.arxiv_2103_11188.mem_riemannRochSpace_sub_errorDivisor_of_mul_mem`: error divisor
  `D_e` and valuation properties of interpolating error functions `f_e ∈ L(G')`.

## Source correspondence

- `ms.tex` (`arXiv:2103.11188v2`):
  - Section 1.1 (`ms.tex:172–210`):
    `hammingNorm_eq_hammingDist_zero`, `support_card_eq_hammingNorm`,
    `hammingMinDist_eq_min_weight`, `boundedDecodingSolutions`,
    `subsingleton_boundedDecodingSolutions`, `IsReceivedWord`.
  - Section 1.2 (`ms.tex:216–266`): `riemannRochSpace_eq_bot_of_neg_deg`,
    `degree_sub_genus_add_one_le_dim`, `dim_eq_degree_sub_genus_add_one`, `clifford_bound`,
    `riemannRochSpace_inter_eq_inf`, `riemannRochSpace_sup_le_sup`, `dim_sub_ge_dim_sub_degree`,
    `dim_sub_le_max_dim_sub_dim_add_one`, `designedDistance`, `goppaDual_realization`,
    `goppaEvalCode_parameters`.
  - Sections 1.3–1.4 (`ms.tex:268–301`):
    `starProduct_dotProduct_assoc`, `goppaEvalCode_starProduct_le`,
    `goppaEvalCode_starProduct_eq`, `isGeometricallyReduced_of_perfectField`,
    `goppaEvalCode_starProduct_eq_of_perfectField`.
  - Section 2.1 (`ms.tex:332–338, 1076–1080`): `errorDivisor` and interpolating error-section
    properties.

## Formalization Notes

None in Section 1.
-/

public section

namespace Papers.arxiv_2103_11188

open scoped BigOperators
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Divisor

/-! ### Part 1: Codes, Hamming Weight, and Bounded-Distance Decoding -/

section CodingPreliminaries

variable {k ι : Type*}

/-- The Hamming weight of a word equals its Hamming distance to the zero word. -/
theorem hammingNorm_eq_hammingDist_zero [Zero k] [DecidableEq k] [Fintype ι] (a : ι → k) :
    hammingNorm a = hammingDist a 0 :=
  (hammingDist_zero_right a).symm

/-- The cardinality of the coordinate support `{i | a i ≠ 0}` equals the Hamming weight of `a`. -/
theorem support_card_eq_hammingNorm [Zero k] [DecidableEq k] [Fintype ι] (a : ι → k) :
    (Finset.univ.filter fun i : ι ↦ a i ≠ 0).card = hammingNorm a :=
  (rfl)

/-- For a nontrivial linear code `C`, the minimum Hamming distance equals the minimum Hamming
weight of nonzero codewords, and is attained by a nonzero codeword. -/
theorem hammingMinDist_eq_min_weight [Ring k] [DecidableEq k] [Fintype ι]
    {C : LinearCode k ι} (hC : C ≠ ⊥) :
    ∃ a ∈ C, a ≠ 0 ∧ hammingNorm a = Set.hammingMinDist (C : Set (ι → k)) ∧
      ∀ b ∈ C, b ≠ 0 → Set.hammingMinDist (C : Set (ι → k)) ≤ hammingNorm b := by
  have hCg : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
  obtain ⟨a, ha, ha0, hmin⟩ := Set.exists_hammingNorm_eq_hammingMinDist (E := C.toAddSubgroup) hCg
  refine ⟨a, ha, ha0, hmin, fun b hb hb0 ↦ ?_⟩
  exact (Set.le_hammingMinDist_iff_hammingNorm (E := C.toAddSubgroup) hCg).mp le_rfl b hb hb0

/-- The set of solutions `c ∈ C` to the bounded-distance decoding problem `d(y, c) ≤ t`. -/
def boundedDecodingSolutions [DecidableEq k] [Fintype ι] (C : Set (ι → k)) (y : ι → k) (t : ℕ) :
    Set (ι → k) :=
  {c ∈ C | hammingDist y c ≤ t}

/-- Unapplied definitional equality for `boundedDecodingSolutions`. -/
theorem boundedDecodingSolutions_def [DecidableEq k] [Fintype ι] (C : Set (ι → k)) (y : ι → k)
    (t : ℕ) :
    boundedDecodingSolutions C y t = {c ∈ C | hammingDist y c ≤ t} :=
  (rfl)

@[simp]
theorem mem_boundedDecodingSolutions_iff [DecidableEq k] [Fintype ι] {C : Set (ι → k)}
    {y c : ι → k} {t : ℕ} :
    c ∈ boundedDecodingSolutions C y t ↔ c ∈ C ∧ hammingDist y c ≤ t :=
  (Iff.rfl)

/-- **Unique decoding bound**: whenever `2 * t + 1 ≤ d(C)`, the bounded-distance decoding problem
has at most one solution in `C`. -/
theorem subsingleton_boundedDecodingSolutions [DecidableEq k] [Fintype ι] {C : Set (ι → k)}
    {y : ι → k} {t : ℕ} (ht : 2 * t + 1 ≤ Set.hammingMinDist C) :
    (boundedDecodingSolutions C y t).Subsingleton := by
  rintro c₁ ⟨hc₁, hd₁⟩ c₂ ⟨hc₂, hd₂⟩
  by_contra hne
  have hmin : Set.hammingMinDist C ≤ hammingDist c₁ c₂ := Set.hammingMinDist_le hc₁ hc₂ hne
  have htri : hammingDist c₁ c₂ ≤ hammingDist c₁ y + hammingDist y c₂ :=
    hammingDist_triangle c₁ y c₂
  rw [hammingDist_comm c₁ y] at htri
  omega

/-- Standing additive channel relation `y = c + e` with `c ∈ C` and `wt(e) = t`. -/
def IsReceivedWord [Ring k] [DecidableEq k] [Fintype ι] (C : LinearCode k ι) (y c e : ι → k)
    (t : ℕ) : Prop :=
  c ∈ C ∧ hammingNorm e = t ∧ y = c + e

/-- Unapplied definitional equality for `IsReceivedWord`. -/
theorem isReceivedWord_def [Ring k] [DecidableEq k] [Fintype ι] (C : LinearCode k ι)
    (y c e : ι → k) (t : ℕ) :
    IsReceivedWord C y c e t = (c ∈ C ∧ hammingNorm e = t ∧ y = c + e) :=
  (rfl)

@[simp]
theorem isReceivedWord_iff [Ring k] [DecidableEq k] [Fintype ι] {C : LinearCode k ι}
    {y c e : ι → k} {t : ℕ} :
    IsReceivedWord C y c e t ↔ c ∈ C ∧ hammingNorm e = t ∧ y = c + e :=
  (Iff.rfl)

/-- Under `IsReceivedWord C y c e t`, the transmitted codeword `c` satisfies `d(y, c) = t` and
belongs to `boundedDecodingSolutions C y t`. -/
theorem IsReceivedWord.mem_boundedDecodingSolutions [Ring k] [DecidableEq k] [Fintype ι]
    {C : LinearCode k ι} {y c e : ι → k} {t : ℕ} (h : IsReceivedWord C y c e t) :
    hammingDist y c = t ∧ c ∈ boundedDecodingSolutions (C : Set (ι → k)) y t := by
  rcases h with ⟨hc, hwt, rfl⟩
  have hd : hammingDist (c + e) c = t := by
    rw [hammingDist_comm, hammingDist_eq_hammingNorm, show -(c) + (c + e) = e by abel, hwt]
  exact ⟨hd, hc, hd.le⟩

end CodingPreliminaries

/-! ### Part 2: Riemann–Roch Properties, Goppa Codes, and Star Products -/

section AlgebraicGeometryCodes

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]

/-- If `deg G < 0`, the Riemann–Roch space `L(G)` is `{0}`. -/
theorem riemannRochSpace_eq_bot_of_neg_deg (hF : IsFunctionField k F) {G : Divisor k F}
    (hdeg : G.degree < 0) : riemannRochSpace G = ⊥ :=
  riemannRochSpace_eq_bot_of_degree_neg hF hdeg

/-- Riemann–Roch lower bound `deg G - g + 1 ≤ ℓ(G)`. -/
theorem degree_sub_genus_add_one_le_dim (hF : IsFunctionField k F) (G : Divisor k F) :
    G.degree - (genus k F : ℤ) + 1 ≤ (G.dim : ℤ) := by
  have h := Divisor.degree_add_one_sub_genus_le_dim hF G
  omega

/-- Nonspecial Riemann–Roch equality: if `2g - 2 < deg G`, then `ℓ(G) = deg G - g + 1`. -/
theorem dim_eq_degree_sub_genus_add_one (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {G : Divisor k F} (hdeg : 2 * (genus k F : ℤ) - 2 < G.degree) :
    (G.dim : ℤ) = G.degree - (genus k F : ℤ) + 1 := by
  have h := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
    (D := G) (by omega)
  omega

/-- **Clifford's theorem**: for every divisor `A` with `0 ≤ deg A ≤ 2g - 2`,
`2 * ℓ(A) ≤ 2 + deg A`. -/
theorem clifford_bound (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {A : Divisor k F} (h0 : 0 ≤ A.degree) (h2g : A.degree ≤ 2 * (genus k F : ℤ) - 2) :
    2 * (A.dim : ℤ) ≤ 2 + A.degree := by
  have h := Divisor.two_mul_dim_le_degree_add_two hF hex h0 h2g
  omega

/-- Intersection of Riemann–Roch spaces equals the Riemann–Roch space of `min(A, B)`. -/
theorem riemannRochSpace_inter_eq_inf (A B : Divisor k F) :
    riemannRochSpace A ⊓ riemannRochSpace B = riemannRochSpace (A ⊓ B) :=
  (riemannRochSpace_inf A B).symm

/-- Sum of Riemann–Roch spaces is contained in the Riemann–Roch space of `max(A, B)`. -/
theorem riemannRochSpace_sup_le_sup (A B : Divisor k F) :
    riemannRochSpace A ⊔ riemannRochSpace B ≤ riemannRochSpace (A ⊔ B) :=
  sup_le (riemannRochSpace_mono le_sup_left) (riemannRochSpace_mono le_sup_right)

/-- Lower bound `ℓ(A) - deg B ≤ ℓ(A - B)` for effective `B ≥ 0`. -/
theorem dim_sub_ge_dim_sub_degree (hF : IsFunctionField k F) {A B : Divisor k F} (hB : 0 ≤ B) :
    (A.dim : ℤ) - B.degree ≤ ((A - B).dim : ℤ) := by
  have hle : A - B ≤ A := sub_le_self A hB
  have h := Divisor.dim_le_dim_add_degree_sub hF hle
  rw [map_sub] at h
  omega

/-- Upper bound `ℓ(A - B) ≤ max(0, ℓ(A) - ℓ(B) + 1)` for effective `B ≥ 0`. -/
theorem dim_sub_le_max_dim_sub_dim_add_one (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {A B : Divisor k F} (hB : 0 ≤ B) :
    ((A - B).dim : ℤ) ≤ max 0 ((A.dim : ℤ) - (B.dim : ℤ) + 1) := by
  by_cases hAB : (A - B).dim = 0
  · simp [hAB]
  by_cases hB0 : B.dim = 0
  · have hle : (A - B).dim ≤ A.dim := Divisor.dim_mono hF (sub_le_self A hB)
    simp [hB0]; omega
  have hadd := Divisor.dim_add_dim_le_one_add_dim_add hF hex (A := A - B) (B := B)
    (Nat.pos_of_ne_zero hAB) (Nat.pos_of_ne_zero hB0)
  rw [sub_add_cancel] at hadd
  omega

/-- Subtracting a single rational point drops `ℓ` by at most `1`:
`ℓ(A) - 1 ≤ ℓ(A - P) ≤ ℓ(A)`. -/
theorem dim_sub_ofPoint_bounds (hF : IsFunctionField k F) (A : Divisor k F) {Q : Place k F}
    (hQ : Q.degree = 1) :
    A.dim ≤ (A - WeilDivisor.ofPoint Q).dim + 1 ∧ (A - WeilDivisor.ofPoint Q).dim ≤ A.dim := by
  refine ⟨?_, Divisor.dim_mono hF (sub_le_self A (WeilDivisor.ofPoint_nonneg Q))⟩
  have h := dim_sub_ge_dim_sub_degree hF (A := A) (WeilDivisor.ofPoint_nonneg Q)
  rw [Divisor.degree_ofPoint, hQ] at h
  omega

/-- If `deg H ≤ 2g - 1`, then `ℓ(H) ≤ g` (combining negativity, Clifford's theorem, and
nonspeciality at `deg H = 2g - 1`). -/
theorem dim_le_genus_of_degree_le_two_mul_genus_sub_one (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {H : Divisor k F}
    (hdeg : H.degree ≤ 2 * (genus k F : ℤ) - 1) :
    H.dim ≤ genus k F := by
  by_cases hneg : H.degree < 0
  · rw [(Divisor.dim_eq_zero_iff_riemannRochSpace_eq_bot hF H).mpr
      (riemannRochSpace_eq_bot_of_degree_neg hF hneg)]
    exact Nat.zero_le _
  push Not at hneg
  by_cases htop : H.degree = 2 * (genus k F : ℤ) - 1
  · have hrr := dim_eq_degree_sub_genus_add_one hF hex (G := H) (by omega)
    omega
  · have hcl := clifford_bound hF hex hneg (by omega)
    omega

/-- The **designed distance** `d^* = n - deg G` of an algebraic geometry code `C_L(P, G)`. -/
noncomputable def designedDistance [Fintype ι] (_P : ι → Place k F) (G : Divisor k F) : ℤ :=
  (Fintype.card ι : ℤ) - G.degree

/-- Unapplied definitional equality for `designedDistance`. -/
theorem designedDistance_def [Fintype ι] (P : ι → Place k F) (G : Divisor k F) :
    designedDistance P G = (Fintype.card ι : ℤ) - G.degree :=
  (rfl)

@[simp]
theorem designedDistance_eq [Fintype ι] (P : ι → Place k F) (G : Divisor k F) :
    designedDistance P G = (Fintype.card ι : ℤ) - G.degree :=
  (rfl)

/-- Euclidean duality `C_L(P, G)^⊥ = C_Ω(P, G) = C_L(P, W + D - G)` via a normalized canonical
Weil differential `ω` with `v_{P_i}(ω) = -1` and `ω_{P_i}(1) = 1`. -/
theorem goppaDual_realization [Fintype ι] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) :
    ∃ (W : Divisor k F) (hWDG : ∀ i, (W + goppaEvalDivisor P - G).coeff (P i) = 0),
      W.IsRiemannRochDivisor (genus k F) ∧
      (∀ i, W.coeff (P i) = -1) ∧
      Submodule.euclideanDual (goppaEvalCode hP hG) = goppaDiffCode P G ∧
      goppaDiffCode P G = goppaEvalCode hP hWDG := by
  obtain ⟨W, hWDG, hWrr, hWcoeff, hdiff, _⟩ :=
    exists_canonical_divisor_euclideanDual_goppaEvalCode hF hex hPinj hP hG
  exact ⟨W, hWDG, hWrr, hWcoeff,
    (goppaDiffCode_eq_euclideanDual_goppaEvalCode hF hex hPinj hP hG).symm, hdiff⟩

/-- Dimension and minimum-distance bounds for `C_L(P, G)` when `deg G < n`. -/
theorem goppaEvalCode_parameters [Fintype ι] [DecidableEq k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hdeg : G.degree < Fintype.card ι) :
    Module.finrank k (goppaEvalCode hP hG) = G.dim ∧
      G.degree - (genus k F : ℤ) + 1 ≤ (Module.finrank k (goppaEvalCode hP hG) : ℤ) ∧
      (goppaEvalCode hP hG ≠ ⊥ →
        designedDistance P G ≤ (Set.hammingMinDist (goppaEvalCode hP hG : Set (ι → k)) : ℤ)) ∧
      (2 * (genus k F : ℤ) - 2 < G.degree →
        (Module.finrank k (goppaEvalCode hP hG) : ℤ) = G.degree - (genus k F : ℤ) + 1) := by
  have hdim := finrank_goppaEvalCode_of_degree_lt hF hPinj hP hG hdeg
  refine ⟨hdim, ?_, ?_, ?_⟩
  · rw [hdim]; exact degree_sub_genus_add_one_le_dim hF G
  · intro hne
    exact sub_degree_le_hammingMinDist_goppaEvalCode hF hPinj hP hG hne
  · intro hns
    rw [hdim]
    exact dim_eq_degree_sub_genus_add_one hF hex hns

/-- Adjointness of componentwise star product and standard inner product:
`⟨a * b, c⟩ = ⟨a, b * c⟩`. -/
theorem starProduct_dotProduct_assoc [Fintype ι] (a b c : ι → k) :
    (a * b) ⬝ᵥ c = a ⬝ᵥ (b * c) :=
  Submodule.dotProduct_mul_left_eq a b c

/-- Unconditional star-product inclusion `C_L(P, G) * C_L(P, G') ≤ C_L(P, G + G')`. -/
theorem goppaEvalCode_starProduct_le {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {G G' : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0)
    (hGG' : ∀ i, (G + G').coeff (P i) = 0) :
    goppaEvalCode hP hG * goppaEvalCode hP hG' ≤ goppaEvalCode hP hGG' :=
  goppaEvalCode_mul_le hP hG hG' hGG'

/-- **Star product of algebraic geometry codes**: when `2g ≤ deg G` and `2g + 1 ≤ deg G'` over a
geometrically reduced function field `F / k`, `C_L(P, G) * C_L(P, G') = C_L(P, G + G')`. -/
theorem goppaEvalCode_starProduct_eq [Algebra.IsGeometricallyReduced k F] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {G G' : Divisor k F} (hGdeg : 2 * (genus k F : ℤ) ≤ G.degree)
    (hG'deg : 2 * (genus k F : ℤ) + 1 ≤ G'.degree)
    (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0)
    (hGG' : ∀ i, (G + G').coeff (P i) = 0) :
    goppaEvalCode hP hG * goppaEvalCode hP hG' = goppaEvalCode hP hGG' :=
  goppaEvalCode_mul_eq_of_two_mul_genus_le_degree hF hex hP hGdeg hG'deg hG hG' hGG'

/-- Any algebraic function field `F / k` with exact constant field `k` over a perfect constant
field `k` (including every finite field `𝔽_q`) is geometrically reduced over `k`. -/
theorem isGeometricallyReduced_of_perfectField [PerfectField k] (hF : IsFunctionField k F) :
    Algebra.IsGeometricallyReduced k F := by
  obtain ⟨x, hx, _⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  exact isGeometricallyReduced_of_separating hx

/-- **Star product of AG codes over a perfect field** (`ms.tex:171, 288–296`): for every perfect
constant field `k` (in particular every finite field), `2g ≤ deg G` and `2g + 1 ≤ deg G'` imply
`C_L(P, G) * C_L(P, G') = C_L(P, G + G')`. -/
theorem goppaEvalCode_starProduct_eq_of_perfectField [PerfectField k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {G G' : Divisor k F} (hGdeg : 2 * (genus k F : ℤ) ≤ G.degree)
    (hG'deg : 2 * (genus k F : ℤ) + 1 ≤ G'.degree)
    (hG : ∀ i, G.coeff (P i) = 0) (hG' : ∀ i, G'.coeff (P i) = 0)
    (hGG' : ∀ i, (G + G').coeff (P i) = 0) :
    goppaEvalCode hP hG * goppaEvalCode hP hG' = goppaEvalCode hP hGG' :=
  goppaEvalCode_mul_eq_of_perfectField hF hex hP hGdeg hG'deg hG hG' hGG'

end AlgebraicGeometryCodes

/-! ### Part 3: Error Divisors and Interpolating Error Sections -/

section ErrorDivisor

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]

/-- At every error position `e i ≠ 0`, an interpolating section `fe ∈ L(G')` with `ev_P(fe) = e`
is nonzero and satisfies `(P i).ord fe = 0` and `(P i).valuation fe = 1`. -/
theorem ord_and_valuation_eq_of_eval_ne_zero {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {G' : Divisor k F} (hG' : ∀ i, G'.coeff (P i) = 0) {fe : riemannRochSpace G'} {e : ι → k}
    (hfe : goppaEvalLinearMap hP hG' fe = e) {i : ι} (hei : e i ≠ 0) :
    fe.1 ≠ 0 ∧ (P i).ord fe.1 = 0 ∧ (P i).valuation fe.1 = 1 := by
  have heval : (P i).evalAtRational (hP i)
      ⟨fe.1, mem_integers_of_mem_riemannRochSpace (hG' i) fe.2⟩ ≠ 0 := by
    rw [← goppaEvalLinearMap_apply hP hG' fe i, hfe]
    exact hei
  have hnotlt : ¬ (P i).valuation fe.1 < 1 := by
    rwa [← (P i).evalAtRational_eq_zero_iff_valuation_lt_one (hP i)
      ⟨fe.1, mem_integers_of_mem_riemannRochSpace (hG' i) fe.2⟩]
  have hle : (P i).valuation fe.1 ≤ 1 := by
    have h := mem_riemannRochSpace_iff.mp fe.2 (P i)
    rwa [hG' i, WithZero.exp_zero] at h
  have hval : (P i).valuation fe.1 = 1 := le_antisymm hle (not_lt.mp hnotlt)
  have hne0 : fe.1 ≠ 0 := by
    rintro h0
    rw [h0, Valuation.map_zero] at hval
    exact zero_ne_one hval
  have hord : (P i).ord fe.1 = 0 := by
    rw [(P i).valuation_eq_exp_neg_ord hne0, ← WithZero.exp_zero, WithZero.exp_inj] at hval
    omega
  exact ⟨hne0, hord, hval⟩

variable [Fintype ι]

/-- The **error divisor** `D_e = ∑_{i : ι, e i ≠ 0} P_i` supported on the error positions of `e`. -/
noncomputable def errorDivisor (P : ι → Place k F) (e : ι → k) : Divisor k F := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i ↦ e i ≠ 0), WeilDivisor.ofPoint (P i)

/-- Unapplied definitional formula for `errorDivisor` under `[DecidableEq k]`. -/
theorem errorDivisor_def [DecidableEq k] (P : ι → Place k F) (e : ι → k) :
    errorDivisor P e = ∑ i ∈ Finset.univ.filter (fun i ↦ e i ≠ 0), WeilDivisor.ofPoint (P i) := by
  unfold errorDivisor
  congr 1
  ext i
  simp

@[simp]
theorem errorDivisor_zero (P : ι → Place k F) : errorDivisor P (0 : ι → k) = 0 := by
  classical
  simp [errorDivisor]

@[simp]
theorem errorDivisor_nonneg (P : ι → Place k F) (e : ι → k) : 0 ≤ errorDivisor P e := by
  classical
  exact Finset.sum_nonneg fun i _ ↦ WeilDivisor.ofPoint_nonneg (P i)

/-- `D_e ≤ D` for every error vector `e`. -/
theorem errorDivisor_le_goppaEvalDivisor (P : ι → Place k F) (e : ι → k) :
    errorDivisor P e ≤ goppaEvalDivisor P := by
  classical
  rw [goppaEvalDivisor_def, errorDivisor_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun i _ _ ↦ WeilDivisor.ofPoint_nonneg (P i)

/-- Coefficient of `errorDivisor P e` at an evaluation place `P i` when `P` is injective. -/
theorem coeff_errorDivisor_apply [DecidableEq k] {P : ι → Place k F} (hPinj : Function.Injective P)
    (e : ι → k) (i : ι) :
    (errorDivisor P e).coeff (P i) = if e i ≠ 0 then 1 else 0 := by
  rw [errorDivisor_def, WeilDivisor.coeff, Finsupp.finsetSum_apply]
  split_ifs with hi
  · rw [Finset.sum_eq_single i]
    · exact WeilDivisor.coeff_ofPoint_self (P i)
    · exact fun j _ hji ↦ WeilDivisor.coeff_ofPoint_of_ne (hPinj.ne hji.symm)
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) hnot
  · push Not at hi
    refine Finset.sum_eq_zero fun j hj ↦ WeilDivisor.coeff_ofPoint_of_ne ?_
    rintro hPij
    exact (Finset.mem_filter.mp hj).2 (hPinj hPij.symm ▸ hi)

/-- Outside `{P i | i : ι}`, `errorDivisor P e` has coefficient `0`. -/
theorem coeff_errorDivisor_of_forall_ne {P : ι → Place k F} (e : ι → k) {Q : Place k F}
    (hQ : ∀ i, Q ≠ P i) : (errorDivisor P e).coeff Q = 0 := by
  classical
  rw [errorDivisor_def, WeilDivisor.coeff, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ WeilDivisor.coeff_ofPoint_of_ne (hQ i)

/-- For injective `P`, `P i` belongs to `(errorDivisor P e).support` iff `e i ≠ 0`. -/
theorem mem_support_errorDivisor_iff {P : ι → Place k F} (hPinj : Function.Injective P)
    (e : ι → k) (i : ι) :
    P i ∈ (errorDivisor P e).support ↔ e i ≠ 0 := by
  classical
  rw [WeilDivisor.mem_support_iff, coeff_errorDivisor_apply hPinj]
  split_ifs with hi <;> simp [hi]

/-- A place `Q` lies in `(errorDivisor P e).support` iff `Q = P i` for some `i` with `e i ≠ 0`. -/
theorem mem_support_errorDivisor_iff_exists {P : ι → Place k F} (hPinj : Function.Injective P)
    (e : ι → k) (Q : Place k F) :
    Q ∈ (errorDivisor P e).support ↔ ∃ i : ι, e i ≠ 0 ∧ P i = Q := by
  classical
  refine ⟨fun hQ ↦ ?_, ?_⟩
  · rw [WeilDivisor.mem_support_iff] at hQ
    by_contra hnot
    push Not at hnot
    by_cases hex : ∃ i, P i = Q
    · obtain ⟨i, rfl⟩ := hex
      have hei : e i = 0 := by
        by_contra hne
        exact hnot i hne rfl
      rw [coeff_errorDivisor_apply hPinj] at hQ
      simp [hei] at hQ
    · push Not at hex
      exact hQ (coeff_errorDivisor_of_forall_ne e fun i ↦ (hex i).symm)
  · rintro ⟨i, hei, rfl⟩
    exact (mem_support_errorDivisor_iff hPinj e i).mpr hei

/-- If `e i ≠ 0`, then `WeilDivisor.ofPoint (P i) ≤ errorDivisor P e`. -/
theorem ofPoint_le_errorDivisor {P : ι → Place k F} (e : ι → k) {i : ι} (hei : e i ≠ 0) :
    WeilDivisor.ofPoint (P i) ≤ errorDivisor P e := by
  classical
  rw [errorDivisor_def]
  exact Finset.single_le_sum (fun j _ ↦ WeilDivisor.ofPoint_nonneg (P j))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei⟩)

/-- For rational evaluation places, `deg(D_e) = wt(e)`. -/
@[simp]
theorem degree_errorDivisor [DecidableEq k] {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    (e : ι → k) :
    (errorDivisor P e).degree = hammingNorm e := by
  rw [errorDivisor_def, map_sum]
  simp [Divisor.degree_ofPoint, hP, ← support_card_eq_hammingNorm]

/-- Any function `fe ∈ L(G')` evaluating to `e` along `P` lies in `L(G' - D + D_e)`. -/
theorem mem_riemannRochSpace_sub_add_errorDivisor {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {G' : Divisor k F} (hG' : ∀ i, G'.coeff (P i) = 0)
    {fe : riemannRochSpace G'} {e : ι → k} (hfe : goppaEvalLinearMap hP hG' fe = e) :
    fe.1 ∈ riemannRochSpace (G' - goppaEvalDivisor P + errorDivisor P e) := by
  classical
  rw [mem_riemannRochSpace_iff]
  intro Q
  by_cases hQ : ∃ i, P i = Q
  · obtain ⟨i, rfl⟩ := hQ
    rw [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, hG' i, coeff_goppaEvalDivisor_apply hPinj i,
      coeff_errorDivisor_apply hPinj e i]
    split_ifs with hei
    · simpa [hG' i] using mem_riemannRochSpace_iff.mp fe.2 (P i)
    · push Not at hei
      have h0 : (P i).evalAtRational (hP i)
          ⟨fe.1, mem_integers_of_mem_riemannRochSpace (hG' i) fe.2⟩ = 0 := by
        have := congrFun hfe i
        simpa [hei] using this
      have hlt := ((P i).evalAtRational_eq_zero_iff_valuation_lt_one (hP i) _).mp h0
      rcases eq_or_ne fe.1 0 with hfe0 | hfe0
      · simp [hfe0]
      · have hpos := ((P i).valuation_lt_one_iff_ord_pos hfe0).mp hlt
        rw [(P i).valuation_eq_exp_neg_ord hfe0, WithZero.exp_le_exp]
        omega
  · push Not at hQ
    rw [WeilDivisor.coeff_add, WeilDivisor.coeff_sub,
      coeff_goppaEvalDivisor_of_forall_ne fun i ↦ (hQ i).symm,
      coeff_errorDivisor_of_forall_ne e fun i ↦ (hQ i).symm, sub_zero, add_zero]
    exact mem_riemannRochSpace_iff.mp fe.2 Q

/-- If `Λ ∈ L(F₀)` satisfies `Λ * fe ∈ L(F₀ + G' - D)` where `ev_P(fe) = e`, then
`Λ ∈ L(F₀ - D_e)`. -/
theorem mem_riemannRochSpace_sub_errorDivisor_of_mul_mem {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {F₀ G' : Divisor k F}
    (hG' : ∀ i, G'.coeff (P i) = 0) {fe : riemannRochSpace G'} {e : ι → k}
    (hfe : goppaEvalLinearMap hP hG' fe = e) {Λ : F} (hΛ : Λ ∈ riemannRochSpace F₀)
    (hmul : Λ * fe.1 ∈ riemannRochSpace (F₀ + G' - goppaEvalDivisor P)) :
    Λ ∈ riemannRochSpace (F₀ - errorDivisor P e) := by
  classical
  rw [mem_riemannRochSpace_iff]
  intro Q
  by_cases hQ : ∃ i, P i = Q
  · obtain ⟨i, rfl⟩ := hQ
    rw [WeilDivisor.coeff_sub, coeff_errorDivisor_apply hPinj e i]
    split_ifs with hei
    · obtain ⟨_, _, hval1⟩ := ord_and_valuation_eq_of_eval_ne_zero hP hG' hfe hei
      have hm := mem_riemannRochSpace_iff.mp hmul (P i)
      rw [Valuation.map_mul, hval1, mul_one, WeilDivisor.coeff_sub, WeilDivisor.coeff_add,
        hG' i, add_zero, coeff_goppaEvalDivisor_apply hPinj i] at hm
      exact hm
    · rw [sub_zero]
      exact mem_riemannRochSpace_iff.mp hΛ (P i)
  · push Not at hQ
    rw [WeilDivisor.coeff_sub, coeff_errorDivisor_of_forall_ne e fun i ↦ (hQ i).symm, sub_zero]
    exact mem_riemannRochSpace_iff.mp hΛ Q

end ErrorDivisor

end Papers.arxiv_2103_11188
