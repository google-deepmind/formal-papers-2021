module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven Puchinger, Johan Rosenkilde, Grigory
   Solomatov, "Improved Power Decoding of Algebraic Geometry Codes", arXiv:2105.00178 (v2),
   https://arxiv.org/abs/2105.00178. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2105_00178.DecodingRadius
public import Papers.arxiv_2105_00178.GarciaStichtenoth
public import Papers.arxiv_2105_00178.Suzuki
public import TauCeti.FieldTheory.FunctionField.Hermitian.Basic

import PaperLib.FieldTheory.FunctionField.GoppaCode
import Papers.arxiv_2105_00178.Hermitian
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree

/-!
# Curve Instantiations, Benchmark Code Parameters, and Joint Non-Vacuity

Instantiates pointed algebraic geometry codes on concrete Hermitian, Suzuki, and
Garcia–Stichtenoth function fields, verifies every deterministic curve, code, and decoding-radius
parameter across the benchmark tables, and exhibits a non-degenerate joint decoder witness,
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_00178.exists_onePointGoppaCode`,
  `Papers.arxiv_2105_00178.exists_twoPointGoppaCode`: construction of 1-point (`G = a P_∞`) and
  2-point (`G = a P_∞ + b Q`) `PointedGoppaCode` instances from any algebraic function field having
  sufficiently many rational places.
- `Papers.arxiv_2105_00178.hermitian_H4_table1`,
  `Papers.arxiv_2105_00178.hermitian_H5_table1`,
  `Papers.arxiv_2105_00178.suzuki_S1_table1`,
  `Papers.arxiv_2105_00178.garciaStichtenoth_T4_table1`: concrete function-field coordinates,
  1-point and 2-point divisor shapes, genus, rational place counts, code dimensions, designed
  minimum distances, closed-form bounds, and exact generic decoding radii across all 9 benchmark
  rows.
- `Papers.arxiv_2105_00178.nonvacuous_joint_decoder_instance`: joint non-vacuity witness on a
  1-point Hermitian `H_4` code with nonzero message and nonzero error vector.

## Source correspondence

- `power-decoding-ag.tex` (`arXiv:2105.00178v2`):
  - Section 6, Table 1 Rows 1–2 (`H_4` over `𝔽_{4²}`): `hermitian_H4_table1`.
  - Section 6, Table 1 Rows 3–4 (`H_5` over `𝔽_{5²}`): `hermitian_H5_table1`.
  - Section 6, Table 1 Rows 5–8 (`S_1` over `𝔽_{2⁴}`): `suzuki_S1_table1`.
  - Section 6, Table 1 Row 9 (`T_4` over `𝔽_{4²}`): `garciaStichtenoth_T4_table1`.

## Formalization Notes

- Table 1 Row 3 (`H_5`, `γ = 55, n = 125, s = 2`) prints `ℓ = 5` alongside `τ = 36^+`, whereas
  `τ_max_bound(2, 5) = 24` and `τ_max_bound(2, 3) = 36`; both values are proved in
  `hermitian_H5_table1` (see `README.md#formalization-notes` and
  `Papers/arxiv_2105_00178/ErrataCounterexamples.lean`).
-/

public section

open TauCeti.AlgebraicGeometry
open scoped Matrix

namespace Papers.arxiv_2105_00178

/-! ### Construction of 1-point and 2-point pointed AG evaluation codes -/

section CodeConstruction

private noncomputable def mkOnePointGoppaCode {k F : Type*} [Field k] [Field F] [Algebra k F]
    {n : ℕ} (hF : TauCeti.IsFunctionField k F) (places : Fin n → TauCeti.Place k F)
    (hplaces_inj : Function.Injective places) (hplaces_deg : ∀ i, (places i).degree = 1)
    (Pinf : TauCeti.Place k F) (hPinf_deg : Pinf.degree = 1)
    (hplaces_ne : ∀ i, places i ≠ Pinf) (a : ℤ) : PointedGoppaCode k F n where
  isFunctionField := hF
  places := places
  places_injective := hplaces_inj
  places_degree_eq_one := hplaces_deg
  inftyPlace := Pinf
  inftyPlace_degree_eq_one := hPinf_deg
  places_ne_inftyPlace := hplaces_ne
  divisorG := a • WeilDivisor.ofPoint Pinf
  disjoint_support := by
    rw [Finset.disjoint_left]
    intro P hPG hPD
    rw [Finsupp.mem_support_iff] at hPG hPD
    have hPPinf : P = Pinf := by
      by_contra hne
      change (a • WeilDivisor.ofPoint Pinf).coeff P ≠ 0 at hPG
      rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero] at hPG
      exact hPG rfl
    subst hPPinf
    exact hPD (TauCeti.Divisor.coeff_goppaEvalDivisor_of_forall_ne fun i ↦ (hplaces_ne i).symm)

/-- From any algebraic function field `F / k` with at least `n + 1` distinct rational places,
one obtains a 1-point `PointedGoppaCode k F n` with `G = a P_∞` and `γ = a`. -/
theorem exists_onePointGoppaCode {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (n : ℕ)
    (hplaces : n + 1 ≤ Nat.card {P : TauCeti.Place k F // P.degree = 1}) (a : ℤ) :
    ∃ C : PointedGoppaCode k F n,
      C.divisorG = a • WeilDivisor.ofPoint C.inftyPlace ∧ C.gamma = a := by
  classical
  have hfin : Finite {P : TauCeti.Place k F // P.degree = 1} :=
    Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype {P : TauCeti.Place k F // P.degree = 1} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hplaces
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin (n + 1)) (β := {P : TauCeti.Place k F // P.degree = 1}) (by simpa using hplaces)
  let Pinf : TauCeti.Place k F := (emb ⟨n, Nat.lt_succ_self n⟩).1
  have hPinf_deg : Pinf.degree = 1 := (emb ⟨n, Nat.lt_succ_self n⟩).2
  let places : Fin n → TauCeti.Place k F := fun i ↦ (emb i.castSucc).1
  have hplaces_inj : Function.Injective places := by
    intro i j hij
    have hemb : emb i.castSucc = emb j.castSucc := Subtype.ext hij
    exact Fin.castSucc_injective n (emb.injective hemb)
  have hplaces_deg : ∀ i : Fin n, (places i).degree = 1 := fun i ↦ (emb i.castSucc).2
  have hplaces_ne : ∀ i : Fin n, places i ≠ Pinf := by
    intro i heq
    have hemb : emb i.castSucc = emb ⟨n, Nat.lt_succ_self n⟩ := Subtype.ext heq
    have hval := congrArg (Fin.val : Fin (n + 1) → ℕ) (emb.injective hemb)
    dsimp at hval
    omega
  let C := mkOnePointGoppaCode hF places hplaces_inj hplaces_deg Pinf hPinf_deg hplaces_ne a
  refine ⟨C, rfl, ?_⟩
  rw [C.gamma_def]
  dsimp only [C, mkOnePointGoppaCode]
  rw [TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint, hPinf_deg, Nat.cast_one,
    mul_one]

/-- From any algebraic function field `F / k` with at least `n + 2` distinct rational places,
one obtains a 2-point `PointedGoppaCode k F n` with `G = a P_∞ + b Q` (`Q` a rational place
distinct from `P_0, …, P_{n-1}, P_∞`) and `γ = a + b`. -/
theorem exists_twoPointGoppaCode {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (n : ℕ)
    (hplaces : n + 2 ≤ Nat.card {P : TauCeti.Place k F // P.degree = 1}) (a b : ℤ) :
    ∃ (C : PointedGoppaCode k F n) (Q : TauCeti.Place k F),
      Q.degree = 1 ∧ Q ≠ C.inftyPlace ∧ (∀ i, Q ≠ C.places i) ∧
      C.divisorG = a • WeilDivisor.ofPoint C.inftyPlace + b • WeilDivisor.ofPoint Q ∧
      C.gamma = a + b := by
  classical
  have hfin : Finite {P : TauCeti.Place k F // P.degree = 1} :=
    Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype {P : TauCeti.Place k F // P.degree = 1} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hplaces
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin (n + 2)) (β := {P : TauCeti.Place k F // P.degree = 1}) (by simpa using hplaces)
  let Pinf : TauCeti.Place k F := (emb ⟨n, by omega⟩).1
  have hPinf_deg : Pinf.degree = 1 := (emb ⟨n, by omega⟩).2
  let Q : TauCeti.Place k F := (emb ⟨n + 1, by omega⟩).1
  have hQ_deg : Q.degree = 1 := (emb ⟨n + 1, by omega⟩).2
  let places : Fin n → TauCeti.Place k F := fun i ↦ (emb ⟨i.1, by omega⟩).1
  have hplaces_inj : Function.Injective places := by
    intro i j hij
    have hemb : emb ⟨i.1, by omega⟩ = emb ⟨j.1, by omega⟩ := Subtype.ext hij
    exact Fin.ext (congrArg (Fin.val : Fin (n + 2) → ℕ) (emb.injective hemb))
  have hplaces_deg : ∀ i : Fin n, (places i).degree = 1 := fun i ↦ (emb ⟨i.1, by omega⟩).2
  have hplaces_ne : ∀ i : Fin n, places i ≠ Pinf := by
    intro i heq
    have hval := congrArg (Fin.val : Fin (n + 2) → ℕ) (emb.injective (Subtype.ext heq))
    dsimp at hval
    omega
  have hQ_ne_Pinf : Q ≠ Pinf := by
    intro heq
    have hval := congrArg (Fin.val : Fin (n + 2) → ℕ) (emb.injective (Subtype.ext heq))
    dsimp at hval
    omega
  have hQ_ne_places : ∀ i : Fin n, Q ≠ places i := by
    intro i heq
    have hval := congrArg (Fin.val : Fin (n + 2) → ℕ) (emb.injective (Subtype.ext heq))
    dsimp at hval
    omega
  let G : TauCeti.Divisor k F := a • WeilDivisor.ofPoint Pinf + b • WeilDivisor.ofPoint Q
  have hdisj : Disjoint G.support (TauCeti.Divisor.goppaEvalDivisor places).support := by
    rw [Finset.disjoint_left]
    intro P hPG hPD
    rw [Finsupp.mem_support_iff] at hPG hPD
    have hPor : P = Pinf ∨ P = Q := by
      by_contra hnor
      push Not at hnor
      change (a • WeilDivisor.ofPoint Pinf + b • WeilDivisor.ofPoint Q).coeff P ≠ 0 at hPG
      rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_of_ne hnor.1, WeilDivisor.coeff_ofPoint_of_ne hnor.2,
        mul_zero, mul_zero, add_zero] at hPG
      exact hPG rfl
    have hPne_places : ∀ i : Fin n, P ≠ places i := by
      rcases hPor with rfl | rfl
      · exact fun i ↦ (hplaces_ne i).symm
      · exact hQ_ne_places
    exact hPD (TauCeti.Divisor.coeff_goppaEvalDivisor_of_forall_ne hPne_places)
  let C : PointedGoppaCode k F n :=
    { isFunctionField := hF
      places := places
      places_injective := hplaces_inj
      places_degree_eq_one := hplaces_deg
      inftyPlace := Pinf
      inftyPlace_degree_eq_one := hPinf_deg
      places_ne_inftyPlace := hplaces_ne
      divisorG := G
      disjoint_support := hdisj }
  refine ⟨C, Q, hQ_deg, hQ_ne_Pinf, hQ_ne_places, rfl, ?_⟩
  rw [C.gamma_def]
  dsimp only [C, G]
  rw [TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_zsmul,
    TauCeti.Divisor.degree_ofPoint, TauCeti.Divisor.degree_ofPoint, hPinf_deg, hQ_deg]
  push_cast
  ring

end CodeConstruction

/-! ### Benchmark curve and code parameter instantiations (`H_4`, `H_5`, `S_1`, `T_4`) -/

section BenchmarkInstantiations

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Hermitian `H_4` over `𝔽_{16}` (`g = 6`, `65` rational places) with 1-point code
(`γ = 15, n = 64, k = 10, d^* = 49, τ_max(2, 4) = 29`) and 2-point code
(`γ = 10 + 5 = 15, n = 63, k = 10, d^* = 48, τ_max(2, 4) = 28`), verifying both
`TauCeti.IsHermitianCoordinates`, explicit divisor shapes, and exact generic `decodingRadius`. -/
theorem hermitian_H4_table1 :
    ∃ (F : Type) (_ : Field F) (_ : Algebra (GaloisField 2 4) F),
      TauCeti.IsFunctionField (GaloisField 2 4) F ∧
      (∃ x y : F, TauCeti.IsHermitianCoordinates (GaloisField 2 4) 4 x y) ∧
      TauCeti.genus (GaloisField 2 4) F = 6 ∧
      Nat.card {P : TauCeti.Place (GaloisField 2 4) F // P.degree = 1} = 65 ∧
      (∃ C₁ : PointedGoppaCode (GaloisField 2 4) F 64,
        C₁.divisorG = (15 : ℤ) • WeilDivisor.ofPoint C₁.inftyPlace ∧
        C₁.gamma = 15 ∧
        Module.finrank (GaloisField 2 4) C₁.evalCode = 10 ∧
        C₁.designedMinDist = 49 ∧
        C₁.tauMaxBound 2 4 = 29 ∧
        ∀ ρ : ℤ, (64 : ℤ) ≤ C₁.gamma + ρ → C₁.decodingRadius 2 4 ρ = 29) ∧
      (∃ (C₂ : PointedGoppaCode (GaloisField 2 4) F 63)
         (Q : TauCeti.Place (GaloisField 2 4) F),
        Q.degree = 1 ∧ Q ≠ C₂.inftyPlace ∧ (∀ i, Q ≠ C₂.places i) ∧
        C₂.divisorG =
          (10 : ℤ) • WeilDivisor.ofPoint C₂.inftyPlace + (5 : ℤ) • WeilDivisor.ofPoint Q ∧
        C₂.gamma = 15 ∧
        Module.finrank (GaloisField 2 4) C₂.evalCode = 10 ∧
        C₂.designedMinDist = 48 ∧
        C₂.tauMaxBound 2 4 = 28 ∧
        ∀ ρ : ℤ, (63 : ℤ) ≤ C₂.gamma + ρ → C₂.decodingRadius 2 4 ρ = 28) := by
  let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite _
  obtain ⟨F, _, _, hF, x, y, hH⟩ :=
    exists_hermitianFunctionField (GaloisField 2 4) (q := 4) (by decide)
  have hcardK : Fintype.card (GaloisField 2 4) = 4 ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by decide)]
    norm_num
  have hg2 := hermitian_genus_eq (p := 2) (r := 2) (q := 4) rfl (by decide) hH
  have hg : TauCeti.genus (GaloisField 2 4) F = 6 := by omega
  have hplaces := hermitian_natCard_degree_one_places
    (p := 2) (r := 2) (q := 4) rfl (by decide) hcardK hH
  obtain ⟨C₁, hG₁, hγ₁⟩ := exists_onePointGoppaCode hF 64 (by omega) 15
  have hk₁ : Module.finrank (GaloisField 2 4) C₁.evalCode = 10 := by
    have hfr := C₁.finrank_evalCode_of_degree_lt (by omega : C₁.gamma < (64 : ℤ))
    have hdim₁ :=
      TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
        C₁.isFunctionField C₁.isIntegrallyClosedIn
        (by rw [← C₁.gamma_def, hg, hγ₁]; omega :
          2 * (TauCeti.genus (GaloisField 2 4) F : ℤ) - 1 ≤ TauCeti.Divisor.degree C₁.divisorG)
    rw [← C₁.gamma_def, hg, hγ₁] at hdim₁
    omega
  have hd₁ : C₁.designedMinDist = 49 := by
    rw [C₁.designedMinDist_def, hγ₁]
    omega
  have hτ₁ : C₁.tauMaxBound 2 4 = 29 := by
    rw [PointedGoppaCode.tauMaxBound_def, PointedGoppaCode.tauMaxReal_def, hγ₁]
    norm_num
  have hrad₁ : ∀ ρ : ℤ, (64 : ℤ) ≤ C₁.gamma + ρ → C₁.decodingRadius 2 4 ρ = 29 := fun ρ hρn ↦ by
    rw [C₁.decodingRadius_eq_tauMaxBound (by decide) (by decide) (by omega) (by omega) hρn
      (by rw [C₁.genus_def, hg, hτ₁]; omega), hτ₁]
  obtain ⟨C₂, Q, hQdeg, hQne, hQpl, hG₂, hγ₂⟩ := exists_twoPointGoppaCode hF 63 (by omega) 10 5
  have hk₂ : Module.finrank (GaloisField 2 4) C₂.evalCode = 10 := by
    have hfr := C₂.finrank_evalCode_of_degree_lt (by omega : C₂.gamma < (63 : ℤ))
    have hdim₂ :=
      TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
        C₂.isFunctionField C₂.isIntegrallyClosedIn
        (by rw [← C₂.gamma_def, hg, hγ₂]; omega :
          2 * (TauCeti.genus (GaloisField 2 4) F : ℤ) - 1 ≤ TauCeti.Divisor.degree C₂.divisorG)
    rw [← C₂.gamma_def, hg, hγ₂] at hdim₂
    omega
  have hd₂ : C₂.designedMinDist = 48 := by
    rw [C₂.designedMinDist_def, hγ₂]
    omega
  have hτ₂ : C₂.tauMaxBound 2 4 = 28 := by
    rw [PointedGoppaCode.tauMaxBound_def, PointedGoppaCode.tauMaxReal_def, hγ₂]
    norm_num
  have hrad₂ : ∀ ρ : ℤ, (63 : ℤ) ≤ C₂.gamma + ρ → C₂.decodingRadius 2 4 ρ = 28 := fun ρ hρn ↦ by
    rw [C₂.decodingRadius_eq_tauMaxBound (by decide) (by decide) (by omega) (by omega) hρn
      (by rw [C₂.genus_def, hg, hτ₂]; omega), hτ₂]
  exact ⟨F, inferInstance, inferInstance, hF, ⟨x, y, hH⟩, hg, hplaces,
    ⟨C₁, hG₁, hγ₁, hk₁, hd₁, hτ₁, hrad₁⟩,
    ⟨C₂, Q, hQdeg, hQne, hQpl, hG₂, hγ₂, hk₂, hd₂, hτ₂, hrad₂⟩⟩

/-- Hermitian `H_5` over `𝔽_{25}` (`g = 10`, `126` rational places) with 1-point code
(`γ = 55, n = 125, k = 46, d^* = 70, τ_max(2, 3) = 36` and `τ_max(2, 5) = 24`) and 2-point code
(`γ = 30 + 25 = 55, n = 124, k = 46, d^* = 69, τ_max(2, 3) = 35`). -/
theorem hermitian_H5_table1 :
    ∃ (F : Type) (_ : Field F) (_ : Algebra (GaloisField 5 2) F),
      TauCeti.IsFunctionField (GaloisField 5 2) F ∧
      (∃ x y : F, TauCeti.IsHermitianCoordinates (GaloisField 5 2) 5 x y) ∧
      TauCeti.genus (GaloisField 5 2) F = 10 ∧
      Nat.card {P : TauCeti.Place (GaloisField 5 2) F // P.degree = 1} = 126 ∧
      (∃ C₁ : PointedGoppaCode (GaloisField 5 2) F 125,
        C₁.divisorG = (55 : ℤ) • WeilDivisor.ofPoint C₁.inftyPlace ∧
        C₁.gamma = 55 ∧
        Module.finrank (GaloisField 5 2) C₁.evalCode = 46 ∧
        C₁.designedMinDist = 70 ∧
        C₁.tauMaxBound 2 3 = 36 ∧
        C₁.tauMaxBound 2 5 = 24 ∧
        ∀ ρ : ℤ, (125 : ℤ) ≤ C₁.gamma + ρ → C₁.decodingRadius 2 3 ρ = 36) ∧
      (∃ (C₂ : PointedGoppaCode (GaloisField 5 2) F 124)
         (Q : TauCeti.Place (GaloisField 5 2) F),
        Q.degree = 1 ∧ Q ≠ C₂.inftyPlace ∧ (∀ i, Q ≠ C₂.places i) ∧
        C₂.divisorG =
          (30 : ℤ) • WeilDivisor.ofPoint C₂.inftyPlace + (25 : ℤ) • WeilDivisor.ofPoint Q ∧
        C₂.gamma = 55 ∧
        Module.finrank (GaloisField 5 2) C₂.evalCode = 46 ∧
        C₂.designedMinDist = 69 ∧
        C₂.tauMaxBound 2 3 = 35 ∧
        ∀ ρ : ℤ, (124 : ℤ) ≤ C₂.gamma + ρ → C₂.decodingRadius 2 3 ρ = 35) := by
  let _ : Fintype (GaloisField 5 2) := Fintype.ofFinite _
  obtain ⟨F, _, _, hF, x, y, hH⟩ :=
    exists_hermitianFunctionField (GaloisField 5 2) (q := 5) (by decide)
  have hcardK : Fintype.card (GaloisField 5 2) = 5 ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 5 2 (by decide)]
  have hg2 := hermitian_genus_eq (p := 5) (r := 1) (q := 5) rfl (by decide) hH
  have hg : TauCeti.genus (GaloisField 5 2) F = 10 := by omega
  have hplaces := hermitian_natCard_degree_one_places
    (p := 5) (r := 1) (q := 5) rfl (by decide) hcardK hH
  obtain ⟨C₁, hG₁, hγ₁⟩ := exists_onePointGoppaCode hF 125 (by omega) 55
  have hk₁ : Module.finrank (GaloisField 5 2) C₁.evalCode = 46 := by
    have hfr := C₁.finrank_evalCode_of_degree_lt (by omega : C₁.gamma < (125 : ℤ))
    have hdim₁ :=
      TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
        C₁.isFunctionField C₁.isIntegrallyClosedIn
        (by rw [← C₁.gamma_def, hg, hγ₁]; omega :
          2 * (TauCeti.genus (GaloisField 5 2) F : ℤ) - 1 ≤ TauCeti.Divisor.degree C₁.divisorG)
    rw [← C₁.gamma_def, hg, hγ₁] at hdim₁
    omega
  have hd₁ : C₁.designedMinDist = 70 := by
    rw [C₁.designedMinDist_def, hγ₁]
    omega
  have hτ₁_3 : C₁.tauMaxBound 2 3 = 36 := by
    rw [PointedGoppaCode.tauMaxBound_def, PointedGoppaCode.tauMaxReal_def, hγ₁]
    norm_num
  have hτ₁_5 : C₁.tauMaxBound 2 5 = 24 := by
    rw [PointedGoppaCode.tauMaxBound_def, PointedGoppaCode.tauMaxReal_def, hγ₁]
    norm_num
  have hrad₁ : ∀ ρ : ℤ, (125 : ℤ) ≤ C₁.gamma + ρ → C₁.decodingRadius 2 3 ρ = 36 := fun ρ hρn ↦ by
    rw [C₁.decodingRadius_eq_tauMaxBound (by decide) (by decide) (by omega) (by omega) hρn
      (by rw [C₁.genus_def, hg, hτ₁_3]; omega), hτ₁_3]
  obtain ⟨C₂, Q, hQdeg, hQne, hQpl, hG₂, hγ₂⟩ := exists_twoPointGoppaCode hF 124 (by omega) 30 25
  have hk₂ : Module.finrank (GaloisField 5 2) C₂.evalCode = 46 := by
    have hfr := C₂.finrank_evalCode_of_degree_lt (by omega : C₂.gamma < (124 : ℤ))
    have hdim₂ :=
      TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
        C₂.isFunctionField C₂.isIntegrallyClosedIn
        (by rw [← C₂.gamma_def, hg, hγ₂]; omega :
          2 * (TauCeti.genus (GaloisField 5 2) F : ℤ) - 1 ≤ TauCeti.Divisor.degree C₂.divisorG)
    rw [← C₂.gamma_def, hg, hγ₂] at hdim₂
    omega
  have hd₂ : C₂.designedMinDist = 69 := by
    rw [C₂.designedMinDist_def, hγ₂]
    omega
  have hτ₂ : C₂.tauMaxBound 2 3 = 35 := by
    rw [PointedGoppaCode.tauMaxBound_def, PointedGoppaCode.tauMaxReal_def, hγ₂]
    norm_num
  have hrad₂ : ∀ ρ : ℤ, (124 : ℤ) ≤ C₂.gamma + ρ → C₂.decodingRadius 2 3 ρ = 35 := fun ρ hρn ↦ by
    rw [C₂.decodingRadius_eq_tauMaxBound (by decide) (by decide) (by omega) (by omega) hρn
      (by rw [C₂.genus_def, hg, hτ₂]; omega), hτ₂]
  exact ⟨F, inferInstance, inferInstance, hF, ⟨x, y, hH⟩, hg, hplaces,
    ⟨C₁, hG₁, hγ₁, hk₁, hd₁, hτ₁_3, hτ₁_5, hrad₁⟩,
    ⟨C₂, Q, hQdeg, hQne, hQpl, hG₂, hγ₂, hk₂, hd₂, hτ₂, hrad₂⟩⟩

/-- Suzuki `S_1` (`q₀ = 1, q = 2`) over `𝔽_{16}` (`g = 1`, `25` rational places) with the four
1-point and 2-point benchmark codes (`γ ∈ {12, 4}`, `n ∈ {24, 23}`, `(s, ℓ) ∈ {(2, 2), (2, 6)}`),
verifying `IsSuzukiCoordinates`, explicit divisor shapes, and exact generic `decodingRadius`. -/
theorem suzuki_S1_table1 :
    ∃ (F : Type) (_ : Field F) (_ : Algebra (GaloisField 2 4) F),
      TauCeti.IsFunctionField (GaloisField 2 4) F ∧
      (∃ x y : F, IsSuzukiCoordinates (GaloisField 2 4) 1 x y) ∧
      TauCeti.genus (GaloisField 2 4) F = 1 ∧
      Nat.card {P : TauCeti.Place (GaloisField 2 4) F // P.degree = 1} = 25 ∧
      (∃ C₁ : PointedGoppaCode (GaloisField 2 4) F 24,
        C₁.divisorG = (12 : ℤ) • WeilDivisor.ofPoint C₁.inftyPlace ∧
        C₁.gamma = 12 ∧ Module.finrank (GaloisField 2 4) C₁.evalCode = 12 ∧
        C₁.designedMinDist = 12 ∧ C₁.tauMaxBound 2 2 = 5 ∧
        ∀ ρ : ℤ, (24 : ℤ) ≤ C₁.gamma + ρ → C₁.decodingRadius 2 2 ρ = 5) ∧
      (∃ (C₂ : PointedGoppaCode (GaloisField 2 4) F 23)
         (Q₂ : TauCeti.Place (GaloisField 2 4) F),
        Q₂.degree = 1 ∧ Q₂ ≠ C₂.inftyPlace ∧ (∀ i, Q₂ ≠ C₂.places i) ∧
        C₂.divisorG =
          (6 : ℤ) • WeilDivisor.ofPoint C₂.inftyPlace + (6 : ℤ) • WeilDivisor.ofPoint Q₂ ∧
        C₂.gamma = 12 ∧ Module.finrank (GaloisField 2 4) C₂.evalCode = 12 ∧
        C₂.designedMinDist = 11 ∧ C₂.tauMaxBound 2 2 = 5 ∧
        ∀ ρ : ℤ, (23 : ℤ) ≤ C₂.gamma + ρ → C₂.decodingRadius 2 2 ρ = 5) ∧
      (∃ C₃ : PointedGoppaCode (GaloisField 2 4) F 24,
        C₃.divisorG = (4 : ℤ) • WeilDivisor.ofPoint C₃.inftyPlace ∧
        C₃.gamma = 4 ∧ Module.finrank (GaloisField 2 4) C₃.evalCode = 4 ∧
        C₃.designedMinDist = 20 ∧ C₃.tauMaxBound 2 6 = 12 ∧
        ∀ ρ : ℤ, (24 : ℤ) ≤ C₃.gamma + ρ → C₃.decodingRadius 2 6 ρ = 12) ∧
      (∃ (C₄ : PointedGoppaCode (GaloisField 2 4) F 23)
         (Q₄ : TauCeti.Place (GaloisField 2 4) F),
        Q₄.degree = 1 ∧ Q₄ ≠ C₄.inftyPlace ∧ (∀ i, Q₄ ≠ C₄.places i) ∧
        C₄.divisorG =
          (2 : ℤ) • WeilDivisor.ofPoint C₄.inftyPlace + (2 : ℤ) • WeilDivisor.ofPoint Q₄ ∧
        C₄.gamma = 4 ∧ Module.finrank (GaloisField 2 4) C₄.evalCode = 4 ∧
        C₄.designedMinDist = 19 ∧ C₄.tauMaxBound 2 6 = 11 ∧
        ∀ ρ : ℤ, (23 : ℤ) ≤ C₄.gamma + ρ → C₄.decodingRadius 2 6 ρ = 11) := by
  let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite _
  obtain ⟨F, _, _, hF, x, y, hS⟩ :=
    exists_suzukiFunctionField (GaloisField 2 4) (r := 0) (q₀ := 1) rfl
  have hg := suzuki_genus_eq (r := 0) (q₀ := 1) (q := 2) rfl rfl hS
  have hcardK : Fintype.card (GaloisField 2 4) = 16 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by decide)]
    norm_num
  have hplaces := suzuki_q_eq_two_over_gf16_natCard_degree_one_places hcardK hS
  obtain ⟨C₁, hG₁, hγ₁⟩ := exists_onePointGoppaCode hF 24 (by omega) 12
  have hk₁ : Module.finrank (GaloisField 2 4) C₁.evalCode = 12 := by
    have hfr := C₁.finrank_evalCode_of_degree_lt (by omega : C₁.gamma < (24 : ℤ))
    have hdim₁ :=
      TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
        C₁.isFunctionField C₁.isIntegrallyClosedIn
        (by rw [← C₁.gamma_def, hg, hγ₁]; omega :
          2 * (TauCeti.genus (GaloisField 2 4) F : ℤ) - 1 ≤ TauCeti.Divisor.degree C₁.divisorG)
    rw [← C₁.gamma_def, hg, hγ₁] at hdim₁; omega
  have hd₁ : C₁.designedMinDist = 12 := by rw [C₁.designedMinDist_def, hγ₁]; omega
  have hτ₁ : C₁.tauMaxBound 2 2 = 5 := by
    rw [PointedGoppaCode.tauMaxBound_def, PointedGoppaCode.tauMaxReal_def, hγ₁]; norm_num
  have hrad₁ : ∀ ρ : ℤ, (24 : ℤ) ≤ C₁.gamma + ρ → C₁.decodingRadius 2 2 ρ = 5 := fun ρ hρn ↦ by
    rw [C₁.decodingRadius_eq_tauMaxBound (by decide) (by decide) (by omega) (by omega) hρn
      (by rw [C₁.genus_def, hg, hτ₁]; omega), hτ₁]
  obtain ⟨C₂, Q₂, hQ₂deg, hQ₂ne, hQ₂pl, hG₂, hγ₂⟩ := exists_twoPointGoppaCode hF 23 (by omega) 6 6
  have hk₂ : Module.finrank (GaloisField 2 4) C₂.evalCode = 12 := by
    have hfr := C₂.finrank_evalCode_of_degree_lt (by omega : C₂.gamma < (23 : ℤ))
    have hdim₂ :=
      TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
        C₂.isFunctionField C₂.isIntegrallyClosedIn
        (by rw [← C₂.gamma_def, hg, hγ₂]; omega :
          2 * (TauCeti.genus (GaloisField 2 4) F : ℤ) - 1 ≤ TauCeti.Divisor.degree C₂.divisorG)
    rw [← C₂.gamma_def, hg, hγ₂] at hdim₂; omega
  have hd₂ : C₂.designedMinDist = 11 := by rw [C₂.designedMinDist_def, hγ₂]; omega
  have hτ₂ : C₂.tauMaxBound 2 2 = 5 := by
    rw [PointedGoppaCode.tauMaxBound_def, PointedGoppaCode.tauMaxReal_def, hγ₂]; norm_num
  have hrad₂ : ∀ ρ : ℤ, (23 : ℤ) ≤ C₂.gamma + ρ → C₂.decodingRadius 2 2 ρ = 5 := fun ρ hρn ↦ by
    rw [C₂.decodingRadius_eq_tauMaxBound (by decide) (by decide) (by omega) (by omega) hρn
      (by rw [C₂.genus_def, hg, hτ₂]; omega), hτ₂]
  obtain ⟨C₃, hG₃, hγ₃⟩ := exists_onePointGoppaCode hF 24 (by omega) 4
  have hk₃ : Module.finrank (GaloisField 2 4) C₃.evalCode = 4 := by
    have hfr := C₃.finrank_evalCode_of_degree_lt (by omega : C₃.gamma < (24 : ℤ))
    have hdim₃ :=
      TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
        C₃.isFunctionField C₃.isIntegrallyClosedIn
        (by rw [← C₃.gamma_def, hg, hγ₃]; omega :
          2 * (TauCeti.genus (GaloisField 2 4) F : ℤ) - 1 ≤ TauCeti.Divisor.degree C₃.divisorG)
    rw [← C₃.gamma_def, hg, hγ₃] at hdim₃; omega
  have hd₃ : C₃.designedMinDist = 20 := by rw [C₃.designedMinDist_def, hγ₃]; omega
  have hτ₃ : C₃.tauMaxBound 2 6 = 12 := by
    rw [PointedGoppaCode.tauMaxBound_def, PointedGoppaCode.tauMaxReal_def, hγ₃]; norm_num
  have hrad₃ : ∀ ρ : ℤ, (24 : ℤ) ≤ C₃.gamma + ρ → C₃.decodingRadius 2 6 ρ = 12 := fun ρ hρn ↦ by
    rw [C₃.decodingRadius_eq_tauMaxBound (by decide) (by decide) (by omega) (by omega) hρn
      (by rw [C₃.genus_def, hg, hτ₃]; omega), hτ₃]
  obtain ⟨C₄, Q₄, hQ₄deg, hQ₄ne, hQ₄pl, hG₄, hγ₄⟩ := exists_twoPointGoppaCode hF 23 (by omega) 2 2
  have hk₄ : Module.finrank (GaloisField 2 4) C₄.evalCode = 4 := by
    have hfr := C₄.finrank_evalCode_of_degree_lt (by omega : C₄.gamma < (23 : ℤ))
    have hdim₄ :=
      TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
        C₄.isFunctionField C₄.isIntegrallyClosedIn
        (by rw [← C₄.gamma_def, hg, hγ₄]; omega :
          2 * (TauCeti.genus (GaloisField 2 4) F : ℤ) - 1 ≤ TauCeti.Divisor.degree C₄.divisorG)
    rw [← C₄.gamma_def, hg, hγ₄] at hdim₄; omega
  have hd₄ : C₄.designedMinDist = 19 := by rw [C₄.designedMinDist_def, hγ₄]; omega
  have hτ₄ : C₄.tauMaxBound 2 6 = 11 := by
    rw [PointedGoppaCode.tauMaxBound_def, PointedGoppaCode.tauMaxReal_def, hγ₄]; norm_num
  have hrad₄ : ∀ ρ : ℤ, (23 : ℤ) ≤ C₄.gamma + ρ → C₄.decodingRadius 2 6 ρ = 11 := fun ρ hρn ↦ by
    rw [C₄.decodingRadius_eq_tauMaxBound (by decide) (by decide) (by omega) (by omega) hρn
      (by rw [C₄.genus_def, hg, hτ₄]; omega), hτ₄]
  exact ⟨F, inferInstance, inferInstance, hF, ⟨x, y, hS⟩, hg, hplaces,
    ⟨C₁, hG₁, hγ₁, hk₁, hd₁, hτ₁, hrad₁⟩,
    ⟨C₂, Q₂, hQ₂deg, hQ₂ne, hQ₂pl, hG₂, hγ₂, hk₂, hd₂, hτ₂, hrad₂⟩,
    ⟨C₃, hG₃, hγ₃, hk₃, hd₃, hτ₃, hrad₃⟩,
    ⟨C₄, Q₄, hQ₄deg, hQ₄ne, hQ₄pl, hG₄, hγ₄, hk₄, hd₄, hτ₄, hrad₄⟩⟩

/-- Garcia–Stichtenoth `T_4` over `𝔽_{16}` (`g = 9`, `56` rational places) with 1-point code
(`G = 15 P_∞`, `γ = 15, n = 55, k = 7, d^* = 40, τ_max(2, 4) = 23`), verifying
`IsGarciaStichtenothCoordinates`, explicit 1-point divisor shape, and exact generic
`decodingRadius`. -/
theorem garciaStichtenoth_T4_table1 :
    ∃ (F : Type) (_ : Field F) (_ : Algebra (GaloisField 2 4) F),
      TauCeti.IsFunctionField (GaloisField 2 4) F ∧
      (∃ x y : F, IsGarciaStichtenothCoordinates (GaloisField 2 4) 4 x y) ∧
      TauCeti.genus (GaloisField 2 4) F = 9 ∧
      Nat.card {P : TauCeti.Place (GaloisField 2 4) F // P.degree = 1} = 56 ∧
      ∃ C : PointedGoppaCode (GaloisField 2 4) F 55,
        C.divisorG = (15 : ℤ) • WeilDivisor.ofPoint C.inftyPlace ∧
        C.gamma = 15 ∧
        Module.finrank (GaloisField 2 4) C.evalCode = 7 ∧
        C.designedMinDist = 40 ∧
        C.tauMaxBound 2 4 = 23 ∧
        ∀ ρ : ℤ, (55 : ℤ) ≤ C.gamma + ρ → C.decodingRadius 2 4 ρ = 23 := by
  let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite _
  obtain ⟨F, _, _, hF, x, y, hT⟩ :=
    exists_garciaStichtenothFunctionField (GaloisField 2 4) (q := 4) (by decide)
  have hcardK : Fintype.card (GaloisField 2 4) = 4 ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by decide)]
    norm_num
  have hg := garciaStichtenoth_genus_eq (p := 2) (r := 2) (q := 4) rfl (by decide) hcardK hT
  have hg9 : TauCeti.genus (GaloisField 2 4) F = 9 := by rw [hg]; norm_num
  have hplaces := garciaStichtenoth_natCard_degree_one_places
    (p := 2) (r := 2) (q := 4) rfl (by decide) hcardK hT
  obtain ⟨Pinf, hPinf_deg, hdim15⟩ :=
    garciaStichtenoth_exists_place_dim_fifteen_eq_seven hcardK hT
  classical
  have hfin : Finite {P : TauCeti.Place (GaloisField 2 4) F // P.degree = 1} :=
    Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype {P : TauCeti.Place (GaloisField 2 4) F // P.degree = 1} := Fintype.ofFinite _
  let PinfSub : {P : TauCeti.Place (GaloisField 2 4) F // P.degree = 1} := ⟨Pinf, hPinf_deg⟩
  have hrest_card : Fintype.card {Q : {P : TauCeti.Place (GaloisField 2 4) F // P.degree = 1} //
      Q ≠ PinfSub} = 55 := by
    have hpred : (fun Q : {P : TauCeti.Place (GaloisField 2 4) F // P.degree = 1} ↦ Q ≠ PinfSub) =
        (fun Q ↦ Q ∉ ({PinfSub} : Finset _)) := by
      ext Q
      simp
    simp_rw [hpred]
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_singleton,
      ← Nat.card_eq_fintype_card, hplaces]
    norm_num
  let eqv := Fintype.equivFinOfCardEq hrest_card
  let places : Fin 55 → TauCeti.Place (GaloisField 2 4) F := fun i ↦ (eqv.symm i).1.1
  have hplaces_inj : Function.Injective places := fun i j hij ↦
    eqv.symm.injective (Subtype.ext (Subtype.ext hij))
  have hplaces_deg : ∀ i : Fin 55, (places i).degree = 1 := fun i ↦ (eqv.symm i).1.2
  have hplaces_ne : ∀ i : Fin 55, places i ≠ Pinf := fun i heq ↦
    (eqv.symm i).2 (Subtype.ext heq)
  let C := mkOnePointGoppaCode hF places hplaces_inj hplaces_deg Pinf hPinf_deg hplaces_ne 15
  have hγ : C.gamma = 15 := by
    rw [C.gamma_def]
    dsimp only [C, mkOnePointGoppaCode]
    rw [TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint, hPinf_deg]
    norm_num
  have hk : Module.finrank (GaloisField 2 4) C.evalCode = 7 := by
    have hfr := C.finrank_evalCode_of_degree_lt (by omega : C.gamma < (55 : ℤ))
    exact hfr.trans hdim15
  have hd : C.designedMinDist = 40 := by rw [C.designedMinDist_def, hγ]; omega
  have hτ : C.tauMaxBound 2 4 = 23 := by
    rw [PointedGoppaCode.tauMaxBound_def, PointedGoppaCode.tauMaxReal_def, hγ]; norm_num
  have hrad : ∀ ρ : ℤ, (55 : ℤ) ≤ C.gamma + ρ → C.decodingRadius 2 4 ρ = 23 := fun ρ hρn ↦ by
    rw [C.decodingRadius_eq_tauMaxBound (by decide) (by decide) (by omega) (by omega) hρn
      (by rw [C.genus_def, hg9, hτ]; omega), hτ]
  exact ⟨F, inferInstance, inferInstance, hF, ⟨x, y, hT⟩, hg9, hplaces,
    C, rfl, hγ, hk, hd, hτ, hrad⟩

/-- Joint non-vacuity witness: on a 1-point Hermitian `H_4` code (`n = 64, γ = 15, g = 6, k = 10,
d^* = 49`) satisfying `TauCeti.IsHermitianCoordinates`, every hypothesis bundle of the power
decoder (`IsDecodingSolution`, `IsInterpolator`, `IsErrorLocator`, `IsLinearizedKeyEqSolution`,
and `systemMatrix *ᵥ u = 0`) is jointly inhabited by a nonzero codeword and nonzero error vector. -/
theorem nonvacuous_joint_decoder_instance :
    ∃ (F : Type) (_ : Field F) (_ : Algebra (GaloisField 2 4) F)
      (C : PointedGoppaCode (GaloisField 2 4) F 64)
      (f : F) (e r : Fin 64 → GaloisField 2 4) (ρ : ℤ) (R : F) (lam : ℤ) (Λ : F),
      (∃ x y : F, TauCeti.IsHermitianCoordinates (GaloisField 2 4) 4 x y) ∧
      f ≠ 0 ∧ e ≠ 0 ∧ 0 ≤ ρ ∧ 0 ≤ lam ∧
      C.IsDecodingSolution r f e ∧
      C.IsInterpolator r ρ R ∧
      C.IsErrorLocator e 2 lam Λ ∧
      ∃ (hρ : 0 ≤ ρ)
        (hR : R ∈ TauCeti.riemannRochSpace (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace))
        (hsol : C.IsDecodingSolution r f e) (hinterp : C.IsInterpolator r ρ R)
        (hΛ : C.IsErrorLocator e 2 lam Λ),
        C.systemMatrix 2 4 lam ρ R hρ hR *ᵥ
          C.packVecEquiv 2 4 lam ρ (C.specialSolution hρ hsol hinterp le_rfl hΛ) = 0 := by
  classical
  obtain ⟨F, _, _, _, hcoord, _, _, ⟨C, _, _, hk, _, _, _⟩, _⟩ := hermitian_H4_table1
  have hne_code : C.evalCode ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hk
    omega
  obtain ⟨c, hc_mem, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_code
  rw [PointedGoppaCode.evalCode_def, TauCeti.Divisor.goppaEvalCode_def,
    LinearMap.mem_range] at hc_mem
  rcases hc_mem with ⟨⟨f, hfG⟩, rfl⟩
  have hf0 : f ≠ 0 := by
    rintro rfl
    apply hc0
    exact map_zero
      (TauCeti.Divisor.goppaEvalLinearMap C.places_degree_eq_one C.coeff_divisorG_eq_zero)
  let e : Fin 64 → GaloisField 2 4 := fun i ↦ if i = ⟨0, by decide⟩ then 1 else 0
  have he0 : e ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, by decide⟩
    simp [e] at this
  let r : Fin 64 → GaloisField 2 4 := C.evalWord f + e
  have hsol : C.IsDecodingSolution r f e :=
    (C.isDecodingSolution_def r f e).mpr ⟨hfG, rfl⟩
  obtain ⟨ρ, R, hρ, _, hinterp⟩ := C.exists_isInterpolator_nonneg r
  obtain ⟨lam, Λ, hlam_ge, _, hΛ⟩ :=
    C.exists_isErrorLocator e (s := 2) (lam := 2 * (errorPositions e).card + C.genus) le_rfl
  have hlam0 : 0 ≤ lam := le_trans (by positivity) hlam_ge
  have hR : R ∈ TauCeti.riemannRochSpace (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace) :=
    ((C.isInterpolator_def r ρ R).mp hinterp).1
  refine ⟨F, inferInstance, inferInstance, C, f, e, r, ρ, R, lam, Λ,
    hcoord, hf0, he0, hρ, hlam0, hsol, hinterp, hΛ, hρ, hR, hsol, hinterp, hΛ, ?_⟩
  exact (C.systemMatrix_mulVec_packVec_eq_zero_iff 2 4 lam ρ R hρ hR _).mpr
    ((C.isLinearizedKeyEqSolution_def 2 4 lam ρ R _).mp
      (C.specialSolution_isLinearizedKeyEqSolution (by decide) hρ hsol hinterp le_rfl hΛ)).1

end BenchmarkInstantiations

end Papers.arxiv_2105_00178
