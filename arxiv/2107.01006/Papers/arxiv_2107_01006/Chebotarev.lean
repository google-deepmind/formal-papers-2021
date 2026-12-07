module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander J. Sutherland, "G.N. Chebotarev's
   "On the Problem of Resolvents"", arXiv:2107.01006 (v2), https://arxiv.org/abs/2107.01006.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2107_01006.Defs
public import Papers.arxiv_2107_01006.GenericGalois

import Mathlib.Algebra.CharP.IntermediateField
import Papers.arxiv_2107_01006.TangentPlane
import Papers.arxiv_2107_01006.Wiman

/-!
# Chebotarev's $(n - 6)$-Parameter Resolvent Theorem ($n \ge 21$)

This module proves the main theorem of G. N. Chebotarev's 1954 paper "On the Problem of
Resolvents" (English translation `arXiv:2107.01006v2`): for every degree $n \ge 21$ over a
characteristic-zero ground field $k$, the general algebraic equation
$f(x) = x^n + a_1 x^{n-1} + \dots + a_n = 0$ over $k(a_1, \dots, a_n)$ admits an
$(n - 6)$-parameter resolvent (and in fact a normalized $(n - 6)$-parameter resolvent
$y^n + C_6 y^{n-6} + \dots + C_{n-1} y + 1 = 0$).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `chebotarev_admitsNormalizedParamResolvent_of_alternating`,
  `chebotarev_admitsParamResolvent_of_alternating`: for $n \ge 21$, every monic degree-$n$
  polynomial over `M : IntermediateField k Ω` with alternating Galois action admits a normalized
  (hence general) $(n - 6)$-parameter resolvent.
- `chebotarev_genericPoly_admitsNormalizedParamResolvent`,
  `chebotarev_genericPoly_admitsParamResolvent`: for $n \ge 21$ and any ring isomorphism
  `e : GenCoeffField k n ≃+* M₀` into an algebraically closed extension `Ω / k`, the embedded
  generic polynomial admits a normalized (and general) $(n - 6)$-parameter resolvent.
- `genericBaseField`, `genericBaseEquiv`, `genericPolyOverBase`: canonical realization of
  $k(a_1, \dots, a_n)$ and the general degree-$n$ equation inside
  `AlgebraicClosure (GenCoeffField k n)`.
- `wiman_theorem_normalized`, `wiman_theorem`: canonical statements of Wiman's $(m - 5)$-parameter
  resolvent theorem for $m \ge 10$ on `genericPolyOverBase k m`.
- `chebotarev_theorem1_normalized`, `chebotarev_theorem1`: canonical statements of Chebotarev's
  $(n - 6)$-parameter resolvent theorem for $n \ge 21$ on `genericPolyOverBase k n`.
- `chebotarev_n21_rat_witness`: concrete non-vacuity witness over $k = \mathbb{Q}$ at $n = 21$.

## Source correspondence

- `main.tex` (`arXiv:2107.01006v2`):
  - Wiman's $(m - 5)$-parameter resolvent for $m \ge 10$ (lines 278–286):
    `wiman_theorem_normalized`, `wiman_theorem`.
  - Main theorem for $n \ge 21$ (lines 349–382):
    `chebotarev_admitsNormalizedParamResolvent_of_alternating`,
    `chebotarev_admitsParamResolvent_of_alternating`,
    `chebotarev_genericPoly_admitsNormalizedParamResolvent`,
    `chebotarev_genericPoly_admitsParamResolvent`,
    `chebotarev_theorem1_normalized`, `chebotarev_theorem1`.

## Formalization notes

See `README.md#formalization-notes`. Homogeneous Tschirnhaus coordinates from
`chebotarev_five_coeff_zero_tower` avoid empty affine hyperplane intersections while preserving
Tschirnhaus admissibility and nonvanishing constant term via alternating Galois transitivity.
-/

public section

namespace Papers.arxiv_2107_01006

open Polynomial IntermediateField

section FiveCoeffNormalization

private lemma tschirnhausPoly_cast {K : Type*} [Field K] {m n : ℕ} (hmn : m = n)
    (t : Fin n → K) : tschirnhausPoly (t ∘ Fin.cast hmn) = tschirnhausPoly t := by
  rw [tschirnhausPoly_def, tschirnhausPoly_def]
  exact Equiv.sum_comp (Fin.castOrderIso hmn).toEquiv fun i ↦ C (t i) * X ^ (i : ℕ)

private lemma admitsNormalizedParamResolvent_of_five_coeff_zero {k Ω : Type*} [Field k]
    [CharZero k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {n : ℕ} (hn : 7 ≤ n)
    {M₁ : IntermediateField k Ω} {f₁ : M₁[X]} (hf₁_mon : f₁.Monic) (hf₁_sep : f₁.Separable)
    (hf₁_deg : f₁.natDegree = n) {t : Fin n → M₁}
    (hc : ∀ j : ℕ, (hj : j < 5) → tschirnhausCoeff f₁ t ⟨j, by omega⟩ = 0)
    (hadm : Polynomial.TschirnhausAdmissible f₁ (tschirnhausPoly t))
    (hc₀ : (f₁.tschirnhausPolynomial (tschirnhausPoly t)).coeff 0 ≠ 0) :
    AdmitsNormalizedParamResolvent k (n - 6) M₁ f₁ := by
  let T₁ := tschirnhausPoly t
  let c₀ : M₁ := (f₁.tschirnhausPolynomial T₁).coeff 0
  have hc₀_inv : c₀⁻¹ ≠ 0 := inv_ne_zero hc₀
  have : CharZero M₁ := charZero_of_injective_algebraMap (algebraMap k M₁).injective
  obtain ⟨μ₀, hμ₀_pow⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M₁ Ω c₀⁻¹) (by omega : 0 < n)
  refine AdmitsNormalizedParamResolvent.adjoin_root (monic_X_pow_sub_C c₀⁻¹ (by omega))
    (separable_X_pow_sub_C c₀⁻¹ (Nat.cast_ne_zero.mpr (by omega)) hc₀_inv)
    (by rw [natDegree_X_pow_sub_C]; omega)
    ((admitsParamResolvent_one_radical (by omega : 1 ≤ n) hc₀_inv).mono (by omega))
    μ₀ (by simp [hμ₀_pow]) ?_
  let M₂ := M₁ ⊔ adjoin k {μ₀}
  let ι := (IntermediateField.inclusion (le_sup_left : M₁ ≤ M₂)).toRingHom
  let f₂ := f₁.map ι
  let μ : M₂ := ⟨μ₀, (le_sup_right : adjoin k {μ₀} ≤ M₂) (subset_adjoin k {μ₀} rfl)⟩
  have hμ_pow : μ ^ n = (ι c₀)⁻¹ := (algebraMap M₂ Ω).injective <| by
    change μ₀ ^ n = algebraMap M₂ Ω ((ι c₀)⁻¹); rw [hμ₀_pow, map_inv₀]; rfl
  have hμ_ne : μ ≠ 0 := fun h0 ↦
    (inv_ne_zero ((map_ne_zero ι).mpr hc₀)) (by
      rw [h0, zero_pow (by omega)] at hμ_pow; exact hμ_pow.symm)
  let t₂ : Fin n → M₂ := fun i ↦ ι (t i)
  let t' : Fin n → M₂ := μ • t₂
  let T' : M₂[X] := tschirnhausPoly t'
  have hT₂_eq : tschirnhausPoly t₂ = T₁.map ι := by
    simp [tschirnhausPoly_def, Polynomial.map_sum, T₁, t₂]
  have hcoeff_t₂ : ∀ k_idx : Fin n,
      tschirnhausCoeff f₂ t₂ k_idx = ι (tschirnhausCoeff f₁ t k_idx) := fun k_idx ↦ by
    rw [tschirnhausCoeff_def, hT₂_eq, ← Polynomial.map_tschirnhausPolynomial hf₁_mon T₁ ι,
      Polynomial.coeff_map, ← tschirnhausCoeff_def]
  have hf₂_mon : f₂.Monic := hf₁_mon.map ι
  have hf₂_deg : f₂.natDegree = n := (hf₁_mon.natDegree_map ι).trans hf₁_deg
  have hT'_adm : Polynomial.TschirnhausAdmissible f₂ T' := by
    have hadm₁ := (tschirnhausAdmissible_iff_injOn (L := Ω) (IsAlgClosed.splits _)).mp hadm
    rw [tschirnhausAdmissible_iff_injOn (L := Ω) (IsAlgClosed.splits _)]
    have hcomp : (algebraMap M₂ Ω).comp ι = algebraMap M₁ Ω := by ext; rfl
    have hrs : ∀ {r : Ω}, r ∈ f₂.rootSet Ω → r ∈ f₁.rootSet Ω := fun hr ↦ by
      rw [mem_rootSet_of_ne hf₂_mon.ne_zero, aeval_def, eval₂_map, hcomp] at hr
      exact (mem_rootSet_of_ne hf₁_mon.ne_zero).mpr hr
    intro a ha b hb hab
    have haev : ∀ x : Ω, aeval x T' = (μ : Ω) * aeval x T₁ := fun x ↦ by
      simp [T', t', tschirnhausPoly_smul, hT₂_eq, aeval_def, eval₂_map, hcomp]
    dsimp only at hab; rw [haev, haev] at hab
    exact hadm₁ (hrs ha) (hrs hb)
      (mul_left_cancel₀ ((map_ne_zero (algebraMap M₂ Ω)).mpr hμ_ne) hab)
  let P' := f₂.tschirnhausPolynomial T'
  have hP'_mon : P'.Monic := monic_tschirnhausPolynomial hf₂_mon T'
  have hP'_deg : P'.natDegree = n := (natDegree_tschirnhausPolynomial hf₂_mon T').trans hf₂_deg
  have hP'_vanish : ∀ j : ℕ, n - 6 < j → j < n → P'.coeff j = 0 := fun j _ _ ↦ by
    let k_idx : Fin n := ⟨n - 1 - j, by omega⟩
    rw [show j = n - 1 - (k_idx : ℕ) by dsimp [k_idx]; omega,
      (tschirnhausCoeff_def f₂ t' k_idx).symm, tschirnhausCoeff_smul hf₂_mon hf₂_deg μ t₂ k_idx,
      hcoeff_t₂, hc (n - 1 - j) (by omega), map_zero, mul_zero]
  have hP'_zero : P'.coeff 0 = 1 := by
    let k₀ : Fin n := ⟨n - 1, by omega⟩
    have h0_eq : (0 : ℕ) = n - 1 - (k₀ : ℕ) := by dsimp [k₀]; omega
    rw [h0_eq, (tschirnhausCoeff_def f₂ t' k₀).symm,
      tschirnhausCoeff_smul hf₂_mon hf₂_deg μ t₂ k₀,
      show (k₀ : ℕ) + 1 = n by dsimp [k₀]; omega, hcoeff_t₂, tschirnhausCoeff_def, ← h0_eq,
      hμ_pow, inv_mul_cancel₀ ((map_ne_zero ι).mpr hc₀)]
  let v : Fin (n - 6) → M₂ := fun j ↦ P'.coeff ((j : ℕ) + 1)
  refine AdmitsNormalizedParamResolvent.base hf₂_mon hf₁_sep.map <|
    (hasNormalizedParamResolvent_def _ _ _ _).mpr
      ⟨T', v, hT'_adm, fun i ↦ ?_, fun j hsj hjn ↦ hP'_vanish j hsj (hf₂_deg ▸ hjn),
        fun _ ↦ hP'_zero⟩
  change (P'.coeff i : Ω) ∈ adjoin k (Set.range fun j ↦ (v j : Ω))
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [hP'_zero, IntermediateField.coe_one]; exact one_mem _
  · by_cases his : i ≤ n - 6
    · exact subset_adjoin k _ ⟨⟨i - 1, by omega⟩, by simp [v, show i - 1 + 1 = i by omega]⟩
    · by_cases hin : i < n
      · rw [hP'_vanish i (by omega) hin, IntermediateField.coe_zero]; exact zero_mem _
      · rcases eq_or_ne i n with hi_eq | hne
        · have hPn : P'.coeff n = 1 := hP'_deg ▸ hP'_mon.coeff_natDegree
          rw [hi_eq, hPn, IntermediateField.coe_one]; exact one_mem _
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), IntermediateField.coe_zero]
          exact zero_mem _

end FiveCoeffNormalization

section AlternatingAndGeneric

/-- For $n \ge 21$, every monic degree-$n$ polynomial `f : M[X]` over `M : IntermediateField k Ω`
(`CharZero k`, `IsAlgClosed Ω`) whose Galois action in `Ω` contains the alternating group on its
roots admits a normalized $(n - 6)$-parameter resolvent over `M`. -/
theorem chebotarev_admitsNormalizedParamResolvent_of_alternating {k Ω : Type*} [Field k]
    [CharZero k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {n : ℕ} (hn : 21 ≤ n)
    {M : IntermediateField k Ω} {f : M[X]} (hf : f.Monic) (hdeg : f.natDegree = n)
    (halt : HasAlternatingGaloisAction M f) :
    AdmitsNormalizedParamResolvent k (n - 6) M f := by
  obtain ⟨M₁, h₁, t, ht0, hc⟩ := chebotarev_five_coeff_zero_tower hn hf hdeg
  let ι₁ := (IntermediateField.inclusion h₁.le).toRingHom
  let f₁ := f.map ι₁
  have hf₁_mon : f₁.Monic := hf.map ι₁
  have hf₁_deg : f₁.natDegree = n := (hf.natDegree_map ι₁).trans hdeg
  have halt₁ := hasAlternatingGaloisAction_degTower (by omega) (by omega) halt h₁
  let t_cast : Fin f₁.natDegree → M₁ := t ∘ Fin.cast hf₁_deg
  have ht_cast0 : t_cast ≠ 0 := fun h0 ↦ ht0 <| funext fun i ↦ by
    simpa [t_cast] using congrFun h0 (Fin.cast hf₁_deg.symm i)
  have hc1_cast : tschirnhausCoeff f₁ t_cast ⟨0, by omega⟩ = 0 := by
    have hc0 : tschirnhausCoeff f₁ t ⟨0, by omega⟩ = 0 := hc 0 (by decide)
    rw [tschirnhausCoeff_def, Nat.sub_zero] at hc0
    rw [tschirnhausCoeff_def, tschirnhausPoly_cast, Nat.sub_zero, hf₁_deg]; exact hc0
  obtain ⟨hadm_cast, _, hc₀_cast⟩ :=
    tschirnhausAdmissible_and_irreducible_of_alternating (by omega) hf₁_mon halt₁ ht_cast0
      hc1_cast
  rw [tschirnhausPoly_cast] at hadm_cast hc₀_cast
  exact h₁.to_admitsNormalizedParamResolvent
    (fun hg_mon hg_sep _ hg_le ↦
      (admitsParamResolvent_fifteen_of_natDegree_le_twenty hg_mon hg_sep hg_le).mono (by omega))
    (admitsNormalizedParamResolvent_of_five_coeff_zero (by omega) hf₁_mon halt₁.separable hf₁_deg
      hc hadm_cast hc₀_cast)

/-- For $n \ge 21$, every monic degree-$n$ polynomial `f : M[X]` over `M : IntermediateField k Ω`
(`CharZero k`, `IsAlgClosed Ω`) whose Galois action in `Ω` contains the alternating group on its
roots admits an $(n - 6)$-parameter resolvent over `M`. -/
theorem chebotarev_admitsParamResolvent_of_alternating {k Ω : Type*} [Field k] [CharZero k]
    [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {n : ℕ} (hn : 21 ≤ n) {M : IntermediateField k Ω}
    {f : M[X]} (hf : f.Monic) (hdeg : f.natDegree = n)
    (halt : HasAlternatingGaloisAction M f) :
    AdmitsParamResolvent k (n - 6) M f :=
  (chebotarev_admitsNormalizedParamResolvent_of_alternating hn hf hdeg halt).admitsParamResolvent

/-- For $n \ge 21$ and any ring isomorphism `e : GenCoeffField k n ≃+* M₀` into an intermediate
field `M₀ : IntermediateField k Ω` of an algebraically closed extension `Ω / k` (`CharZero k`),
the embedded general polynomial `(genericPoly k n).map e.toRingHom` admits a normalized
$(n - 6)$-parameter resolvent over `M₀`. -/
theorem chebotarev_genericPoly_admitsNormalizedParamResolvent {k Ω : Type*} [Field k] [CharZero k]
    [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {n : ℕ} (hn : 21 ≤ n)
    {M₀ : IntermediateField k Ω} (e : GenCoeffField k n ≃+* M₀) :
    AdmitsNormalizedParamResolvent k (n - 6) M₀ ((genericPoly k n).map e.toRingHom) :=
  chebotarev_admitsNormalizedParamResolvent_of_alternating hn
    ((genericPoly_monic k n).map e.toRingHom)
    (((genericPoly_monic k n).natDegree_map e.toRingHom).trans (genericPoly_natDegree k n))
    (hasAlternatingGaloisAction_of_hasFullSymmetricGaloisGroup e
      (genericPoly_hasFullSymmetricGaloisGroup k n) (IsAlgClosed.splits _))

/-- For $n \ge 21$ and any ring isomorphism `e : GenCoeffField k n ≃+* M₀` into an intermediate
field `M₀ : IntermediateField k Ω` of an algebraically closed extension `Ω / k` (`CharZero k`),
the embedded general polynomial `(genericPoly k n).map e.toRingHom` admits an $(n - 6)$-parameter
resolvent over `M₀`. -/
theorem chebotarev_genericPoly_admitsParamResolvent {k Ω : Type*} [Field k] [CharZero k]
    [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {n : ℕ} (hn : 21 ≤ n)
    {M₀ : IntermediateField k Ω} (e : GenCoeffField k n ≃+* M₀) :
    AdmitsParamResolvent k (n - 6) M₀ ((genericPoly k n).map e.toRingHom) :=
  (chebotarev_genericPoly_admitsNormalizedParamResolvent hn e).admitsParamResolvent

end AlternatingAndGeneric

section CanonicalGenericEquation

/-- The canonical copy of the rational function field $k(a_1, \dots, a_n)$ (`GenCoeffField k n`)
as an `IntermediateField k (AlgebraicClosure (GenCoeffField k n))`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev genericBaseField (k : Type*) [Field k] (n : ℕ) :
    IntermediateField k (AlgebraicClosure (GenCoeffField k n)) :=
  (IsScalarTower.toAlgHom k (GenCoeffField k n) (AlgebraicClosure (GenCoeffField k n))).fieldRange

lemma genericBaseField_def (k : Type*) [Field k] (n : ℕ) :
    genericBaseField k n =
      (IsScalarTower.toAlgHom k (GenCoeffField k n)
        (AlgebraicClosure (GenCoeffField k n))).fieldRange := by
  rfl

/-- The canonical $k$-algebra isomorphism between `GenCoeffField k n` and `genericBaseField k n`. -/
@[nolint defsWithUnderscore]
noncomputable def genericBaseEquiv (k : Type*) [Field k] (n : ℕ) :
    GenCoeffField k n ≃ₐ[k] genericBaseField k n :=
  (IsScalarTower.toAlgHom k (GenCoeffField k n)
    (AlgebraicClosure (GenCoeffField k n))).equivFieldRange

lemma genericBaseEquiv_def (k : Type*) [Field k] (n : ℕ) :
    genericBaseEquiv k n =
      (IsScalarTower.toAlgHom k (GenCoeffField k n)
        (AlgebraicClosure (GenCoeffField k n))).equivFieldRange := by
  rfl

@[simp]
theorem genericBaseEquiv_coe (k : Type*) [Field k] (n : ℕ) (x : GenCoeffField k n) :
    ((genericBaseEquiv k n x : genericBaseField k n) : AlgebraicClosure (GenCoeffField k n)) =
      algebraMap (GenCoeffField k n) (AlgebraicClosure (GenCoeffField k n)) x := by
  rw [genericBaseEquiv_def]
  exact AlgHom.equivFieldRange_apply_coe _ x

/-- The general monic degree-$n$ polynomial $x^n + a_1 x^{n-1} + \dots + a_n$ viewed over
`genericBaseField k n` inside `AlgebraicClosure (GenCoeffField k n)`. -/
@[nolint defsWithUnderscore]
noncomputable def genericPolyOverBase (k : Type*) [Field k] (n : ℕ) :
    (genericBaseField k n)[X] :=
  (genericPoly k n).map (genericBaseEquiv k n).toRingHom

lemma genericPolyOverBase_def (k : Type*) [Field k] (n : ℕ) :
    genericPolyOverBase k n = (genericPoly k n).map (genericBaseEquiv k n).toRingHom := by
  rfl

/-- `genericPolyOverBase k n` is monic for every `n : ℕ`. -/
theorem genericPolyOverBase_monic (k : Type*) [Field k] (n : ℕ) :
    (genericPolyOverBase k n).Monic := by
  rw [genericPolyOverBase_def]
  exact (genericPoly_monic k n).map (genericBaseEquiv k n).toRingHom

/-- `genericPolyOverBase k n` has degree `n` for every `n : ℕ`. -/
@[simp]
theorem genericPolyOverBase_natDegree (k : Type*) [Field k] (n : ℕ) :
    (genericPolyOverBase k n).natDegree = n := by
  rw [genericPolyOverBase_def]
  exact ((genericPoly_monic k n).natDegree_map (genericBaseEquiv k n).toRingHom).trans
    (genericPoly_natDegree k n)

/-- `genericPolyOverBase k n` has alternating Galois action over `genericBaseField k n` inside
`AlgebraicClosure (GenCoeffField k n)`. -/
theorem genericPolyOverBase_hasAlternatingGaloisAction (k : Type*) [Field k] (n : ℕ) :
    HasAlternatingGaloisAction (genericBaseField k n) (genericPolyOverBase k n) := by
  rw [genericPolyOverBase_def]
  exact hasAlternatingGaloisAction_of_hasFullSymmetricGaloisGroup
    (genericBaseEquiv k n).toRingEquiv (genericPoly_hasFullSymmetricGaloisGroup k n)
    (IsAlgClosed.splits _)

/-- `genericPolyOverBase k n` is separable for every `n : ℕ`. -/
theorem genericPolyOverBase_separable (k : Type*) [Field k] (n : ℕ) :
    (genericPolyOverBase k n).Separable :=
  (genericPolyOverBase_hasAlternatingGaloisAction k n).separable

/-- `genericPolyOverBase k n` is irreducible over `genericBaseField k n` for every `n ≥ 3`. -/
theorem genericPolyOverBase_irreducible (k : Type*) [Field k] {n : ℕ} (hn : 3 ≤ n) :
    Irreducible (genericPolyOverBase k n) :=
  (genericPolyOverBase_hasAlternatingGaloisAction k n).irreducible
    (by rw [genericPolyOverBase_natDegree]; exact hn)

/-- **Wiman's $(m - 5)$-parameter resolvent theorem** (normalized form): for every characteristic-0
field `k` and every degree `m ≥ 10`, the general degree-`m` algebraic equation
`genericPolyOverBase k m` over $k(a_1, \dots, a_m)$ admits a normalized $(m - 5)$-parameter
resolvent. -/
theorem wiman_theorem_normalized (k : Type*) [Field k] [CharZero k] {m : ℕ} (hm : 10 ≤ m) :
    AdmitsNormalizedParamResolvent k (m - 5) (genericBaseField k m) (genericPolyOverBase k m) := by
  rw [genericPolyOverBase_def]
  exact wiman_genericPoly_admitsNormalizedParamResolvent hm (genericBaseEquiv k m).toRingEquiv

/-- **Wiman's $(m - 5)$-parameter resolvent theorem**: for every characteristic-0 field `k` and
every degree `m ≥ 10`, the general degree-`m` algebraic equation `genericPolyOverBase k m` over
$k(a_1, \dots, a_m)$ admits an $(m - 5)$-parameter resolvent. -/
theorem wiman_theorem (k : Type*) [Field k] [CharZero k] {m : ℕ} (hm : 10 ≤ m) :
    AdmitsParamResolvent k (m - 5) (genericBaseField k m) (genericPolyOverBase k m) :=
  (wiman_theorem_normalized k hm).admitsParamResolvent

/-- **Chebotarev's $(n - 6)$-parameter resolvent theorem** (normalized form): for every
characteristic-0 field `k` and every degree `n ≥ 21`, the general degree-`n` algebraic equation
`genericPolyOverBase k n` over $k(a_1, \dots, a_n)$ admits a normalized $(n - 6)$-parameter
resolvent. -/
theorem chebotarev_theorem1_normalized (k : Type*) [Field k] [CharZero k] {n : ℕ} (hn : 21 ≤ n) :
    AdmitsNormalizedParamResolvent k (n - 6) (genericBaseField k n) (genericPolyOverBase k n) := by
  rw [genericPolyOverBase_def]
  exact chebotarev_genericPoly_admitsNormalizedParamResolvent hn
    (genericBaseEquiv k n).toRingEquiv

/-- **Chebotarev's $(n - 6)$-parameter resolvent theorem**: for every characteristic-0 field `k`
and every degree `n ≥ 21`, the general degree-`n` algebraic equation `genericPolyOverBase k n`
over $k(a_1, \dots, a_n)$ admits an $(n - 6)$-parameter resolvent. -/
theorem chebotarev_theorem1 (k : Type*) [Field k] [CharZero k] {n : ℕ} (hn : 21 ≤ n) :
    AdmitsParamResolvent k (n - 6) (genericBaseField k n) (genericPolyOverBase k n) :=
  (chebotarev_theorem1_normalized k hn).admitsParamResolvent

/-- Concrete intended-domain witness at $k = \mathbb{Q}$ and $n = 21$: the general degree-$21$
polynomial over $\mathbb{Q}(a_1, \dots, a_{21})$ has full symmetric Galois group $S_{21}$ and,
embedded in `AlgebraicClosure (GenCoeffField ℚ 21)`, is monic, degree-$21$, separable, irreducible,
has alternating Galois action, and admits a normalized $15$-parameter resolvent over
$\mathbb{Q}$. -/
theorem chebotarev_n21_rat_witness :
    let φ := IsScalarTower.toAlgHom ℚ (GenCoeffField ℚ 21) (AlgebraicClosure (GenCoeffField ℚ 21))
    let M₀ : IntermediateField ℚ (AlgebraicClosure (GenCoeffField ℚ 21)) := φ.fieldRange
    let f₀ : M₀[X] := (genericPoly ℚ 21).map φ.equivFieldRange.toRingHom
    (genericPoly ℚ 21).HasFullSymmetricGaloisGroup ∧
      f₀.Monic ∧
      f₀.natDegree = 21 ∧
      f₀.Separable ∧
      Irreducible f₀ ∧
      HasAlternatingGaloisAction M₀ f₀ ∧
      AdmitsNormalizedParamResolvent ℚ 15 M₀ f₀ := by
  dsimp only
  let φ := IsScalarTower.toAlgHom ℚ (GenCoeffField ℚ 21) (AlgebraicClosure (GenCoeffField ℚ 21))
  have hmon : ((genericPoly ℚ 21).map φ.equivFieldRange.toRingHom).Monic :=
    (genericPoly_monic ℚ 21).map φ.equivFieldRange.toRingHom
  have hdeg : ((genericPoly ℚ 21).map φ.equivFieldRange.toRingHom).natDegree = 21 :=
    ((genericPoly_monic ℚ 21).natDegree_map φ.equivFieldRange.toRingHom).trans
      (genericPoly_natDegree ℚ 21)
  have halt : HasAlternatingGaloisAction φ.fieldRange
      ((genericPoly ℚ 21).map φ.equivFieldRange.toRingHom) :=
    hasAlternatingGaloisAction_of_hasFullSymmetricGaloisGroup φ.equivFieldRange.toRingEquiv
      (genericPoly_hasFullSymmetricGaloisGroup ℚ 21) (IsAlgClosed.splits _)
  exact ⟨genericPoly_hasFullSymmetricGaloisGroup ℚ 21, hmon, hdeg, halt.separable,
    halt.irreducible
      (by change 3 ≤ ((genericPoly ℚ 21).map φ.equivFieldRange.toRingHom).natDegree; omega),
    halt,
    chebotarev_genericPoly_admitsNormalizedParamResolvent (le_refl 21)
      φ.equivFieldRange.toRingEquiv⟩

end CanonicalGenericEquation

end Papers.arxiv_2107_01006

end
