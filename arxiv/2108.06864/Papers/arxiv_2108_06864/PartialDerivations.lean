module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew R. Linshaw, Bailin Song, "Standard
   monomials and invariant theory for arc spaces I: general linear group", arXiv:2108.06864,
   https://arxiv.org/abs/2108.06864, DOI: https://doi.org/10.1142/s021919972350013x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Papers.arxiv_2108_06864.Basic

/-!
# Row/Column Partial Higher Derivations and Bihomogeneous Projections on Arc Matrix Rings

Row-subset and column-subset Hasse–Schmidt higher derivations on matrix arc polynomial rings,
variable-support subalgebras, and the `(degree, jetWeight)` bihomogeneous projection on
`ArcMatPoly` and `arcMinorIdeal` under standard Lean axioms:

1. **Row-subset and column-subset derivations and higher derivations**: partial derivations
   $\partial_N$ (`arcRowPartial`) and $\tilde\partial_K$ (`arcColPartial`), normalized iterative
   higher derivations $\bar\partial_N$ (`arcRowBPartial`) and $\bar{\tilde\partial}_K$
   (`arcColBPartial`), commutativity, multinomial decomposition
   (`arcRowBPartial_eq_sum_piAntidiag`), and row/column support subalgebras
   (`rowSupportedSubalg`, `colSupportedSubalg`).
2. **Bihomogeneous `(degree, jetWeight)` projection**: `bihomogProj`, minor-word homogeneity
   (`bihomogProj_prod_eval_eq_self`, `bihomogProj_prod_eval_eq_zero_of_ne`), and word
   decomposition on `arcMinorIdeal` (`exists_sum_prod_eval_bihomogProj_of_mem_arcMinorIdeal`).

## Source correspondence

- Andrew R. Linshaw and Bailin Song, *Standard monomials and invariant theory for arc spaces I:
  general linear group*, `arXiv:2108.06864v4`: Section 2 (Subsection 2.1), Section 6
  (`sec:proof1.2`), and Section 7.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_06864

open scoped Matrix Function

/-! ### 1. Row-subset and column-subset derivations and higher derivations -/

section PartialDerivations

/-- Entry-filtered $R$-derivation on $R[x^{(k)}_{ij}]$. -/
noncomputable def arcPredPartial (R : Type*) [CommRing R] (p q : ℕ)
    (P : Fin p → Fin q → Prop) [∀ i j, Decidable (P i j)] :
    Derivation R (ArcMatPoly R p q) (ArcMatPoly R p q) :=
  MvPolynomial.mkDerivation R fun v ↦
    if P v.1 v.2.1 then ((v.2.2 + 1 : ℕ) : R) • arcX v.1 v.2.1 (v.2.2 + 1) else 0

private lemma arcPredPartial_arcX (R : Type*) [CommRing R] {p q : ℕ} (P : Fin p → Fin q → Prop)
    [∀ i j, Decidable (P i j)] (i : Fin p) (j : Fin q) (k : ℕ) :
    arcPredPartial R p q P (arcX i j k) =
      if P i j then ((k + 1 : ℕ) : R) • arcX i j (k + 1) else 0 := by
  rw [arcX_def, arcPredPartial, MvPolynomial.mkDerivation_X]

/-- Row-subset $R$-derivation $\partial_N$ on $R[x^{(k)}_{ij}]$. -/
noncomputable def arcRowPartial (R : Type*) [CommRing R] (p q : ℕ) (N : Finset (Fin p)) :
    Derivation R (ArcMatPoly R p q) (ArcMatPoly R p q) := arcPredPartial R p q (fun i _ ↦ i ∈ N)

@[simp, grind =]
theorem arcRowPartial_arcX (R : Type*) [CommRing R] {p q : ℕ} (N : Finset (Fin p))
    (i : Fin p) (j : Fin q) (k : ℕ) : arcRowPartial R p q N (arcX i j k) =
      if i ∈ N then ((k + 1 : ℕ) : R) • arcX i j (k + 1) else 0 :=
  arcPredPartial_arcX R (fun i _ ↦ i ∈ N) i j k

@[simp, grind =] theorem arcRowPartial_univ (R : Type*) [CommRing R] (p q : ℕ) :
    arcRowPartial R p q Finset.univ = arcPartial R p q := by
  apply MvPolynomial.derivation_ext; rintro ⟨i, j, k⟩; simp [← arcX_def]

/-- Column-subset $R$-derivation $\tilde\partial_K$ on $R[x^{(k)}_{ij}]$. -/
noncomputable def arcColPartial (R : Type*) [CommRing R] (p q : ℕ) (K : Finset (Fin q)) :
    Derivation R (ArcMatPoly R p q) (ArcMatPoly R p q) := arcPredPartial R p q (fun _ j ↦ j ∈ K)

@[simp, grind =]
theorem arcColPartial_arcX (R : Type*) [CommRing R] {p q : ℕ} (K : Finset (Fin q))
    (i : Fin p) (j : Fin q) (k : ℕ) : arcColPartial R p q K (arcX i j k) =
      if j ∈ K then ((k + 1 : ℕ) : R) • arcX i j (k + 1) else 0 :=
  arcPredPartial_arcX R (fun _ j ↦ j ∈ K) i j k

@[simp, grind =] theorem arcColPartial_univ (R : Type*) [CommRing R] (p q : ℕ) :
    arcColPartial R p q Finset.univ = arcPartial R p q := by
  apply MvPolynomial.derivation_ext; rintro ⟨i, j, k⟩; simp [← arcX_def]

/-- Entry-filtered power-series Taylor coaction shifting coordinates where $P(i, j)$ holds. -/
noncomputable def arcPredTaylorHom (R : Type*) [CommRing R] (p q : ℕ)
    (P : Fin p → Fin q → Prop) [∀ i j, Decidable (P i j)] :
    ArcMatPoly R p q →ₐ[R] PowerSeries (ArcMatPoly R p q) :=
  MvPolynomial.aeval fun v : ArcMatVar p q ↦ PowerSeries.mk fun l ↦
    if P v.1 v.2.1 then (v.2.2 + l).choose l • arcX v.1 v.2.1 (v.2.2 + l)
    else if l = 0 then arcX v.1 v.2.1 v.2.2 else 0

/-- Entry-filtered Hasse–Schmidt higher derivation on $R[x^{(k)}_{ij}]$. -/
noncomputable def arcPredBPartial (R : Type*) [CommRing R] (p q : ℕ)
    (P : Fin p → Fin q → Prop) [∀ i j, Decidable (P i j)] :
    Algebra.HigherDerivation R (ArcMatPoly R p q) where
  toFun l := ((PowerSeries.coeff l).restrictScalars R).comp (arcPredTaylorHom R p q P).toLinearMap
  map_one' l := by simp [PowerSeries.coeff_one]
  leibniz' l a b := by simp [PowerSeries.coeff_mul]

private lemma arcPredBPartial_arcX (R : Type*) [CommRing R] {p q : ℕ} (P : Fin p → Fin q → Prop)
    [∀ i j, Decidable (P i j)] (l : ℕ) (i : Fin p) (j : Fin q) (k : ℕ) :
    arcPredBPartial R p q P l (arcX i j k) =
      if P i j then (k + l).choose l • arcX i j (k + l) else if l = 0 then arcX i j k else 0 := by
  change PowerSeries.coeff l (arcPredTaylorHom R p q P (arcX i j k)) = _
  simp [arcPredTaylorHom, arcX_def]

/-- Row-subset Hasse–Schmidt higher derivation $\bar\partial_N$ on $R[x^{(k)}_{ij}]$. -/
noncomputable def arcRowBPartial (R : Type*) [CommRing R] (p q : ℕ) (N : Finset (Fin p)) :
    Algebra.HigherDerivation R (ArcMatPoly R p q) := arcPredBPartial R p q (fun i _ ↦ i ∈ N)

@[simp, grind =] theorem arcRowBPartial_arcX (R : Type*) [CommRing R] {p q : ℕ}
    (N : Finset (Fin p)) (l : ℕ) (i : Fin p) (j : Fin q) (k : ℕ) :
    arcRowBPartial R p q N l (arcX i j k) =
      if i ∈ N then (k + l).choose l • arcX i j (k + l) else if l = 0 then arcX i j k else 0 :=
  arcPredBPartial_arcX R (fun i _ ↦ i ∈ N) l i j k

/-- Column-subset Hasse–Schmidt higher derivation $\bar{\tilde\partial}_K$ on
$R[x^{(k)}_{ij}]$. -/
noncomputable def arcColBPartial (R : Type*) [CommRing R] (p q : ℕ) (K : Finset (Fin q)) :
    Algebra.HigherDerivation R (ArcMatPoly R p q) := arcPredBPartial R p q (fun _ j ↦ j ∈ K)

@[simp, grind =] theorem arcColBPartial_arcX (R : Type*) [CommRing R] {p q : ℕ}
    (K : Finset (Fin q)) (l : ℕ) (i : Fin p) (j : Fin q) (k : ℕ) :
    arcColBPartial R p q K l (arcX i j k) =
      if j ∈ K then (k + l).choose l • arcX i j (k + l) else if l = 0 then arcX i j k else 0 :=
  arcPredBPartial_arcX R (fun _ j ↦ j ∈ K) l i j k

private lemma higherDerivation_ext_arcX {R : Type*} [CommRing R] {p q : ℕ}
    {D₁ D₂ : Algebra.HigherDerivation R (ArcMatPoly R p q)}
    (hX : ∀ (l : ℕ) (i : Fin p) (j : Fin q) (k : ℕ),
      D₁ l (arcX i j k) = D₂ l (arcX i j k)) : D₁ = D₂ := by
  refine Algebra.HigherDerivation.ext_apply fun l a ↦ ?_
  induction a using MvPolynomial.induction_on generalizing l with
  | C r => rw [← MvPolynomial.algebraMap_eq, D₁.apply_algebraMap, D₂.apply_algebraMap]
  | add g₁ g₂ ih₁ ih₂ => simp [ih₁ l, ih₂ l]
  | mul_X g v ih =>
    rcases v with ⟨i, j, k⟩; rw [← arcX_def, D₁.apply_mul, D₂.apply_mul]
    exact Finset.sum_congr rfl fun mn _ ↦ by rw [ih mn.1, hX mn.2 i j k]
private lemma isNormalized_arcPredBPartial (R : Type*) [CommRing R] (p q : ℕ)
    (P : Fin p → Fin q → Prop) [∀ i j, Decidable (P i j)] :
    (arcPredBPartial R p q P).IsNormalized := by
  rw [Algebra.HigherDerivation.isNormalized_iff]; refine LinearMap.ext fun a ↦ ?_
  induction a using MvPolynomial.induction_on with
  | C r =>
    change arcPredBPartial R p q P 0 (algebraMap R _ r) = algebraMap R _ r
    rw [(arcPredBPartial R p q P).apply_zero_algebraMap]
  | add g₁ g₂ ih₁ ih₂ =>
    change arcPredBPartial R p q P 0 (g₁ + g₂) = g₁ + g₂
    rw [map_add, ih₁, ih₂, LinearMap.id_apply, LinearMap.id_apply]
  | mul_X g v ih =>
    rcases v with ⟨i, j, k⟩; change arcPredBPartial R p q P 0 (g * arcX i j k) = g * arcX i j k
    rw [Algebra.HigherDerivation.apply_zero_mul, ih, arcPredBPartial_arcX]
    by_cases hp : P i j <;> simp [hp]
private lemma arcPredBPartial_comm {R : Type*} [CommRing R] {p q : ℕ}
    (P₁ P₂ : Fin p → Fin q → Prop) [∀ i j, Decidable (P₁ i j)] [∀ i j, Decidable (P₂ i j)]
    (m n : ℕ) (a : ArcMatPoly R p q) :
    arcPredBPartial R p q P₁ m (arcPredBPartial R p q P₂ n a) =
      arcPredBPartial R p q P₂ n (arcPredBPartial R p q P₁ m a) := by
  let D₁ := arcPredBPartial R p q P₁; let D₂ := arcPredBPartial R p q P₂
  have hN₁ := isNormalized_arcPredBPartial R p q P₁
  have hN₂ := isNormalized_arcPredBPartial R p q P₂
  induction a using MvPolynomial.induction_on generalizing m n with
  | C r =>
    rw [show MvPolynomial.C r = algebraMap R (ArcMatPoly R p q) r from rfl]
    rcases eq_or_ne m 0 with rfl | hm <;> rcases eq_or_ne n 0 with rfl | hn
    · rw [hN₂.apply_zero, hN₁.apply_zero, hN₂.apply_zero]
    · rw [D₂.apply_algebraMap, ite_eq_right_iff.mpr fun h ↦ absurd h hn, map_zero,
        hN₁.apply_zero, D₂.apply_algebraMap, ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    · rw [hN₂.apply_zero, D₁.apply_algebraMap, ite_eq_right_iff.mpr fun h ↦ absurd h hm, map_zero]
    · rw [D₂.apply_algebraMap, ite_eq_right_iff.mpr fun h ↦ absurd h hn, map_zero,
        D₁.apply_algebraMap, ite_eq_right_iff.mpr fun h ↦ absurd h hm, map_zero]
  | add g₁ g₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁ m n, ih₂ m n]
  | mul_X g v ih =>
    rcases v with ⟨i, j, k⟩
    rw [← arcX_def, D₂.apply_mul, map_sum, D₁.apply_mul, map_sum]
    simp_rw [(arcPredBPartial R p q P₁).apply_mul, (arcPredBPartial R p q P₂).apply_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ab _ ↦ Finset.sum_congr rfl fun cd _ ↦ ?_
    rw [ih ab.1 cd.1]; congr 1
    change arcPredBPartial R p q P₁ ab.2 (arcPredBPartial R p q P₂ cd.2 (arcX i j k)) =
      arcPredBPartial R p q P₂ cd.2 (arcPredBPartial R p q P₁ ab.2 (arcX i j k))
    rcases eq_or_ne ab.2 0 with hc | hc
    · rw [hc, hN₁.apply_zero, hN₁.apply_zero]
    · rcases eq_or_ne cd.2 0 with hd | hd
      · rw [hd, hN₂.apply_zero, hN₂.apply_zero]
      · by_cases h1 : P₁ i j <;> by_cases h2 : P₂ i j
        · have ha := isIterative_arcBPartial R p q ab.2 cd.2 (arcX i j k)
          have hb := isIterative_arcBPartial R p q cd.2 ab.2 (arcX i j k)
          rw [arcBPartial_arcX, map_nsmul, arcBPartial_arcX, arcBPartial_arcX] at ha hb
          rw [arcPredBPartial_arcX, ite_eq_left_iff.mpr fun h ↦ absurd h2 h, map_nsmul,
            arcPredBPartial_arcX, ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ha,
            arcPredBPartial_arcX, ite_eq_left_iff.mpr fun h ↦ absurd h1 h, map_nsmul,
            arcPredBPartial_arcX, ite_eq_left_iff.mpr fun h ↦ absurd h2 h, hb,
            Nat.add_comm cd.2 ab.2, show (ab.2 + cd.2).choose cd.2 = (ab.2 + cd.2).choose ab.2
              from (Nat.choose_symm_add).symm]
        · rw [arcPredBPartial_arcX, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
            ite_eq_right_iff.mpr fun h ↦ absurd h hd, map_zero, arcPredBPartial_arcX,
            ite_eq_left_iff.mpr fun h ↦ absurd h1 h, map_nsmul, arcPredBPartial_arcX,
            ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_right_iff.mpr fun h ↦ absurd h hd,
            smul_zero]
        · rw [arcPredBPartial_arcX, ite_eq_left_iff.mpr fun h ↦ absurd h2 h, map_nsmul,
            arcPredBPartial_arcX, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
            ite_eq_right_iff.mpr fun h ↦ absurd h hc, smul_zero, arcPredBPartial_arcX,
            ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h hc,
            map_zero]
        · simp [arcPredBPartial_arcX, h1, h2, hc, hd]
private lemma arcPredBPartial_comp_of_disjoint {R : Type*} [CommRing R] {p q : ℕ}
    {P₁ P₂ P₁₂ : Fin p → Fin q → Prop} [∀ i j, Decidable (P₁ i j)] [∀ i j, Decidable (P₂ i j)]
    [∀ i j, Decidable (P₁₂ i j)] (hdisj : ∀ i j, P₁ i j → ¬ P₂ i j)
    (hor : ∀ i j, P₁₂ i j ↔ P₁ i j ∨ P₂ i j) :
    (arcPredBPartial R p q P₁).comp (arcPredBPartial R p q P₂) = arcPredBPartial R p q P₁₂ := by
  have hN₁ := isNormalized_arcPredBPartial R p q P₁
  refine higherDerivation_ext_arcX fun l i j k ↦ ?_
  rw [Algebra.HigherDerivation.comp_apply, arcPredBPartial_arcX]
  by_cases h1 : P₁ i j
  · have h2 : ¬ P₂ i j := hdisj i j h1; have h12 : P₁₂ i j := (hor i j).mpr (Or.inl h1)
    rw [Finset.sum_eq_single (l, 0)]
    · simp [arcPredBPartial_arcX, h1, h2, h12]
    · intro ab hab hne; rw [Finset.mem_antidiagonal] at hab
      have hb : ab.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
      simp [arcPredBPartial_arcX, h2, hb]
    · exact fun h ↦ absurd (Finset.mem_antidiagonal.mpr (Nat.add_zero l)) h
  · by_cases h2 : P₂ i j
    · have h12 : P₁₂ i j := (hor i j).mpr (Or.inr h2)
      rw [Finset.sum_eq_single (0, l)]
      · simp [arcPredBPartial_arcX, h2, h12, hN₁.apply_zero]
      · intro ab hab hne; rw [Finset.mem_antidiagonal] at hab
        have ha : ab.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by omega))
        rw [arcPredBPartial_arcX, ite_eq_left_iff.mpr fun h ↦ absurd h2 h, map_nsmul,
          arcPredBPartial_arcX, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h ha, smul_zero]
      · exact fun h ↦ absurd (Finset.mem_antidiagonal.mpr (Nat.zero_add l)) h
    · have h12 : ¬ P₁₂ i j := fun h ↦ by rcases (hor i j).mp h with h | h <;> contradiction
      cases l with
      | zero =>
        rw [show Finset.antidiagonal 0 = {(0, 0)} from rfl, Finset.sum_singleton]
        simp [arcPredBPartial_arcX, h2, h12, hN₁.apply_zero]
      | succ l =>
        simp only [h12, ↓reduceIte, Nat.succ_ne_zero]; refine Finset.sum_eq_zero fun ab hab ↦ ?_
        rw [Finset.mem_antidiagonal] at hab
        rcases eq_or_ne ab.2 0 with hb | hb
        · have ha : ab.1 ≠ 0 := by omega
          simp [arcPredBPartial_arcX, hb, h1, h2, ha]
        · simp [arcPredBPartial_arcX, h2, hb]
private lemma map_arcPredBPartial {R S : Type*} [CommRing R] [CommRing S] {p q : ℕ}
    (P : Fin p → Fin q → Prop) [∀ i j, Decidable (P i j)] (f : R →+* S)
    (l : ℕ) (a : ArcMatPoly R p q) :
    MvPolynomial.map f (arcPredBPartial R p q P l a) =
      arcPredBPartial S p q P l (MvPolynomial.map f a) := by
  induction a using MvPolynomial.induction_on generalizing l with
  | C r =>
    rw [show MvPolynomial.C r = algebraMap R (ArcMatPoly R p q) r from rfl,
      (arcPredBPartial R p q P).apply_algebraMap, MvPolynomial.algebraMap_eq, MvPolynomial.map_C,
      show MvPolynomial.C (f r) = algebraMap S (ArcMatPoly S p q) (f r) from rfl,
      (arcPredBPartial S p q P).apply_algebraMap]
    split_ifs <;> simp [MvPolynomial.algebraMap_eq]
  | add g₁ g₂ ih₁ ih₂ => simp [ih₁ l, ih₂ l]
  | mul_X g v ih =>
    rcases v with ⟨i, j, k⟩
    rw [← arcX_def, (arcPredBPartial R p q P).apply_mul, map_sum, map_mul, map_arcX,
      (arcPredBPartial S p q P).apply_mul]
    refine Finset.sum_congr rfl fun mn _ ↦ ?_
    rw [map_mul, ih mn.1, arcPredBPartial_arcX, arcPredBPartial_arcX]; split_ifs <;> simp
private lemma isIterative_arcPredBPartial (R : Type*) [CommRing R] (p q : ℕ)
    (P : Fin p → Fin q → Prop) [∀ i j, Decidable (P i j)] :
    (arcPredBPartial R p q P).IsIterative := by
  let dQ := arcPredPartial ℚ p q P
  have hiterX : ∀ l i j k, dQ^[l] (arcX i j k) =
      if P i j then ((l.factorial * (k + l).choose l : ℕ) : ℚ) • arcX i j (k + l)
      else if l = 0 then arcX i j k else 0 := fun l i j k ↦ by
    by_cases hp : P i j
    · induction l with
      | zero => simp [hp]
      | succ l ih =>
        have hs := iterate_arcPartial_arcX ℚ (l + 1) i j k
        rw [Function.iterate_succ_apply', iterate_arcPartial_arcX, Derivation.map_smul,
          arcPartial_arcX] at hs
        rw [Function.iterate_succ_apply', ih, ite_eq_left_iff.mpr fun h ↦ absurd hp h,
          ite_eq_left_iff.mpr fun h ↦ absurd hp h, Derivation.map_smul,
          arcPredPartial_arcX, ite_eq_left_iff.mpr fun h ↦ absurd hp h, ← hs]
    · cases l with
      | zero => simp [hp]
      | succ l =>
        rw [Function.iterate_succ_apply, arcPredPartial_arcX,
          ite_eq_right_iff.mpr fun h ↦ absurd h hp, iterate_map_zero]; simp [hp]
  have hRat : arcPredBPartial ℚ p q P = Algebra.HigherDerivation.exp dQ := by
    refine higherDerivation_ext_arcX fun l i j k ↦ ?_
    rw [arcPredBPartial_arcX, Algebra.HigherDerivation.exp_apply, hiterX]
    by_cases hp : P i j
    · simp [hp, smul_smul, Nat.cast_mul,
        inv_mul_cancel_left₀ (by exact_mod_cast Nat.factorial_ne_zero l : (l.factorial : ℚ) ≠ 0),
        Nat.cast_smul_eq_nsmul]
    · cases l <;> simp [hp]
  have hInt : (arcPredBPartial ℤ p q P).IsIterative := by
    rw [Algebra.HigherDerivation.isIterative_iff]; intro m n a
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [map_arcPredBPartial, map_arcPredBPartial, map_nsmul, map_arcPredBPartial, hRat]
    exact Algebra.HigherDerivation.isIterative_exp dQ m n _
  rw [Algebra.HigherDerivation.isIterative_iff]; intro m n a
  induction a using MvPolynomial.induction_on' with
  | monomial d r =>
    have hd : MvPolynomial.monomial d r =
        r • MvPolynomial.map (Int.castRingHom R) (MvPolynomial.monomial d (1 : ℤ)) := by
      rw [MvPolynomial.map_monomial, map_one, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hd, map_smul, map_smul, map_smul, ← map_arcPredBPartial, ← map_arcPredBPartial,
      ← map_arcPredBPartial, hInt m n _, map_nsmul, smul_comm]
  | add g₁ g₂ ih₁ ih₂ => simp [ih₁, ih₂, smul_add]

@[simp, grind =] theorem arcRowBPartial_univ (R : Type*) [CommRing R] (p q : ℕ) :
    arcRowBPartial R p q Finset.univ = arcBPartial R p q :=
  higherDerivation_ext_arcX fun _ _ _ _ ↦ by simp
@[simp, grind =] theorem arcColBPartial_univ (R : Type*) [CommRing R] (p q : ℕ) :
    arcColBPartial R p q Finset.univ = arcBPartial R p q :=
  higherDerivation_ext_arcX fun _ _ _ _ ↦ by simp
@[simp, grind =] theorem arcRowBPartial_empty (R : Type*) [CommRing R] (p q : ℕ) :
    arcRowBPartial R p q ∅ = Algebra.HigherDerivation.trivial R (ArcMatPoly R p q) :=
  higherDerivation_ext_arcX fun l _ _ _ ↦ by cases l <;> simp

/-- Normalization ($\bar\partial^0_N = \mathrm{id}$) of `arcRowBPartial`. -/
theorem isNormalized_arcRowBPartial (R : Type*) [CommRing R] (p q : ℕ) (N : Finset (Fin p)) :
    (arcRowBPartial R p q N).IsNormalized := isNormalized_arcPredBPartial R p q (fun i _ ↦ i ∈ N)
/-- Normalization ($\bar{\tilde\partial}^0_K = \mathrm{id}$) of `arcColBPartial`. -/
theorem isNormalized_arcColBPartial (R : Type*) [CommRing R] (p q : ℕ) (K : Finset (Fin q)) :
    (arcColBPartial R p q K).IsNormalized := isNormalized_arcPredBPartial R p q (fun _ j ↦ j ∈ K)

@[simp, grind =] theorem arcRowBPartial_zero (R : Type*) [CommRing R] {p q : ℕ}
    (N : Finset (Fin p)) (a : ArcMatPoly R p q) : arcRowBPartial R p q N 0 a = a :=
  (isNormalized_arcRowBPartial R p q N).apply_zero a
@[simp, grind =] theorem arcColBPartial_zero (R : Type*) [CommRing R] {p q : ℕ}
    (K : Finset (Fin q)) (a : ArcMatPoly R p q) : arcColBPartial R p q K 0 a = a :=
  (isNormalized_arcColBPartial R p q K).apply_zero a

private lemma arcPredBPartial_one_eq_arcPredPartial (R : Type*) [CommRing R] {p q : ℕ}
    (P : Fin p → Fin q → Prop) [∀ i j, Decidable (P i j)] (a : ArcMatPoly R p q) :
    arcPredBPartial R p q P 1 a = arcPredPartial R p q P a := by
  have hder : (isNormalized_arcPredBPartial R p q P).toDerivation = arcPredPartial R p q P := by
    apply MvPolynomial.derivation_ext; rintro ⟨i, j, k⟩
    change arcPredBPartial R p q P 1 (arcX i j k) = arcPredPartial R p q P (arcX i j k)
    rw [arcPredBPartial_arcX, arcPredPartial_arcX]
    by_cases hp : P i j
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h, ite_eq_left_iff.mpr fun h ↦ absurd hp h,
        Nat.choose_one_right, Nat.cast_smul_eq_nsmul]
    · simp [hp]
  exact DFunLike.congr_fun hder a
@[simp, grind =] theorem arcRowBPartial_one_eq_arcRowPartial (R : Type*) [CommRing R] {p q : ℕ}
    (N : Finset (Fin p)) (a : ArcMatPoly R p q) :
    arcRowBPartial R p q N 1 a = arcRowPartial R p q N a :=
  arcPredBPartial_one_eq_arcPredPartial R (fun i _ ↦ i ∈ N) a
@[simp, grind =] theorem arcColBPartial_one_eq_arcColPartial (R : Type*) [CommRing R] {p q : ℕ}
    (K : Finset (Fin q)) (a : ArcMatPoly R p q) :
    arcColBPartial R p q K 1 a = arcColPartial R p q K a :=
  arcPredBPartial_one_eq_arcPredPartial R (fun _ j ↦ j ∈ K) a

/-- Range-indexed Leibniz formula for `arcRowBPartial`. -/
theorem arcRowBPartial_mul {R : Type*} [CommRing R] {p q : ℕ} (N : Finset (Fin p)) (l : ℕ)
    (a b : ArcMatPoly R p q) : arcRowBPartial R p q N l (a * b) = ∑ i ∈ Finset.range (l + 1),
      arcRowBPartial R p q N i a * arcRowBPartial R p q N (l - i) b :=
  (arcRowBPartial R p q N).apply_mul_eq_sum_range l a b
/-- Range-indexed Leibniz formula for `arcColBPartial`. -/
theorem arcColBPartial_mul {R : Type*} [CommRing R] {p q : ℕ} (K : Finset (Fin q)) (l : ℕ)
    (a b : ArcMatPoly R p q) : arcColBPartial R p q K l (a * b) = ∑ i ∈ Finset.range (l + 1),
      arcColBPartial R p q K i a * arcColBPartial R p q K (l - i) b :=
  (arcColBPartial R p q K).apply_mul_eq_sum_range l a b

/-- Iterativity of `arcRowBPartial`. -/
theorem isIterative_arcRowBPartial (R : Type*) [CommRing R] (p q : ℕ) (N : Finset (Fin p)) :
    (arcRowBPartial R p q N).IsIterative := isIterative_arcPredBPartial R p q (fun i _ ↦ i ∈ N)
/-- Iterativity of `arcColBPartial`. -/
theorem isIterative_arcColBPartial (R : Type*) [CommRing R] (p q : ℕ) (K : Finset (Fin q)) :
    (arcColBPartial R p q K).IsIterative := isIterative_arcPredBPartial R p q (fun _ j ↦ j ∈ K)

/-- Any two row-subset higher derivations commute componentwise. -/
theorem arcRowBPartial_comm (R : Type*) [CommRing R] {p q : ℕ} (M N : Finset (Fin p))
    (m n : ℕ) (a : ArcMatPoly R p q) :
    arcRowBPartial R p q M m (arcRowBPartial R p q N n a) =
      arcRowBPartial R p q N n (arcRowBPartial R p q M m a) :=
  arcPredBPartial_comm (fun i _ ↦ i ∈ M) (fun i _ ↦ i ∈ N) m n a
/-- Row-subset higher derivations commute with column-subset higher derivations. -/
theorem arcRowBPartial_arcColBPartial_comm (R : Type*) [CommRing R] {p q : ℕ}
    (N : Finset (Fin p)) (K : Finset (Fin q)) (m n : ℕ) (a : ArcMatPoly R p q) :
    arcRowBPartial R p q N m (arcColBPartial R p q K n a) =
      arcColBPartial R p q K n (arcRowBPartial R p q N m a) :=
  arcPredBPartial_comm (fun i _ ↦ i ∈ N) (fun _ j ↦ j ∈ K) m n a
/-- For disjoint row subsets $M$ and $N$, convolution composition of $\bar\partial_M$ and
$\bar\partial_N$ equals $\bar\partial_{M \cup N}$. -/
theorem arcRowBPartial_comp_of_disjoint (R : Type*) [CommRing R] {p q : ℕ}
    {M N : Finset (Fin p)} (hMN : Disjoint M N) :
    (arcRowBPartial R p q M).comp (arcRowBPartial R p q N) = arcRowBPartial R p q (M ∪ N) :=
  arcPredBPartial_comp_of_disjoint (fun _ _ hi ↦ Finset.disjoint_left.mp hMN hi)
    fun _ _ ↦ Finset.mem_union

/-- Commutativity of row-subset higher derivations as endomorphisms. -/
theorem commute_arcRowBPartial_end (R : Type*) [CommRing R] (p q : ℕ)
    (M N : Finset (Fin p)) (m n : ℕ) :
    Commute (arcRowBPartial R p q M m : Module.End R (ArcMatPoly R p q))
      (arcRowBPartial R p q N n) := LinearMap.ext (arcRowBPartial_comm R M N m n)
/-- Iterated commuting endomorphism product $\prod_{i \in N} \bar\partial^{f_i}_{\{i\}}$ on
`ArcMatPoly R p q`. -/
noncomputable def arcRowProdBPartial (R : Type*) [CommRing R] (p q : ℕ)
    (N : Finset (Fin p)) (f : Fin p → ℕ) : Module.End R (ArcMatPoly R p q) :=
  N.noncommProd (fun i ↦ arcRowBPartial R p q {i} (f i)) fun _ _ _ _ _ ↦
    commute_arcRowBPartial_end R p q _ _ _ _
@[simp, grind =] theorem arcRowProdBPartial_empty (R : Type*) [CommRing R] (p q : ℕ)
    (f : Fin p → ℕ) : arcRowProdBPartial R p q ∅ f = 1 := Finset.noncommProd_empty _ _
/-- Inserting a fresh row index splits off the leading factor in `arcRowProdBPartial`. -/
theorem arcRowProdBPartial_insert (R : Type*) [CommRing R] {p q : ℕ} {i : Fin p}
    {M : Finset (Fin p)} (hi : i ∉ M) (f : Fin p → ℕ) :
    arcRowProdBPartial R p q (insert i M) f =
      (arcRowBPartial R p q {i} (f i) : Module.End R (ArcMatPoly R p q)) *
        arcRowProdBPartial R p q M f :=
  Finset.noncommProd_insert_of_notMem M i _ _ hi
/-- Disjoint union multiplicativity for `arcRowProdBPartial`. -/
theorem arcRowProdBPartial_union (R : Type*) [CommRing R] {p q : ℕ}
    {M N : Finset (Fin p)} (hMN : Disjoint M N) (f : Fin p → ℕ) :
    arcRowProdBPartial R p q (M ∪ N) f =
      arcRowProdBPartial R p q M f * arcRowProdBPartial R p q N f :=
  Finset.noncommProd_union_of_disjoint hMN _ _
/-- Congruence of `arcRowProdBPartial` under equality of index sets and exponent functions. -/
theorem arcRowProdBPartial_congr (R : Type*) [CommRing R] {p q : ℕ}
    {M N : Finset (Fin p)} (hMN : M = N) {f g : Fin p → ℕ} (hfg : ∀ i ∈ M, f i = g i) :
    arcRowProdBPartial R p q M f = arcRowProdBPartial R p q N g := by
  subst hMN; exact Finset.noncommProd_congr rfl (fun i hi ↦ by rw [hfg i hi]) _

/-- Multinomial decomposition $\bar\partial^l_N = \sum_{f \in \mathrm{piAntidiag}\,N\,l}
\prod_{i \in N} \bar\partial^{f_i}_{\{i\}}$. -/
theorem arcRowBPartial_eq_sum_piAntidiag (R : Type*) [CommRing R] (p q : ℕ)
    (N : Finset (Fin p)) (l : ℕ) :
    (arcRowBPartial R p q N l : Module.End R (ArcMatPoly R p q)) =
      ∑ f ∈ Finset.piAntidiag N l, arcRowProdBPartial R p q N f := by
  classical
  induction N using Finset.cons_induction generalizing l with
  | empty =>
    rw [arcRowBPartial_empty, Finset.piAntidiag_empty]
    cases l <;> refine LinearMap.ext fun a ↦ ?_ <;> simp
  | cons i M hi ih =>
    have hcomp : (arcRowBPartial R p q {i}).comp (arcRowBPartial R p q M) =
        arcRowBPartial R p q (insert i M) := by
      simpa using arcRowBPartial_comp_of_disjoint R (p := p) (q := q)
        (Finset.disjoint_singleton_left.mpr hi)
    have hc := congr_arg (fun E : Algebra.HigherDerivation R (ArcMatPoly R p q) ↦ E l) hcomp
    rw [Finset.cons_eq_insert, ← hc, Algebra.HigherDerivation.comp_linearMap,
      Finset.piAntidiag_insert hi l, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun ab _ ↦ ?_
      rw [ih ab.2, ← Module.End.mul_eq_comp, Finset.mul_sum, Finset.sum_image]
      · refine Finset.sum_congr rfl fun g hg ↦ ?_
        have hgi : g i = 0 := by by_contra hne; exact hi ((Finset.mem_piAntidiag.mp hg).2 i hne)
        rw [arcRowProdBPartial_insert R hi]; congr 1
        · simp [hgi]
        · exact arcRowProdBPartial_congr R rfl fun x hx ↦ by
            have hxi : x ≠ i := fun h ↦ hi (h ▸ hx); simp [hxi]
      · intro g₁ hg₁ g₂ hg₂ hfg; funext x
        by_cases hxi : x = i
        · subst hxi
          have h1 : g₁ x = 0 := by by_contra h; exact hi ((Finset.mem_piAntidiag.mp hg₁).2 x h)
          have h2 : g₂ x = 0 := by by_contra h; exact hi ((Finset.mem_piAntidiag.mp hg₂).2 x h)
          omega
        · have hx := congr_fun hfg x; simp only [hxi, ↓reduceIte, add_zero] at hx; exact hx
    · intro ab₁ hab₁ ab₂ hab₂ hne s hs₁ hs₂ g hg
      have hgm₁ := hs₁ hg; have hgm₂ := hs₂ hg
      simp only [Finset.mem_image, Finset.mem_piAntidiag] at hgm₁ hgm₂
      rcases hgm₁ with ⟨f₁, ⟨_, hf₁0⟩, rfl⟩; rcases hgm₂ with ⟨f₂, ⟨_, hf₂0⟩, heq⟩
      have hf₁i : f₁ i = 0 := by by_contra h; exact hi (hf₁0 i h)
      have hf₂i : f₂ i = 0 := by by_contra h; exact hi (hf₂0 i h)
      have hi_eq := congr_fun heq i; simp only [hf₁i, hf₂i, ↓reduceIte, zero_add] at hi_eq
      rw [Finset.mem_coe, Finset.mem_antidiagonal] at hab₁ hab₂
      exact absurd (Prod.ext hi_eq.symm (by omega)) hne

/-- Subalgebra of `ArcMatPoly R p q` generated by coordinates $x^{(k)}_{ij}$ with $Q(i, j)$. -/
noncomputable def varSupportedSubalg (R : Type*) [CommRing R] (p q : ℕ)
    (Q : Fin p → Fin q → Prop) : Subalgebra R (ArcMatPoly R p q) :=
  Algebra.adjoin R {x : ArcMatPoly R p q | ∃ i j k, Q i j ∧ x = arcX i j k}

/-- Subalgebra of `ArcMatPoly R p q` generated by coordinates $x^{(k)}_{ij}$ with $i \in U$. -/
noncomputable def rowSupportedSubalg (R : Type*) [CommRing R] (p q : ℕ) (U : Finset (Fin p)) :
    Subalgebra R (ArcMatPoly R p q) := varSupportedSubalg R p q (fun i _ ↦ i ∈ U)

/-- Subalgebra of `ArcMatPoly R p q` generated by coordinates $x^{(k)}_{ij}$ with $j \in V$. -/
noncomputable def colSupportedSubalg (R : Type*) [CommRing R] (p q : ℕ) (V : Finset (Fin q)) :
    Subalgebra R (ArcMatPoly R p q) := varSupportedSubalg R p q (fun _ j ↦ j ∈ V)

/-- Every generator $x^{(k)}_{ij}$ with $i \in U$ lies in `rowSupportedSubalg R p q U`. -/
theorem arcX_mem_rowSupportedSubalg {R : Type*} [CommRing R] {p q : ℕ} {U : Finset (Fin p)}
    {i : Fin p} (hi : i ∈ U) (j : Fin q) (k : ℕ) : arcX i j k ∈ rowSupportedSubalg R p q U :=
  Algebra.subset_adjoin ⟨i, j, k, hi, rfl⟩

/-- Every generator $x^{(k)}_{ij}$ with $j \in V$ lies in `colSupportedSubalg R p q V`. -/
theorem arcX_mem_colSupportedSubalg {R : Type*} [CommRing R] {p q : ℕ} {V : Finset (Fin q)}
    (i : Fin p) {j : Fin q} (hj : j ∈ V) (k : ℕ) : arcX i j k ∈ colSupportedSubalg R p q V :=
  Algebra.subset_adjoin ⟨i, j, k, hj, rfl⟩

private lemma arcPredBPartial_mem_varSupportedSubalg {R : Type*} [CommRing R] {p q : ℕ}
    {Q : Fin p → Fin q → Prop} (P : Fin p → Fin q → Prop) [∀ i j, Decidable (P i j)]
    (l : ℕ) {a : ArcMatPoly R p q} (ha : a ∈ varSupportedSubalg R p q Q) :
    arcPredBPartial R p q P l a ∈ varSupportedSubalg R p q Q := by
  induction ha using Algebra.adjoin_induction generalizing l with
  | mem x hx =>
    rcases hx with ⟨i, j, k, hQ, rfl⟩; rw [arcPredBPartial_arcX]
    have h1 : arcX (R := R) i j (k + l) ∈ varSupportedSubalg R p q Q :=
      Algebra.subset_adjoin ⟨i, j, k + l, hQ, rfl⟩
    have h0 : arcX (R := R) i j k ∈ varSupportedSubalg R p q Q :=
      Algebra.subset_adjoin ⟨i, j, k, hQ, rfl⟩
    split_ifs <;> [exact Subalgebra.nsmul_mem _ h1 _; exact h0; exact Subalgebra.zero_mem _]
  | algebraMap r =>
    rw [(arcPredBPartial R p q P).apply_algebraMap]
    split_ifs <;> [exact Subalgebra.algebraMap_mem _ r; exact Subalgebra.zero_mem _]
  | add x y _ _ ihx ihy => rw [map_add]; exact Subalgebra.add_mem _ (ihx l) (ihy l)
  | mul x y _ _ ihx ihy =>
    rw [(arcPredBPartial R p q P).apply_mul]
    exact Subalgebra.sum_mem _ fun ab _ ↦ Subalgebra.mul_mem _ (ihx ab.1) (ihy ab.2)
private lemma arcPredBPartial_congr_of_mem_varSupportedSubalg {R : Type*} [CommRing R] {p q : ℕ}
    {Q P₁ P₂ : Fin p → Fin q → Prop} [∀ i j, Decidable (P₁ i j)] [∀ i j, Decidable (P₂ i j)]
    (hiff : ∀ i j, Q i j → (P₁ i j ↔ P₂ i j)) (l : ℕ) {a : ArcMatPoly R p q}
    (ha : a ∈ varSupportedSubalg R p q Q) :
    arcPredBPartial R p q P₁ l a = arcPredBPartial R p q P₂ l a := by
  induction ha using Algebra.adjoin_induction generalizing l with
  | mem x hx => rcases hx with ⟨i, j, k, hQ, rfl⟩; simp [arcPredBPartial_arcX, hiff i j hQ]
  | algebraMap r =>
    rw [(arcPredBPartial R p q P₁).apply_algebraMap, (arcPredBPartial R p q P₂).apply_algebraMap]
  | add x y _ _ ihx ihy => simp [ihx l, ihy l]
  | mul x y _ _ ihx ihy =>
    rw [(arcPredBPartial R p q P₁).apply_mul, (arcPredBPartial R p q P₂).apply_mul]
    exact Finset.sum_congr rfl fun ab _ ↦ by rw [ihx ab.1, ihy ab.2]
private lemma arcPredBPartial_mul_right_of_disjoint_var {R : Type*} [CommRing R] {p q : ℕ}
    {Q P : Fin p → Fin q → Prop} [∀ i j, Decidable (P i j)]
    (hdisj : ∀ i j, Q i j → ¬ P i j) (l : ℕ) (b : ArcMatPoly R p q)
    {a : ArcMatPoly R p q} (ha : a ∈ varSupportedSubalg R p q Q) :
    arcPredBPartial R p q P l (b * a) = arcPredBPartial R p q P l b * a := by
  rw [(arcPredBPartial R p q P).apply_mul, Finset.sum_eq_single (l, 0)]
  · simp [(isNormalized_arcPredBPartial R p q P).apply_zero]
  · intro cd hcd hne; rw [Finset.mem_antidiagonal] at hcd
    have hd : cd.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
    have h0 : arcPredBPartial R p q P cd.2 a = 0 := by
      rw [arcPredBPartial_congr_of_mem_varSupportedSubalg (P₂ := fun _ _ ↦ False)
        (fun i j hQ ↦ ⟨fun hP ↦ hdisj i j hQ hP, False.elim⟩) cd.2 ha,
        show arcPredBPartial R p q (fun _ _ ↦ False) =
          Algebra.HigherDerivation.trivial R (ArcMatPoly R p q) from
          higherDerivation_ext_arcX fun m _ _ _ ↦ by cases m <;> simp [arcPredBPartial_arcX],
        Algebra.HigherDerivation.trivial_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hd]
    rw [h0, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_antidiagonal.mpr (Nat.add_zero l)) h

/-- Stability of `rowSupportedSubalg` under `arcBPartial`. -/
theorem arcBPartial_mem_rowSupportedSubalg {R : Type*} [CommRing R] {p q : ℕ}
    {U : Finset (Fin p)} (l : ℕ) {a : ArcMatPoly R p q} (ha : a ∈ rowSupportedSubalg R p q U) :
    arcBPartial R p q l a ∈ rowSupportedSubalg R p q U := by
  rw [← arcRowBPartial_univ]; exact arcPredBPartial_mem_varSupportedSubalg _ l ha

/-- Stability of `rowSupportedSubalg` under `arcColBPartial`. -/
theorem arcColBPartial_mem_rowSupportedSubalg {R : Type*} [CommRing R] {p q : ℕ}
    {U : Finset (Fin p)} (K : Finset (Fin q)) (l : ℕ) {a : ArcMatPoly R p q}
    (ha : a ∈ rowSupportedSubalg R p q U) :
    arcColBPartial R p q K l a ∈ rowSupportedSubalg R p q U :=
  arcPredBPartial_mem_varSupportedSubalg _ l ha

/-- On `rowSupportedSubalg R p q U`, `arcRowBPartial R p q N` agrees with `arcBPartial` when
$U \subseteq N$. -/
theorem arcRowBPartial_eq_arcBPartial_of_mem_rowSupportedSubalg {R : Type*} [CommRing R]
    {p q : ℕ} {U N : Finset (Fin p)} (hUN : U ⊆ N) (l : ℕ) {a : ArcMatPoly R p q}
    (ha : a ∈ rowSupportedSubalg R p q U) :
    arcRowBPartial R p q N l a = arcBPartial R p q l a := by
  rw [← arcRowBPartial_univ R p q]
  exact arcPredBPartial_congr_of_mem_varSupportedSubalg (fun _ _ hi ↦ by simp [hUN hi]) l ha

/-- On `colSupportedSubalg R p q V`, `arcColBPartial R p q K` agrees with `arcBPartial` when
$V \subseteq K$. -/
theorem arcColBPartial_eq_arcBPartial_of_mem_colSupportedSubalg {R : Type*} [CommRing R]
    {p q : ℕ} {V K : Finset (Fin q)} (hVK : V ⊆ K) (l : ℕ) {a : ArcMatPoly R p q}
    (ha : a ∈ colSupportedSubalg R p q V) :
    arcColBPartial R p q K l a = arcBPartial R p q l a := by
  rw [← arcColBPartial_univ R p q]
  exact arcPredBPartial_congr_of_mem_varSupportedSubalg (fun _ _ hj ↦ by simp [hVK hj]) l ha

/-- Right-factor linearity of `arcRowBPartial` for factors supported on rows disjoint from $N$. -/
theorem arcRowBPartial_mul_right_of_disjoint {R : Type*} [CommRing R] {p q : ℕ}
    {N U : Finset (Fin p)} (hNU : Disjoint N U) (l : ℕ) (b : ArcMatPoly R p q)
    {a : ArcMatPoly R p q} (ha : a ∈ rowSupportedSubalg R p q U) :
    arcRowBPartial R p q N l (b * a) = arcRowBPartial R p q N l b * a :=
  arcPredBPartial_mul_right_of_disjoint_var
    (fun _ _ hi hN ↦ Finset.disjoint_left.mp hNU hN hi) l b ha

/-- Right-factor linearity of `arcColBPartial` for factors on columns disjoint from $K$. -/
theorem arcColBPartial_mul_right_of_disjoint {R : Type*} [CommRing R] {p q : ℕ}
    {K V : Finset (Fin q)} (hKV : Disjoint K V) (l : ℕ) (b : ArcMatPoly R p q)
    {a : ArcMatPoly R p q} (ha : a ∈ colSupportedSubalg R p q V) :
    arcColBPartial R p q K l (b * a) = arcColBPartial R p q K l b * a :=
  arcPredBPartial_mul_right_of_disjoint_var
    (fun _ _ hj hK ↦ Finset.disjoint_left.mp hKV hK hj) l b ha

/-- Right-factor linearity of `arcRowProdBPartial` for factors on rows disjoint from $N$. -/
theorem arcRowProdBPartial_mul_right_of_disjoint {R : Type*} [CommRing R] {p q : ℕ}
    {N U : Finset (Fin p)} (hNU : Disjoint N U) (f : Fin p → ℕ) (b : ArcMatPoly R p q)
    {a : ArcMatPoly R p q} (ha : a ∈ rowSupportedSubalg R p q U) :
    arcRowProdBPartial R p q N f (b * a) = arcRowProdBPartial R p q N f b * a :=
  Finset.noncommProd_induction N (fun i ↦ arcRowBPartial R p q {i} (f i)) _
    (fun L : Module.End R (ArcMatPoly R p q) ↦ ∀ x : ArcMatPoly R p q, L (x * a) = L x * a)
    (fun _ _ h₁ h₂ x ↦ by rw [mul_apply_eq_comp, h₂, h₁, mul_apply_eq_comp])
    (fun _ ↦ rfl) (fun i hi x ↦ arcRowBPartial_mul_right_of_disjoint
      (Finset.disjoint_singleton_left.mpr (Finset.disjoint_left.mp hNU hi)) (f i) x ha) b

end PartialDerivations

/-! ### 2. Bihomogeneous `(degree, jetWeight)` projection -/

section BihomogeneousProjection

/-- Bidegree weight `(1, k)` assigned to each coordinate variable $x^{(k)}_{ij}$. -/
def arcBiweight {p q : ℕ} (v : ArcMatVar p q) : ℕ × ℕ := (1, v.2.2)

/-- Bihomogeneous projection onto monomials of total degree $D$ and total jet weight $W$. -/
noncomputable def bihomogProj (R : Type*) [CommRing R] {p q : ℕ} (D W : ℕ) :
    ArcMatPoly R p q →ₗ[R] ArcMatPoly R p q :=
  MvPolynomial.weightedHomogeneousComponent arcBiweight (D, W)

/-- Definitional unfolding of `bihomogProj`. -/
theorem bihomogProj_def (R : Type*) [CommRing R] {p q : ℕ} (D W : ℕ) :
    bihomogProj R (p := p) (q := q) D W =
      MvPolynomial.weightedHomogeneousComponent arcBiweight (D, W) := rfl

private lemma weight_arcBiweight {p q : ℕ} (m : ArcMatVar p q →₀ ℕ) :
    Finsupp.weight arcBiweight m = (m.sum (fun _ e ↦ e), m.sum (fun v e ↦ v.2.2 * e)) := by
  induction m using Finsupp.induction with
  | zero => rfl
  | single_add v e m' hv he ih =>
    rw [map_add, Finsupp.weight_single, ih,
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_add_index' (fun _ ↦ Nat.mul_zero _) (fun _ _ _ ↦ Nat.mul_add _ _ _),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index (by simp)]
    ext <;> simp [arcBiweight, Nat.mul_comm e]

@[simp, grind =] theorem coeff_bihomogProj (R : Type*) [CommRing R] {p q : ℕ} (D W : ℕ)
    (φ : ArcMatPoly R p q) (m : ArcMatVar p q →₀ ℕ) : (bihomogProj R D W φ).coeff m =
      if m.sum (fun _ e ↦ e) = D ∧ m.sum (fun v e ↦ v.2.2 * e) = W then φ.coeff m else 0 := by
  rw [bihomogProj_def, MvPolynomial.coeff_weightedHomogeneousComponent, weight_arcBiweight]
  simp only [Prod.mk.injEq]

/-- Every minor sequence $J \in \mathcal{J}$ is bihomogeneous of bidegree $(\mathrm{sz}(J),
\mathrm{wt}(J))$. -/
theorem ArcMinorSeq.isWeightedHomogeneous_eval (R : Type*) [CommRing R] {p q : ℕ}
    (J : ArcMinorSeq p q) : (J.eval R).IsWeightedHomogeneous arcBiweight (J.sz, J.wt) := by
  rw [← MvPolynomial.mem_weightedHomogeneousSubmodule, J.eval_def R, arcBPartial_minorPoly]
  refine Submodule.sum_mem _ fun ns hns ↦ Submodule.sum_mem _ fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, show ((Equiv.Perm.sign σ : ℤ) : ArcMatPoly R p q) =
    MvPolynomial.C (Equiv.Perm.sign σ : R) by simp, MvPolynomial.mem_weightedHomogeneousSubmodule]
  refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ _
  have hsum : (∑ a : Fin J.sz, ((1 : ℕ), ns a)) = (J.sz, J.wt) := by
    ext
    · rw [Prod.fst_sum]; simp
    · rw [Prod.snd_sum]; exact (Finset.mem_piAntidiag.mp hns).1
  rw [← hsum]
  exact MvPolynomial.IsWeightedHomogeneous.prod Finset.univ _ (fun a ↦ (1, ns a)) fun a _ ↦ by
    rw [arcX_def]; exact MvPolynomial.isWeightedHomogeneous_X R arcBiweight _

/-- Any word product $\prod_{J \in js} J.\mathrm{eval}\,R$ is bihomogeneous of bidegree
$(\sum \mathrm{sz}(J), \sum \mathrm{wt}(J))$. -/
theorem isWeightedHomogeneous_prod_eval (R : Type*) [CommRing R] {p q : ℕ}
    (js : List (ArcMinorSeq p q)) :
    ((js.map (ArcMinorSeq.eval R)).prod).IsWeightedHomogeneous arcBiweight
      ((js.map ArcMinorSeq.sz).sum, (js.map ArcMinorSeq.wt).sum) := by
  induction js with
  | nil =>
    change (1 : ArcMatPoly R p q).IsWeightedHomogeneous arcBiweight 0
    exact MvPolynomial.isWeightedHomogeneous_one R arcBiweight
  | cons J js ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    simpa [Prod.mk_add_mk] using (J.isWeightedHomogeneous_eval R).mul ih

/-- A minor-word product of total size $D$ and weight $W$ is fixed by `bihomogProj R D W`. -/
theorem bihomogProj_prod_eval_eq_self (R : Type*) [CommRing R] {p q D W : ℕ}
    {js : List (ArcMinorSeq p q)} (hD : (js.map ArcMinorSeq.sz).sum = D)
    (hW : (js.map ArcMinorSeq.wt).sum = W) :
    bihomogProj R D W (js.map (ArcMinorSeq.eval R)).prod =
      (js.map (ArcMinorSeq.eval R)).prod := by
  subst hD hW; exact (isWeightedHomogeneous_prod_eval R js).weightedHomogeneousComponent_same
/-- A minor-word product whose total size or weight differs from $(D, W)$ vanishes under
`bihomogProj R D W`. -/
theorem bihomogProj_prod_eval_eq_zero_of_ne (R : Type*) [CommRing R] {p q D W : ℕ}
    {js : List (ArcMinorSeq p q)}
    (hne : (js.map ArcMinorSeq.sz).sum ≠ D ∨ (js.map ArcMinorSeq.wt).sum ≠ W) :
    bihomogProj R D W (js.map (ArcMinorSeq.eval R)).prod = 0 :=
  (isWeightedHomogeneous_prod_eval R js).weightedHomogeneousComponent_ne (D, W) fun h ↦ by
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp at hne
private lemma bihomogProj_monomial (R : Type*) [CommRing R] {p q : ℕ} (D W : ℕ)
    (m : ArcMatVar p q →₀ ℕ) (r : R) : bihomogProj R D W (MvPolynomial.monomial m r) =
      if Finsupp.weight arcBiweight m = (D, W) then MvPolynomial.monomial m r else 0 := by
  split_ifs with hm
  · exact (MvPolynomial.isWeightedHomogeneous_monomial _ m r hm).weightedHomogeneousComponent_same
  · exact (MvPolynomial.isWeightedHomogeneous_monomial _ m r rfl).weightedHomogeneousComponent_ne
      (D, W) (Ne.symm hm)
private lemma bihomogProj_arcX_mul (R : Type*) [CommRing R] {p q : ℕ}
    (i : Fin p) (j : Fin q) (k D W : ℕ) (f : ArcMatPoly R p q) :
    bihomogProj R D W (arcX i j k * f) =
      if 1 ≤ D ∧ k ≤ W then arcX i j k * bihomogProj R (D - 1) (W - k) f else 0 := by
  induction f using MvPolynomial.induction_on' with
  | monomial m r =>
    have hX : ∀ c : R, arcX (R := R) i j k * MvPolynomial.monomial m c =
        MvPolynomial.monomial (Finsupp.single (i, j, k) 1 + m) c := fun c ↦ by
      rw [arcX_def, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hX r, bihomogProj_monomial, bihomogProj_monomial, map_add, Finsupp.weight_single,
      one_smul]
    rcases hwm : Finsupp.weight arcBiweight m with ⟨a, b⟩
    have heq : (arcBiweight (i, j, k) + (a, b) = (D, W)) ↔
        (1 ≤ D ∧ k ≤ W) ∧ (a, b) = (D - 1, W - k) := by
      simp only [arcBiweight, Prod.mk_add_mk, Prod.mk.injEq]; omega
    by_cases hDW : 1 ≤ D ∧ k ≤ W <;> by_cases hab : (a, b) = (D - 1, W - k)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (heq.mpr ⟨hDW, hab⟩) h]; simp [hDW, hab, hX]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hab (heq.mp h).2)]; simp [hDW, hab]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hDW (heq.mp h).1)]; simp [hDW]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hDW (heq.mp h).1)]; simp [hDW]
  | add g₁ g₂ ih₁ ih₂ => rw [mul_add, map_add, ih₁, ih₂]; split_ifs <;> simp [mul_add]

/-- For $1 \le h$ and $f \in \mathfrak{R}[h]$, `bihomogProj R D W f` lies in the $R$-span of
products of minor words $w$ of total size $D$, total weight $W$, $w \ne []$, and
$h \le \mathrm{sz}(w_0)$. -/
theorem bihomogProj_mem_span_arcMinorIdeal (R : Type*) [CommRing R] {p q h : ℕ}
    (hh : 1 ≤ h) (D W : ℕ) {f : ArcMatPoly R p q} (hf : f ∈ arcMinorIdeal R p q h) :
    bihomogProj R D W f ∈ Submodule.span R
      ((fun w : List (ArcMinorSeq p q) ↦ (w.map (ArcMinorSeq.eval R)).prod) ''
        {w | (w.map ArcMinorSeq.sz).sum = D ∧ (w.map ArcMinorSeq.wt).sum = W ∧
          ∃ hw : w ≠ [], h ≤ (w.head hw).sz}) := by
  let S : ℕ → ℕ → Submodule R (ArcMatPoly R p q) := fun d w_wt ↦ Submodule.span R
    ((fun w : List (ArcMinorSeq p q) ↦ (w.map (ArcMinorSeq.eval R)).prod) ''
      {w | (w.map ArcMinorSeq.sz).sum = d ∧ (w.map ArcMinorSeq.wt).sum = w_wt ∧
        ∃ hw : w ≠ [], h ≤ (w.head hw).sz})
  have hmulX : ∀ (i : Fin p) (j : Fin q) (k d w_wt : ℕ) {g : ArcMatPoly R p q},
      g ∈ S d w_wt → arcX i j k * g ∈ S (d + 1) (w_wt + k) := fun i j k d w_wt g hg ↦ by
    induction hg using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨w, ⟨hd, hw_wt, hw_ne, hw0⟩, rfl⟩
      rw [mul_comm, ← eval_singleMinorSeq R i j k, show (w.map (ArcMinorSeq.eval R)).prod *
        (singleMinorSeq i j k).eval R = ((w ++ [singleMinorSeq i j k]).map
          (ArcMinorSeq.eval R)).prod by simp]
      have hsz : (singleMinorSeq i j k).sz = 1 := rfl
      have hwt : (singleMinorSeq i j k).wt = k := rfl
      refine Submodule.subset_span ⟨w ++ [singleMinorSeq i j k], ⟨by simp [hd, hsz],
        by simp [hw_wt, hwt], List.append_ne_nil_of_left_ne_nil hw_ne _, ?_⟩, rfl⟩
      rcases w with _ | ⟨J₀, ws⟩ <;> [exact absurd rfl hw_ne; simpa using hw0]
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ ihx ihy => rw [mul_add]; exact Submodule.add_mem _ ihx ihy
    | smul c x _ ihx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ihx
  have hmul : ∀ (a g : ArcMatPoly R p q), (∀ d w_wt, bihomogProj R d w_wt g ∈ S d w_wt) →
      ∀ d w_wt, bihomogProj R d w_wt (a * g) ∈ S d w_wt := fun a ↦ by
    induction a using MvPolynomial.induction_on with
    | C r =>
      intro g ihg d w_wt; rw [MvPolynomial.C_mul', map_smul]
      exact Submodule.smul_mem _ r (ihg d w_wt)
    | add a₁ a₂ ih₁ ih₂ =>
      intro g ihg d w_wt; rw [add_mul, map_add]
      exact Submodule.add_mem _ (ih₁ g ihg d w_wt) (ih₂ g ihg d w_wt)
    | mul_X a₀ v ih =>
      rcases v with ⟨i, j, k⟩; intro g ihg d w_wt
      rw [mul_assoc, ← arcX_def]; refine ih (arcX i j k * g) (fun d' w' ↦ ?_) d w_wt
      rw [bihomogProj_arcX_mul]; split_ifs with hdw
      · have hmem := hmulX i j k (d' - 1) (w' - k) (ihg (d' - 1) (w' - k))
        rwa [Nat.sub_add_cancel hdw.1, Nat.sub_add_cancel hdw.2] at hmem
      · exact Submodule.zero_mem _
  rw [arcMinorIdeal_eq_span_eval R p q hh] at hf
  suffices hall : ∀ d w_wt, bihomogProj R d w_wt f ∈ S d w_wt from hall D W
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨J, rfl, rfl⟩; intro d w_wt
    by_cases hdw : d = J.sz ∧ w_wt = J.wt
    · rcases hdw with ⟨rfl, rfl⟩
      have heq : bihomogProj R J.sz J.wt (J.eval R) = ([J].map (ArcMinorSeq.eval R)).prod := by
        simpa using bihomogProj_prod_eval_eq_self R (js := [J]) (by simp) (by simp)
      rw [heq]; exact Submodule.subset_span ⟨[J], ⟨by simp, by simp, by simp, le_rfl⟩, rfl⟩
    · have h0 := bihomogProj_prod_eval_eq_zero_of_ne R (js := [J]) (D := d) (W := w_wt)
        (by simp; tauto)
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h0
      rw [h0]; exact Submodule.zero_mem _
  | zero => intro d w_wt; rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ ihx ihy =>
    intro d w_wt; rw [map_add]; exact Submodule.add_mem _ (ihx d w_wt) (ihy d w_wt)
  | smul a g _ ihg => rw [smul_eq_mul]; exact hmul a g ihg

/-- Explicit finite linear combination form of `bihomogProj_mem_span_arcMinorIdeal`. -/
theorem exists_sum_prod_eval_bihomogProj_of_mem_arcMinorIdeal (R : Type*) [CommRing R]
    {p q h : ℕ} (hh : 1 ≤ h) (D W : ℕ) {f : ArcMatPoly R p q} (hf : f ∈ arcMinorIdeal R p q h) :
    ∃ (s : Finset (List (ArcMinorSeq p q))) (c : List (ArcMinorSeq p q) → R),
      (∀ w ∈ s, (w.map ArcMinorSeq.sz).sum = D ∧ (w.map ArcMinorSeq.wt).sum = W ∧
        ∃ hw : w ≠ [], h ≤ (w.head hw).sz) ∧
      bihomogProj R D W f = ∑ w ∈ s, c w • (w.map (ArcMinorSeq.eval R)).prod := by
  classical
  have hmem := bihomogProj_mem_span_arcMinorIdeal R hh D W hf
  rw [Submodule.mem_span_image_iff_exists_fun] at hmem; rcases hmem with ⟨s, hs, c, hc⟩
  refine ⟨s, fun w ↦ if hw : w ∈ s then c ⟨w, hw⟩ else 0, fun w hw ↦ hs hw, ?_⟩
  rw [← hc, ← Finset.sum_coe_sort s]; exact Finset.sum_congr rfl fun ⟨w, hw⟩ _ ↦ by simp [hw]

end BihomogeneousProjection

end Papers.arxiv_2108_06864
