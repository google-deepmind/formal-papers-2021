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

public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Multiset.Sort
public import Papers.arxiv_2108_06864.StandardMonomials

/-!
# Polynomial Ring $\mathfrak{B}^R$, Homomorphism $Q_h^R$, and Double Tableaux $\mathcal{T}$

The polynomial ring $\mathfrak{B}^R = R[\mathcal{S}_h]$, the quotient homomorphism
$Q_h^R \colon \mathfrak{R}_h^R \to \mathfrak{B}^R$, and the combinatorics and lexicographic word
ordering of double tableaux $\mathcal{T}$:

1. **Polynomial ring $\mathfrak{B}^R$, derivations, and homomorphisms $\tilde Q_h^R, Q_h^R$**:
   generators $\mathcal{S}_h = \{a^{(k)}_{il}, b^{(k)}_{jl}\}$ (`ArcBVar`, `ArcBPoly`, `ArcBRing`,
   `arcA`, `arcB`), derivation $\partial$ (`arcBPolyPartial`) and normalized higher derivation
   $\bar\partial$ (`arcBPolyBPartial`), homomorphism $\tilde Q_h^R$ (`tildeQHom`), Cauchy–Binet
   minor expansion and vanishing above rank $h$, and quotient homomorphism $Q_h^R$ (`qHom`,
   `intQHom`, `arcCSubalgebra`).
2. **Double tableaux $\mathcal{T}$, monomial bijection, and reverse-column word order**:
   extended alphabet $\tilde{\mathcal{S}}_h = \mathcal{S}_h \cup \{*\}$ (`ArcBEntry`), double
   tableaux (`DoubleTableau`), explicit bijection `doubleTableauEquivMonomial`, reverse-column
   word linear order, standard tableau map $T$ (`singleRowTableau`, `tableauOfElemWord`), and
   row-prefix comparison lemmas.

## Main declarations

- `Papers.«arxiv-2108.06864».ArcBVar`, `Papers.«arxiv-2108.06864».ArcBPoly`,
  `Papers.«arxiv-2108.06864».ArcBRing`, `Papers.«arxiv-2108.06864».arcA`,
  `Papers.«arxiv-2108.06864».arcB`, `Papers.«arxiv-2108.06864».arcBPolyPartial`,
  `Papers.«arxiv-2108.06864».arcBPolyBPartial`
- `Papers.«arxiv-2108.06864».tildeQHom`, `Papers.«arxiv-2108.06864».qHom`,
  `Papers.«arxiv-2108.06864».intQHom`, `Papers.«arxiv-2108.06864».arcCSubalgebra`
- `Papers.«arxiv-2108.06864».DoubleTableau`,
  `Papers.«arxiv-2108.06864».doubleTableauEquivMonomial`,
  `Papers.«arxiv-2108.06864».singleRowTableau`, `Papers.«arxiv-2108.06864».tableauOfElemWord`,
  `Papers.«arxiv-2108.06864».singleRowTableau_lt_iff_of_wt_eq`,
  `Papers.«arxiv-2108.06864».tableauOfElemWord_singleton_lt_iff`

## Source correspondence

- Andrew R. Linshaw and Bailin Song, *Standard monomials and invariant theory for arc spaces I:
  general linear group*, `arXiv:2108.06864v4` (`main.tex`):
  - Section 3, Subsection 3.1 and Section 4, Subsection 4.3: `ArcBVar`, `ArcBPoly`, `ArcBRing`,
    `tildeQHom`, `qHom`, `intQHom`, `arcCSubalgebra`.
  - Section 3, Subsection 3.2 (`eqn:table`, `eqn:tableE`): `DoubleTableau`,
    `doubleTableauEquivMonomial`, `singleRowTableau`, `tableauOfElemWord`,
    `tableauOfElemWord_injective`, `singleRowTableau_lt_iff_of_wt_eq`,
    `tableauOfElemWord_singleton_lt_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2108_06864

open scoped Matrix

/-! ### 1. Polynomial ring $\mathfrak{B}^R$, derivations, and $\tilde Q_h^R, Q_h^R$ -/

/-- Variable index for $\mathcal{S}_h = \{a^{(k)}_{il}, b^{(k)}_{jl}\}$ on $\mathfrak{B}^R$. -/
inductive ArcBVar (p q h : ℕ) : Type
  /-- Left variable $a^{(k)}_{il}$ ($i < p$, $l < h$, $k \ge 0$). -/
  | a (i : Fin p) (l : Fin h) (k : ℕ)
  /-- Right variable $b^{(k)}_{jl}$ ($j < q$, $l < h$, $k \ge 0$). -/
  | b (j : Fin q) (l : Fin h) (k : ℕ)
  deriving DecidableEq

/-- Canonical equivalence of `ArcBVar p q h` with `(Fin p × Fin h × ℕ) ⊕ (Fin q × Fin h × ℕ)`. -/
def ArcBVar.equivSum (p q h : ℕ) :
    ArcBVar p q h ≃ (Fin p × Fin h × ℕ) ⊕ (Fin q × Fin h × ℕ) where
  toFun
    | .a i l k => Sum.inl (i, l, k)
    | .b j l k => Sum.inr (j, l, k)
  invFun
    | Sum.inl (i, l, k) => .a i l k
    | Sum.inr (j, l, k) => .b j l k
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rfl

/-- Jet weight $k$ of a generator in $\mathcal{S}_h$. -/
def ArcBVar.jetOrder {p q h : ℕ} : ArcBVar p q h → ℕ
  | .a _ _ k => k
  | .b _ _ k => k

/-- Shift the jet weight of a generator in $\mathcal{S}_h$ by $d$. -/
def ArcBVar.shiftJet {p q h : ℕ} (d : ℕ) : ArcBVar p q h → ArcBVar p q h
  | .a i l k => .a i l (k + d)
  | .b j l k => .b j l (k + d)

@[simp, grind =]
theorem ArcBVar.shiftJet_zero {p q h : ℕ} (v : ArcBVar p q h) : v.shiftJet 0 = v := by
  cases v <;> simp [ArcBVar.shiftJet]

/-- Polynomial ring $\mathfrak{B}^R = R[a^{(k)}_{il}, b^{(k)}_{jl}]$ over a commutative ring
$R$. -/
abbrev ArcBPoly (R : Type*) [CommRing R] (p q h : ℕ) : Type _ :=
  MvPolynomial (ArcBVar p q h) R

/-- Integral polynomial ring $\mathfrak{B} = \mathbb{Z}[a^{(k)}_{il}, b^{(k)}_{jl}]$. -/
abbrev ArcBRing (p q h : ℕ) : Type := ArcBPoly ℤ p q h

/-- Left generator $a^{(k)}_{il} \in \mathfrak{B}^R$. -/
noncomputable def arcA {R : Type*} [CommRing R] {p q h : ℕ} (i : Fin p) (l : Fin h) (k : ℕ) :
    ArcBPoly R p q h :=
  MvPolynomial.X (ArcBVar.a i l k)

/-- Right generator $b^{(k)}_{jl} \in \mathfrak{B}^R$. -/
noncomputable def arcB {R : Type*} [CommRing R] {p q h : ℕ} (j : Fin q) (l : Fin h) (k : ℕ) :
    ArcBPoly R p q h :=
  MvPolynomial.X (ArcBVar.b j l k)

/-- Definitional unfolding of `arcA`. -/
theorem arcA_def {R : Type*} [CommRing R] {p q h : ℕ} (i : Fin p) (l : Fin h) (k : ℕ) :
    arcA (R := R) (q := q) i l k = MvPolynomial.X (ArcBVar.a (q := q) i l k) := rfl

/-- Definitional unfolding of `arcB`. -/
theorem arcB_def {R : Type*} [CommRing R] {p q h : ℕ} (j : Fin q) (l : Fin h) (k : ℕ) :
    arcB (R := R) (p := p) j l k = MvPolynomial.X (ArcBVar.b (p := p) j l k) := rfl

@[simp, grind =]
theorem map_arcA {R S : Type*} [CommRing R] [CommRing S] {p q h : ℕ} (f : R →+* S)
    (i : Fin p) (l : Fin h) (k : ℕ) :
    MvPolynomial.map f (arcA (R := R) (q := q) i l k) = arcA (R := S) (q := q) i l k :=
  MvPolynomial.map_X f (ArcBVar.a (q := q) i l k)

@[simp, grind =]
theorem map_arcB {R S : Type*} [CommRing R] [CommRing S] {p q h : ℕ} (f : R →+* S)
    (j : Fin q) (l : Fin h) (k : ℕ) :
    MvPolynomial.map f (arcB (R := R) (p := p) j l k) = arcB (R := S) (p := p) j l k :=
  MvPolynomial.map_X f (ArcBVar.b (p := p) j l k)

@[simp, grind =]
theorem aeval_arcA {R A : Type*} [CommRing R] [CommSemiring A] [Algebra R A] {p q h : ℕ}
    (g : ArcBVar p q h → A) (i : Fin p) (l : Fin h) (k : ℕ) :
    MvPolynomial.aeval g (arcA (R := R) (q := q) i l k) = g (ArcBVar.a (q := q) i l k) :=
  MvPolynomial.aeval_X g (ArcBVar.a (q := q) i l k)

@[simp, grind =]
theorem aeval_arcB {R A : Type*} [CommRing R] [CommSemiring A] [Algebra R A] {p q h : ℕ}
    (g : ArcBVar p q h → A) (j : Fin q) (l : Fin h) (k : ℕ) :
    MvPolynomial.aeval g (arcB (R := R) (p := p) j l k) = g (ArcBVar.b (p := p) j l k) :=
  MvPolynomial.aeval_X g (ArcBVar.b (p := p) j l k)

/-- The canonical $R$-derivation $\partial$ on $\mathfrak{B}^R$ sending
$a^{(k)}_{il} \mapsto (k + 1) a^{(k+1)}_{il}$ and
$b^{(k)}_{jl} \mapsto (k + 1) b^{(k+1)}_{jl}$. -/
noncomputable def arcBPolyPartial (R : Type*) [CommRing R] (p q h : ℕ) :
    Derivation R (ArcBPoly R p q h) (ArcBPoly R p q h) :=
  MvPolynomial.mkDerivation R fun v ↦
    ((v.jetOrder + 1 : ℕ) : R) • MvPolynomial.X (v.shiftJet 1)

@[simp, grind =]
theorem arcBPolyPartial_arcA (R : Type*) [CommRing R] {p q h : ℕ}
    (i : Fin p) (l : Fin h) (k : ℕ) :
    arcBPolyPartial R p q h (arcA (q := q) i l k) =
      ((k + 1 : ℕ) : R) • arcA (q := q) i l (k + 1) :=
  MvPolynomial.mkDerivation_X _ _ (ArcBVar.a (q := q) i l k)

@[simp, grind =]
theorem arcBPolyPartial_arcB (R : Type*) [CommRing R] {p q h : ℕ}
    (j : Fin q) (l : Fin h) (k : ℕ) :
    arcBPolyPartial R p q h (arcB (p := p) j l k) =
      ((k + 1 : ℕ) : R) • arcB (p := p) j l (k + 1) :=
  MvPolynomial.mkDerivation_X _ _ (ArcBVar.b (p := p) j l k)

/-- Power-series Taylor coaction underlying `arcBPolyBPartial` on $\mathfrak{B}^R$. -/
noncomputable def arcBPolyTaylorHom (R : Type*) [CommRing R] (p q h : ℕ) :
    ArcBPoly R p q h →ₐ[R] PowerSeries (ArcBPoly R p q h) :=
  MvPolynomial.aeval fun v : ArcBVar p q h ↦
    PowerSeries.mk fun d ↦ (v.jetOrder + d).choose d • MvPolynomial.X (v.shiftJet d)

/-- The normalized Hasse–Schmidt higher derivation $\bar\partial = (\bar\partial^d)_{d \ge 0}$ on
$\mathfrak{B}^R$. -/
noncomputable def arcBPolyBPartial (R : Type*) [CommRing R] (p q h : ℕ) :
    Algebra.HigherDerivation R (ArcBPoly R p q h) where
  toFun d :=
    ((PowerSeries.coeff d).restrictScalars R).comp (arcBPolyTaylorHom R p q h).toLinearMap
  map_one' d := by simp [PowerSeries.coeff_one]
  leibniz' d a b := by simp [PowerSeries.coeff_mul]

@[simp, grind =]
theorem arcBPolyBPartial_X (R : Type*) [CommRing R] {p q h : ℕ} (d : ℕ) (v : ArcBVar p q h) :
    arcBPolyBPartial R p q h d (MvPolynomial.X v) =
      (v.jetOrder + d).choose d • MvPolynomial.X (v.shiftJet d) := by
  simp [arcBPolyBPartial, arcBPolyTaylorHom]

@[simp, grind =]
theorem arcBPolyBPartial_arcA (R : Type*) [CommRing R] {p q h : ℕ} (d : ℕ)
    (i : Fin p) (l : Fin h) (k : ℕ) :
    arcBPolyBPartial R p q h d (arcA (q := q) i l k) =
      (k + d).choose d • arcA (q := q) i l (k + d) :=
  arcBPolyBPartial_X R d (ArcBVar.a (q := q) i l k)

@[simp, grind =]
theorem arcBPolyBPartial_arcB (R : Type*) [CommRing R] {p q h : ℕ} (d : ℕ)
    (j : Fin q) (l : Fin h) (k : ℕ) :
    arcBPolyBPartial R p q h d (arcB (p := p) j l k) =
      (k + d).choose d • arcB (p := p) j l (k + d) :=
  arcBPolyBPartial_X R d (ArcBVar.b (p := p) j l k)

/-- `arcBPolyBPartial` is normalized ($\bar\partial^0 = \mathrm{id}$). -/
theorem isNormalized_arcBPolyBPartial (R : Type*) [CommRing R] (p q h : ℕ) :
    (arcBPolyBPartial R p q h).IsNormalized := by
  rw [Algebra.HigherDerivation.isNormalized_iff]
  refine LinearMap.ext fun a ↦ ?_
  induction a using MvPolynomial.induction_on with
  | C r =>
    change arcBPolyBPartial R p q h 0 (algebraMap R _ r) = algebraMap R _ r
    rw [(arcBPolyBPartial R p q h).apply_zero_algebraMap]
  | add g₁ g₂ ih₁ ih₂ =>
    change arcBPolyBPartial R p q h 0 (g₁ + g₂) = g₁ + g₂
    rw [map_add, ih₁, ih₂, LinearMap.id_apply, LinearMap.id_apply]
  | mul_X g v ih =>
    change arcBPolyBPartial R p q h 0 (g * MvPolynomial.X v) = g * MvPolynomial.X v
    rw [Algebra.HigherDerivation.apply_zero_mul, arcBPolyBPartial_X, ih]; simp

@[simp, grind =]
theorem arcBPolyBPartial_zero (R : Type*) [CommRing R] {p q h : ℕ} (a : ArcBPoly R p q h) :
    arcBPolyBPartial R p q h 0 a = a :=
  (isNormalized_arcBPolyBPartial R p q h).apply_zero a

/-- Degree-1 evaluation of `arcBPolyBPartial` agrees with `arcBPolyPartial`. -/
@[simp, grind =]
theorem arcBPolyBPartial_one_eq_arcBPolyPartial (R : Type*) [CommRing R] {p q h : ℕ}
    (a : ArcBPoly R p q h) :
    arcBPolyBPartial R p q h 1 a = arcBPolyPartial R p q h a := by
  have hder : (isNormalized_arcBPolyBPartial R p q h).toDerivation = arcBPolyPartial R p q h := by
    apply MvPolynomial.derivation_ext; intro v
    change arcBPolyBPartial R p q h 1 (MvPolynomial.X v) =
      arcBPolyPartial R p q h (MvPolynomial.X v)
    rw [arcBPolyBPartial_X, arcBPolyPartial, MvPolynomial.mkDerivation_X,
      Nat.choose_one_right, Nat.cast_smul_eq_nsmul]
  exact DFunLike.congr_fun hder a

/-- `arcBPolyBPartial` commutes with coefficient ring homomorphisms `f : R →+* S`. -/
theorem map_arcBPolyBPartial {R S : Type*} [CommRing R] [CommRing S] {p q h : ℕ} (f : R →+* S)
    (d : ℕ) (a : ArcBPoly R p q h) :
    MvPolynomial.map f (arcBPolyBPartial R p q h d a) =
      arcBPolyBPartial S p q h d (MvPolynomial.map f a) := by
  induction a using MvPolynomial.induction_on generalizing d with
  | C r =>
    rw [show MvPolynomial.C r = algebraMap R (ArcBPoly R p q h) r from rfl,
      (arcBPolyBPartial R p q h).apply_algebraMap, MvPolynomial.algebraMap_eq, MvPolynomial.map_C,
      show MvPolynomial.C (f r) = algebraMap S (ArcBPoly S p q h) (f r) from rfl,
      (arcBPolyBPartial S p q h).apply_algebraMap]
    split_ifs <;> simp [MvPolynomial.algebraMap_eq]
  | add g₁ g₂ ih₁ ih₂ => simp [ih₁ d, ih₂ d]
  | mul_X g v ih =>
    rw [(arcBPolyBPartial R p q h).apply_mul, map_sum, map_mul, MvPolynomial.map_X,
      (arcBPolyBPartial S p q h).apply_mul]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [map_mul, ih ij.1, arcBPolyBPartial_X, arcBPolyBPartial_X, map_nsmul, MvPolynomial.map_X]

private lemma factorial_mul_choose_step_b (k d : ℕ) :
    d.factorial * (k + d).choose d * (k + d + 1) =
      (d + 1).factorial * (k + d + 1).choose (d + 1) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k)
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left d k)
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (d + 1) k)
  rw [Nat.add_sub_cancel_right] at h1
  rw [Nat.add_sub_cancel_right, ← Nat.add_assoc] at h2
  calc
    d.factorial * (k + d).choose d * (k + d + 1) * k.factorial
      = ((k + d).choose d * d.factorial * k.factorial) * (k + d + 1) := by ring
    _ = (k + d).factorial * (k + d + 1) := by rw [h1]
    _ = (k + d + 1).factorial := by rw [Nat.factorial_succ, mul_comm]
    _ = (d + 1).factorial * (k + d + 1).choose (d + 1) * k.factorial := by rw [← h2]; ring

private lemma iterate_arcBPolyPartial_X (R : Type*) [CommRing R] {p q h : ℕ}
    (d : ℕ) (v : ArcBVar p q h) :
    (arcBPolyPartial R p q h)^[d] (MvPolynomial.X v) =
      ((d.factorial * (v.jetOrder + d).choose d : ℕ) : R) • MvPolynomial.X (v.shiftJet d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hjet : (v.shiftJet d).jetOrder = v.jetOrder + d := by cases v <;> rfl
    have hsh : (v.shiftJet d).shiftJet 1 = v.shiftJet (d + 1) := by
      cases v <;> simp [ArcBVar.shiftJet, Nat.add_assoc]
    rw [Function.iterate_succ_apply', ih, Derivation.map_smul, arcBPolyPartial,
      MvPolynomial.mkDerivation_X, hjet, hsh, smul_smul, ← Nat.cast_mul,
      factorial_mul_choose_step_b, Nat.add_assoc]

private lemma higherDerivation_bPoly_ext {R : Type*} [CommRing R] {p q h : ℕ}
    {D₁ D₂ : Algebra.HigherDerivation R (ArcBPoly R p q h)}
    (hX : ∀ (d : ℕ) (v : ArcBVar p q h), D₁ d (MvPolynomial.X v) = D₂ d (MvPolynomial.X v)) :
    D₁ = D₂ := by
  refine Algebra.HigherDerivation.ext_apply fun d a ↦ ?_
  induction a using MvPolynomial.induction_on generalizing d with
  | C r => rw [← MvPolynomial.algebraMap_eq, D₁.apply_algebraMap, D₂.apply_algebraMap]
  | add g₁ g₂ ih₁ ih₂ => simp [ih₁ d, ih₂ d]
  | mul_X g v ih =>
    rw [D₁.apply_mul, D₂.apply_mul]
    exact Finset.sum_congr rfl fun ij _ ↦ by rw [ih ij.1, hX ij.2 v]

private lemma arcBPolyBPartial_rat_eq_exp (p q h : ℕ) :
    arcBPolyBPartial ℚ p q h = Algebra.HigherDerivation.exp (arcBPolyPartial ℚ p q h) := by
  apply higherDerivation_bPoly_ext; intro d v
  rw [arcBPolyBPartial_X, Algebra.HigherDerivation.exp_apply, iterate_arcBPolyPartial_X,
    show algebraMap ℚ ℚ = RingHom.id ℚ from rfl, RingHom.id_apply, smul_smul, Nat.cast_mul,
    inv_mul_cancel_left₀ (by exact_mod_cast Nat.factorial_ne_zero d), Nat.cast_smul_eq_nsmul]

/-- Over any commutative ring $R$, `arcBPolyBPartial R p q h` is iterative:
$\bar\partial^i(\bar\partial^j a) = \binom{i+j}{i} \bar\partial^{i+j} a$. -/
theorem isIterative_arcBPolyBPartial (R : Type*) [CommRing R] (p q h : ℕ) :
    (arcBPolyBPartial R p q h).IsIterative := by
  have hInt : (arcBPolyBPartial ℤ p q h).IsIterative := by
    rw [Algebra.HigherDerivation.isIterative_iff]; intro i j a
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [map_arcBPolyBPartial, map_arcBPolyBPartial, map_nsmul, map_arcBPolyBPartial,
      arcBPolyBPartial_rat_eq_exp]
    exact (Algebra.HigherDerivation.isIterative_exp (arcBPolyPartial ℚ p q h)) i j _
  rw [Algebra.HigherDerivation.isIterative_iff]; intro i j a
  induction a using MvPolynomial.induction_on' with
  | monomial m r =>
    have hm : MvPolynomial.monomial m r =
        r • MvPolynomial.map (Int.castRingHom R) (MvPolynomial.monomial m (1 : ℤ)) := by
      rw [MvPolynomial.map_monomial, map_one, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm, map_smul, map_smul, map_smul, ← map_arcBPolyBPartial, ← map_arcBPolyBPartial,
      ← map_arcBPolyBPartial, hInt i j _, map_nsmul, smul_comm]
  | add g₁ g₂ ih₁ ih₂ => simp [ih₁, ih₂, smul_add]

/-- The $R$-algebra homomorphism $\tilde Q_h^R \colon R[x^{(k)}_{ij}] \to \mathfrak{B}^R$ sending
$x^{(k)}_{ij} \mapsto \bar\partial^k \sum_{l < h} a^{(0)}_{il} b^{(0)}_{jl}$. -/
noncomputable def tildeQHom (R : Type*) [CommRing R] (p q h : ℕ) :
    ArcMatPoly R p q →ₐ[R] ArcBPoly R p q h :=
  arcLiftAlgHom (arcBPolyBPartial R p q h) fun i j ↦ ∑ l : Fin h, arcA i l 0 * arcB j l 0

/-- Definitional unfolding of `tildeQHom`. -/
theorem tildeQHom_def (R : Type*) [CommRing R] (p q h : ℕ) :
    tildeQHom R p q h =
      arcLiftAlgHom (arcBPolyBPartial R p q h) fun i j ↦ ∑ l : Fin h, arcA i l 0 * arcB j l 0 :=
  rfl

@[simp, grind =]
theorem tildeQHom_arcX (R : Type*) [CommRing R] {p q : ℕ} (h : ℕ)
    (i : Fin p) (j : Fin q) (k : ℕ) :
    tildeQHom R p q h (arcX i j k) =
      arcBPolyBPartial R p q h k (∑ l : Fin h, arcA i l 0 * arcB j l 0) :=
  arcLiftAlgHom_arcX _ _ i j k

/-- Explicit antidiagonal expansion of $\tilde Q_h^R(x^{(k)}_{ij})$. -/
theorem tildeQHom_arcX_eq_sum (R : Type*) [CommRing R] {p q : ℕ} (h : ℕ)
    (i : Fin p) (j : Fin q) (k : ℕ) :
    tildeQHom R p q h (arcX i j k) =
      ∑ cd ∈ Finset.antidiagonal k, ∑ l : Fin h, arcA i l cd.1 * arcB j l cd.2 := by
  rw [tildeQHom_arcX, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [(arcBPolyBPartial R p q h).apply_mul]
  exact Finset.sum_congr rfl fun cd _ ↦ by simp

/-- `tildeQHom` intertwines `arcBPartial` on $R[x^{(k)}_{ij}]$ with `arcBPolyBPartial` on
$\mathfrak{B}^R$. -/
theorem tildeQHom_arcBPartial (R : Type*) [CommRing R] {p q : ℕ} (h d : ℕ)
    (a : ArcMatPoly R p q) :
    tildeQHom R p q h (arcBPartial R p q d a) =
      arcBPolyBPartial R p q h d (tildeQHom R p q h a) :=
  arcLiftAlgHom_arcBPartial (isIterative_arcBPolyBPartial R p q h) _ d a

/-- `tildeQHom` commutes with coefficient ring homomorphisms `f : R →+* S`. -/
theorem map_tildeQHom {R S : Type*} [CommRing R] [CommRing S] {p q h : ℕ} (f : R →+* S)
    (a : ArcMatPoly R p q) :
    MvPolynomial.map f (tildeQHom R p q h a) = tildeQHom S p q h (MvPolynomial.map f a) := by
  change ((MvPolynomial.map f).comp (tildeQHom R p q h).toRingHom) a =
    ((tildeQHom S p q h).toRingHom.comp (MvPolynomial.map f)) a
  refine RingHom.congr_fun (MvPolynomial.ringHom_ext (fun r ↦ by simp) ?_) a
  rintro ⟨i, j, k⟩
  change MvPolynomial.map f (tildeQHom R p q h (arcX i j k)) =
    tildeQHom S p q h (MvPolynomial.map f (arcX i j k))
  rw [map_arcX, tildeQHom_arcX, tildeQHom_arcX, map_arcBPolyBPartial]
  congr 1; simp

/-- Multilinear Cauchy–Binet expansion of $\tilde Q_h^R$ on a base $m$-minor over injective column
tuples `s : Fin m ↪ Fin h`. -/
theorem tildeQHom_minorPoly_eq_sum_emb {R : Type*} [CommRing R] {p q h m : ℕ}
    (u : Fin m → Fin p) (v : Fin m → Fin q) :
    tildeQHom R p q h (minorPoly u v) =
      ∑ s : Fin m ↪ Fin h, (∏ a : Fin m, arcA (u a) (s a) 0) *
        Matrix.det (Matrix.of fun a b : Fin m ↦ arcB (v b) (s a) 0) := by
  rw [minorPoly_def]
  change (tildeQHom R p q h).toRingHom
      (Matrix.det (Matrix.of fun a b : Fin m ↦ arcX (R := R) (u a) (v b) 0)) = _
  rw [RingHom.map_det]
  have hM : ((tildeQHom R p q h).toRingHom.mapMatrix
      (Matrix.of fun a b : Fin m ↦ arcX (R := R) (u a) (v b) 0)) =
      Matrix.of fun a b : Fin m ↦ ∑ l : Fin h, arcA (u a) l 0 * arcB (v b) l 0 := by
    ext a b; simp
  rw [hM, ← Matrix.det_transpose, Matrix.det_apply]
  have hexp : ∀ τ : Equiv.Perm (Fin m),
      Equiv.Perm.sign τ •
        (∏ a : Fin m, ∑ l : Fin h, arcA (R := R) (u a) l 0 * arcB (v (τ a)) l 0) =
        ∑ s : Fin m → Fin h, (∏ a : Fin m, arcA (R := R) (u a) (s a) 0) *
          (Equiv.Perm.sign τ • ∏ a : Fin m, arcB (v (τ a)) (s a) 0) := fun τ ↦ by
    rw [Fintype.prod_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.prod_mul_distrib, (mul_smul_comm _ _ _).symm]
  have hdet_full : (∑ τ : Equiv.Perm (Fin m),
      Equiv.Perm.sign τ • ∏ a : Fin m,
        (Matrix.of fun a b : Fin m ↦ ∑ l : Fin h, arcA (R := R) (u a) l 0 * arcB (v b) l 0)ᵀ
          (τ a) a) =
      ∑ s : Fin m → Fin h, (∏ a : Fin m, arcA (R := R) (u a) (s a) 0) *
        Matrix.det (Matrix.of fun a b : Fin m ↦ arcB (v b) (s a) 0) := by
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.sum_congr rfl fun τ _ ↦ hexp τ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1
    rw [← Matrix.det_transpose, Matrix.det_apply]; rfl
  rw [hdet_full]; symm
  refine Fintype.sum_of_injective (fun s : Fin m ↪ Fin h ↦ (s : Fin m → Fin h))
    Function.Embedding.coe_injective _ _ ?_ (fun _ ↦ rfl)
  intro s hs
  have hni : ¬ Function.Injective s := fun hi ↦ hs ⟨⟨s, hi⟩, rfl⟩
  rw [Function.not_injective_iff] at hni; rcases hni with ⟨i, j, hsij, hij⟩
  rw [Matrix.det_zero_of_row_eq hij (by ext b; simp [hsij]), mul_zero]

/-- Any $m$-minor vanishes under $\tilde Q_h^R$ when $h < m$. -/
theorem tildeQHom_minorPoly_eq_zero_of_lt {R : Type*} [CommRing R] {p q h m : ℕ}
    (u : Fin m → Fin p) (v : Fin m → Fin q) (hlt : h < m) :
    tildeQHom R p q h (minorPoly u v) = 0 := by
  rw [tildeQHom_minorPoly_eq_sum_emb]
  refine Finset.sum_eq_zero fun s _ ↦ absurd ?_ (not_le_of_gt hlt)
  simpa using Fintype.card_le_of_injective s s.injective

/-- For any $J \in \mathcal{J}$ with $\mathrm{sz}(J) > h$, $\tilde Q_h^R(J) = 0$. -/
theorem tildeQHom_eval_eq_zero_of_lt (R : Type*) [CommRing R] {p q h : ℕ}
    (J : ArcMinorSeq p q) (hlt : h < J.sz) :
    tildeQHom R p q h (J.eval R) = 0 := by
  rw [ArcMinorSeq.eval_def, tildeQHom_arcBPartial, tildeQHom_minorPoly_eq_zero_of_lt _ _ hlt,
    map_zero]

/-- The ideal $\mathfrak{R}[h + 1]$ lies in the kernel of $\tilde Q_h^R$. -/
theorem arcMinorIdeal_succ_le_ker_tildeQHom (R : Type*) [CommRing R] (p q h : ℕ) :
    arcMinorIdeal R p q (h + 1) ≤ RingHom.ker (tildeQHom R p q h).toRingHom := by
  rw [arcMinorIdeal_def, Ideal.span_le]
  rintro _ ⟨⟨u, v, n⟩, rfl⟩
  change tildeQHom R p q h (arcBPartial R p q n (minorPoly u v)) = 0
  rw [tildeQHom_arcBPartial, tildeQHom_minorPoly_eq_zero_of_lt u v (Nat.lt_succ_self h), map_zero]

/-- Quotient $R$-algebra homomorphism $Q_h^R \colon \mathfrak{R}_h^R \to \mathfrak{B}^R$ induced
by $\tilde Q_h^R$. -/
noncomputable def qHom (R : Type*) [CommRing R] (p q h : ℕ) :
    ArcDetQuotient R p q h →ₐ[R] ArcBPoly R p q h :=
  Ideal.Quotient.liftₐ (arcMinorIdeal R p q (h + 1)) (tildeQHom R p q h)
    fun _ hx ↦ arcMinorIdeal_succ_le_ker_tildeQHom R p q h hx

/-- Integral specialization $Q_h \colon \mathfrak{R}_h \to \mathfrak{B}$ of `qHom`. -/
noncomputable abbrev intQHom (p q h : ℕ) : IntArcDetQuotient p q h →ₐ[ℤ] ArcBRing p q h :=
  qHom ℤ p q h

@[simp, grind =]
theorem qHom_mk (R : Type*) [CommRing R] {p q h : ℕ} (f : ArcMatPoly R p q) :
    qHom R p q h (Ideal.Quotient.mk (arcMinorIdeal R p q (h + 1)) f) = tildeQHom R p q h f :=
  rfl

/-- Image subalgebra $\mathfrak{C}^R = Q_h^R(\mathfrak{R}_h^R) \subseteq \mathfrak{B}^R$. -/
noncomputable def arcCSubalgebra (R : Type*) [CommRing R] (p q h : ℕ) :
    Subalgebra R (ArcBPoly R p q h) :=
  (qHom R p q h).range

theorem arcCSubalgebra_def (R : Type*) [CommRing R] (p q h : ℕ) :
    arcCSubalgebra R p q h = (qHom R p q h).range := rfl

/-! ### 2. Ordering on $\tilde{\mathcal{S}}_h$, double tableaux $\mathcal{T}$, and monomials -/

/-- Order key encoding the linear order on $\mathcal{S}_h$ (`b < a`, then jet weight `k`, then
matrix index, then column index `l`). -/
def ArcBVar.orderKey {p q h : ℕ} : ArcBVar p q h → ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ
  | .b j l k => toLex (0, toLex (k, toLex ((j : ℕ), (l : ℕ))))
  | .a i l k => toLex (1, toLex (k, toLex ((i : ℕ), (l : ℕ))))

theorem ArcBVar.orderKey_injective {p q h : ℕ} :
    Function.Injective (ArcBVar.orderKey (p := p) (q := q) (h := h)) := by
  intro v₁ v₂ heq
  cases v₁ <;> cases v₂ <;> simp only [ArcBVar.orderKey, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq, Fin.val_inj] at heq
  · rcases heq with ⟨_, rfl, rfl, rfl⟩; rfl
  · omega
  · omega
  · rcases heq with ⟨_, rfl, rfl, rfl⟩; rfl

/-- Total linear order on $\mathcal{S}_h$: every $b^{(k)}_{jl}$ precedes every $a^{(k')}_{i'l'}$,
and within $a$ or $b$ comparison proceeds lexicographically on $(k, i, l)$. -/
instance ArcBVar.instLinearOrder {p q h : ℕ} : LinearOrder (ArcBVar p q h) :=
  LinearOrder.lift' ArcBVar.orderKey ArcBVar.orderKey_injective

@[simp]
theorem ArcBVar.b_lt_a {p q h : ℕ} (j : Fin q) (l : Fin h) (k : ℕ)
    (i' : Fin p) (l' : Fin h) (k' : ℕ) :
    (ArcBVar.b j l k : ArcBVar p q h) < ArcBVar.a i' l' k' := by
  change ArcBVar.orderKey (.b j l k) < ArcBVar.orderKey (.a i' l' k')
  simp [ArcBVar.orderKey, Prod.Lex.toLex_lt_toLex]

theorem ArcBVar.a_lt_a_iff {p q h : ℕ} (i₁ i₂ : Fin p) (l₁ l₂ : Fin h) (k₁ k₂ : ℕ) :
    (ArcBVar.a i₁ l₁ k₁ : ArcBVar p q h) < ArcBVar.a i₂ l₂ k₂ ↔
      k₁ < k₂ ∨ (k₁ = k₂ ∧ (i₁ < i₂ ∨ (i₁ = i₂ ∧ l₁ < l₂))) := by
  change ArcBVar.orderKey (.a i₁ l₁ k₁) < ArcBVar.orderKey (.a i₂ l₂ k₂) ↔ _
  simp [ArcBVar.orderKey, Prod.Lex.toLex_lt_toLex, Fin.ext_iff]

theorem ArcBVar.b_lt_b_iff {p q h : ℕ} (j₁ j₂ : Fin q) (l₁ l₂ : Fin h) (k₁ k₂ : ℕ) :
    (ArcBVar.b j₁ l₁ k₁ : ArcBVar p q h) < ArcBVar.b j₂ l₂ k₂ ↔
      k₁ < k₂ ∨ (k₁ = k₂ ∧ (j₁ < j₂ ∨ (j₁ = j₂ ∧ l₁ < l₂))) := by
  change ArcBVar.orderKey (.b j₁ l₁ k₁) < ArcBVar.orderKey (.b j₂ l₂ k₂) ↔ _
  simp [ArcBVar.orderKey, Prod.Lex.toLex_lt_toLex, Fin.ext_iff]

theorem ArcBVar.a_le_a_same_col_iff {p q h : ℕ} (i₁ i₂ : Fin p) (l : Fin h) (k₁ k₂ : ℕ) :
    (ArcBVar.a i₁ l k₁ : ArcBVar p q h) ≤ ArcBVar.a i₂ l k₂ ↔ pairLE (i₁, k₁) (i₂, k₂) := by
  rw [le_iff_lt_or_eq, ArcBVar.a_lt_a_iff, pairLE_iff]
  constructor
  · rintro ((hk | ⟨rfl, hi | ⟨rfl, hl⟩⟩) | heq)
    · exact Or.inl hk
    · exact Or.inr ⟨rfl, hi.le⟩
    · exact absurd hl (lt_irrefl _)
    · injection heq with hi _ hk; subst hi; subst hk; exact Or.inr ⟨rfl, le_rfl⟩
  · rintro (hk | ⟨rfl, hi⟩)
    · exact Or.inl (Or.inl hk)
    · rcases lt_or_eq_of_le hi with hlt | rfl
      · exact Or.inl (Or.inr ⟨rfl, Or.inl hlt⟩)
      · exact Or.inr rfl

theorem ArcBVar.b_le_b_same_col_iff {p q h : ℕ} (j₁ j₂ : Fin q) (l : Fin h) (k₁ k₂ : ℕ) :
    (ArcBVar.b j₁ l k₁ : ArcBVar p q h) ≤ ArcBVar.b j₂ l k₂ ↔ pairLE (j₁, k₁) (j₂, k₂) := by
  rw [le_iff_lt_or_eq, ArcBVar.b_lt_b_iff, pairLE_iff]
  constructor
  · rintro ((hk | ⟨rfl, hj | ⟨rfl, hl⟩⟩) | heq)
    · exact Or.inl hk
    · exact Or.inr ⟨rfl, hj.le⟩
    · exact absurd hl (lt_irrefl _)
    · injection heq with hj _ hk; subst hj; subst hk; exact Or.inr ⟨rfl, le_rfl⟩
  · rintro (hk | ⟨rfl, hj⟩)
    · exact Or.inl (Or.inl hk)
    · rcases lt_or_eq_of_le hj with hlt | rfl
      · exact Or.inl (Or.inr ⟨rfl, Or.inl hlt⟩)
      · exact Or.inr rfl

/-- Extended alphabet $\tilde{\mathcal{S}}_h = \mathcal{S}_h \cup \{*\}$, where `⊤` represents $*$
and `(v : ArcBEntry p q h) < ⊤` for all $v \in \mathcal{S}_h$. -/
abbrev ArcBEntry (p q h : ℕ) : Type := WithTop (ArcBVar p q h)

/-- A double tableau in $\mathcal{T}$ with $m$ non-empty rows, left entries $y_{s,l} \in
\{a^{(k)}_{il}\} \cup \{*\}$, right entries $z_{s,l} \in \{b^{(k)}_{jl}\} \cup \{*\}$, and
non-decreasing columns. -/
@[ext]
structure DoubleTableau (p q h : ℕ) where
  /-- Number of rows $m \ge 0$. -/
  m : ℕ
  /-- Left entries $y_{s, l} \in \tilde{\mathcal{S}}_h$. -/
  y : Fin m → Fin h → ArcBEntry p q h
  /-- Right entries $z_{s, l} \in \tilde{\mathcal{S}}_h$. -/
  z : Fin m → Fin h → ArcBEntry p q h
  /-- Non-$*$ left entries in column $l$ have the form $a^{(k)}_{il}$. -/
  y_valid : ∀ (s : Fin m) (l : Fin h) (v : ArcBVar p q h), y s l = v → ∃ i k, v = .a i l k
  /-- Non-$*$ right entries in column $l$ have the form $b^{(k)}_{jl}$. -/
  z_valid : ∀ (s : Fin m) (l : Fin h) (v : ArcBVar p q h), z s l = v → ∃ j k, v = .b j l k
  /-- Every row contains at least one element of $\mathcal{S}_h$. -/
  row_nonempty : ∀ s : Fin m, (∃ l : Fin h, y s l ≠ ⊤) ∨ (∃ l : Fin h, z s l ≠ ⊤)
  /-- Each left column is non-decreasing down the rows. -/
  y_mono : ∀ l : Fin h, Monotone fun s : Fin m ↦ y s l
  /-- Each right column is non-decreasing down the rows. -/
  z_mono : ∀ l : Fin h, Monotone fun s : Fin m ↦ z s l
  deriving DecidableEq

theorem DoubleTableau.eq_of_m_y_z_eq {p q h : ℕ} {T₁ T₂ : DoubleTableau p q h}
    (hm : T₁.m = T₂.m)
    (hy : ∀ (s₁ : Fin T₁.m) (s₂ : Fin T₂.m), s₁.1 = s₂.1 → ∀ l, T₁.y s₁ l = T₂.y s₂ l)
    (hz : ∀ (s₁ : Fin T₁.m) (s₂ : Fin T₂.m), s₁.1 = s₂.1 → ∀ l, T₁.z s₁ l = T₂.z s₂ l) :
    T₁ = T₂ := by
  rcases T₁ with ⟨m₁, y₁, z₁, _, _, _, _, _⟩
  rcases T₂ with ⟨m₂, y₂, z₂, _, _, _, _, _⟩
  dsimp only at hm hy hz; subst hm
  have hy' : y₁ = y₂ := funext fun s ↦ funext fun l ↦ hy s s rfl l
  have hz' : z₁ = z₂ := funext fun s ↦ funext fun l ↦ hz s s rfl l
  subst hy'; subst hz'; rfl

theorem DoubleTableau.y_congr {p q h : ℕ} {T₁ T₂ : DoubleTableau p q h} (heq : T₁ = T₂)
    {s₁ : Fin T₁.m} {s₂ : Fin T₂.m} (hs : s₁.1 = s₂.1) (l : Fin h) :
    T₁.y s₁ l = T₂.y s₂ l := by
  subst heq; exact congr_arg (T₁.y · l) (Fin.ext hs)

theorem DoubleTableau.z_congr {p q h : ℕ} {T₁ T₂ : DoubleTableau p q h} (heq : T₁ = T₂)
    {s₁ : Fin T₁.m} {s₂ : Fin T₂.m} (hs : s₁.1 = s₂.1) (l : Fin h) :
    T₁.z s₁ l = T₂.z s₂ l := by
  subst heq; exact congr_arg (T₁.z · l) (Fin.ext hs)

/-- Monomial contribution of a single entry in $\tilde{\mathcal{S}}_h$. -/
noncomputable def entryToMonomial {p q h : ℕ} (x : ArcBEntry p q h) : ArcBVar p q h →₀ ℕ :=
  x.recTopCoe 0 fun v ↦ Finsupp.single v 1

@[simp, grind =]
theorem entryToMonomial_top {p q h : ℕ} : entryToMonomial (⊤ : ArcBEntry p q h) = 0 := rfl

@[simp, grind =]
theorem entryToMonomial_coe {p q h : ℕ} (v : ArcBVar p q h) :
    entryToMonomial (v : ArcBEntry p q h) = Finsupp.single v 1 := rfl

/-- Monomial in $\mathfrak{B}$ represented by a double tableau $T \in \mathcal{T}$. -/
noncomputable def DoubleTableau.toMonomial {p q h : ℕ} (T : DoubleTableau p q h) :
    ArcBVar p q h →₀ ℕ :=
  (∑ s : Fin T.m, ∑ l : Fin h, entryToMonomial (T.y s l)) +
    (∑ s : Fin T.m, ∑ l : Fin h, entryToMonomial (T.z s l))

theorem DoubleTableau.toMonomial_def {p q h : ℕ} (T : DoubleTableau p q h) :
    T.toMonomial = (∑ s : Fin T.m, ∑ l : Fin h, entryToMonomial (T.y s l)) +
      (∑ s : Fin T.m, ∑ l : Fin h, entryToMonomial (T.z s l)) := rfl

/-- Predicate selecting left variables $a^{(k)}_{il}$ in column $l$. -/
def isColAVar {p q h : ℕ} (l : Fin h) : ArcBVar p q h → Prop
  | .a _ l' _ => l' = l
  | .b _ _ _ => False

@[simp, grind =] theorem isColAVar_a {p q h : ℕ} (l : Fin h) (i : Fin p) (l' : Fin h) (k : ℕ) :
    isColAVar (p := p) (q := q) l (.a i l' k) ↔ l' = l := Iff.rfl

@[simp] theorem isColAVar_b {p q h : ℕ} (l : Fin h) (j : Fin q) (l' : Fin h) (k : ℕ) :
    ¬ isColAVar (p := p) (q := q) l (.b j l' k) := id

instance instDecidablePredIsColAVar {p q h : ℕ} (l : Fin h) :
    DecidablePred (isColAVar (p := p) (q := q) l)
  | .a _ l' _ => decEq l' l
  | .b _ _ _ => isFalse id

/-- Predicate selecting right variables $b^{(k)}_{jl}$ in column $l$. -/
def isColBVar {p q h : ℕ} (l : Fin h) : ArcBVar p q h → Prop
  | .a _ _ _ => False
  | .b _ l' _ => l' = l

@[simp] theorem isColBVar_a {p q h : ℕ} (l : Fin h) (i : Fin p) (l' : Fin h) (k : ℕ) :
    ¬ isColBVar (p := p) (q := q) l (.a i l' k) := id

@[simp, grind =] theorem isColBVar_b {p q h : ℕ} (l : Fin h) (j : Fin q) (l' : Fin h) (k : ℕ) :
    isColBVar (p := p) (q := q) l (.b j l' k) ↔ l' = l := Iff.rfl

instance instDecidablePredIsColBVar {p q h : ℕ} (l : Fin h) :
    DecidablePred (isColBVar (p := p) (q := q) l)
  | .a _ _ _ => isFalse id
  | .b _ l' _ => decEq l' l

/-- Sorted list of left variables in column $l$ of a monomial $\mu$. -/
def monomialColAList {p q h : ℕ} (μ : ArcBVar p q h →₀ ℕ) (l : Fin h) : List (ArcBVar p q h) :=
  (μ.toMultiset.filter (isColAVar l)).sort (· ≤ ·)

theorem monomialColAList_def {p q h : ℕ} (μ : ArcBVar p q h →₀ ℕ) (l : Fin h) :
    monomialColAList μ l = (μ.toMultiset.filter (isColAVar l)).sort (· ≤ ·) := rfl

/-- Sorted list of right variables in column $l$ of a monomial $\mu$. -/
def monomialColBList {p q h : ℕ} (μ : ArcBVar p q h →₀ ℕ) (l : Fin h) : List (ArcBVar p q h) :=
  (μ.toMultiset.filter (isColBVar l)).sort (· ≤ ·)

theorem monomialColBList_def {p q h : ℕ} (μ : ArcBVar p q h →₀ ℕ) (l : Fin h) :
    monomialColBList μ l = (μ.toMultiset.filter (isColBVar l)).sort (· ≤ ·) := rfl

/-- Lookup of row `s` in a sorted column list, padding out-of-bounds indices with `⊤` ($*$). -/
def listGetEntry {p q h : ℕ} (L : List (ArcBVar p q h)) (s : ℕ) : ArcBEntry p q h :=
  match L[s]? with
  | some v => v
  | none => ⊤

@[simp]
theorem listGetEntry_of_lt {p q h : ℕ} (L : List (ArcBVar p q h)) {s : ℕ} (hs : s < L.length) :
    listGetEntry L s = (L[s] : ArcBEntry p q h) := by
  simp [listGetEntry, hs]

@[simp]
theorem listGetEntry_of_le {p q h : ℕ} (L : List (ArcBVar p q h)) {s : ℕ} (hs : L.length ≤ s) :
    listGetEntry L s = ⊤ := by
  simp [listGetEntry, List.getElem?_eq_none hs]

theorem listGetEntry_ne_top_iff {p q h : ℕ} (L : List (ArcBVar p q h)) (s : ℕ) :
    listGetEntry L s ≠ ⊤ ↔ s < L.length := by
  by_cases hs : s < L.length
  · simp [hs]
  · simp [Nat.le_of_not_lt hs]

theorem listGetEntry_mono {p q h : ℕ} {L : List (ArcBVar p q h)} (hsort : L.Pairwise (· ≤ ·))
    {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) : listGetEntry L s₁ ≤ listGetEntry L s₂ := by
  by_cases hs₂ : s₂ < L.length
  · have hs₁ : s₁ < L.length := lt_of_le_of_lt hle hs₂
    rw [listGetEntry_of_lt L hs₁, listGetEntry_of_lt L hs₂, WithTop.coe_le_coe]
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsort s₁ s₂ hs₁ hs₂ hlt
  · rw [listGetEntry_of_le L (Nat.le_of_not_lt hs₂)]; exact le_top

/-- Number of rows of the double tableau associated to a monomial $\mu$. -/
def monomialRowCount {p q h : ℕ} (μ : ArcBVar p q h →₀ ℕ) : ℕ :=
  Finset.univ.sup fun l : Fin h ↦ max (monomialColAList μ l).length (monomialColBList μ l).length

theorem monomialRowCount_def {p q h : ℕ} (μ : ArcBVar p q h →₀ ℕ) :
    monomialRowCount μ = Finset.univ.sup fun l : Fin h ↦
      max (monomialColAList μ l).length (monomialColBList μ l).length := rfl

/-- Double tableau in $\mathcal{T}$ reconstructed from a monomial $\mu : \mathcal{S}_h \to_0
\mathbb{N}$. -/
def DoubleTableau.ofMonomial {p q h : ℕ} (μ : ArcBVar p q h →₀ ℕ) : DoubleTableau p q h where
  m := monomialRowCount μ
  y s l := listGetEntry (monomialColAList μ l) s.1
  z s l := listGetEntry (monomialColBList μ l) s.1
  y_valid s l v hv := by
    have hs : s.1 < (monomialColAList μ l).length :=
      (listGetEntry_ne_top_iff _ _).mp (hv ▸ WithTop.coe_ne_top)
    rw [listGetEntry_of_lt _ hs, WithTop.coe_eq_coe] at hv
    have hmem : v ∈ μ.toMultiset.filter (isColAVar l) := by
      rw [← Multiset.mem_sort (r := (· ≤ ·)), ← hv]; exact List.getElem_mem hs
    have hcol : isColAVar l v := (Multiset.mem_filter.mp hmem).2
    cases v with
    | a i l' k => cases hcol; exact ⟨i, k, rfl⟩
    | b _ _ _ => exact absurd hcol id
  z_valid s l v hv := by
    have hs : s.1 < (monomialColBList μ l).length :=
      (listGetEntry_ne_top_iff _ _).mp (hv ▸ WithTop.coe_ne_top)
    rw [listGetEntry_of_lt _ hs, WithTop.coe_eq_coe] at hv
    have hmem : v ∈ μ.toMultiset.filter (isColBVar l) := by
      rw [← Multiset.mem_sort (r := (· ≤ ·)), ← hv]; exact List.getElem_mem hs
    have hcol : isColBVar l v := (Multiset.mem_filter.mp hmem).2
    cases v with
    | a _ _ _ => exact absurd hcol id
    | b j l' k => cases hcol; exact ⟨j, k, rfl⟩
  row_nonempty s := by
    have hs : s.1 < Finset.univ.sup (fun l : Fin h ↦
        max (monomialColAList μ l).length (monomialColBList μ l).length) := s.2
    rw [Finset.lt_sup_iff] at hs
    rcases hs with ⟨l, _, hmax⟩
    rcases lt_max_iff.mp hmax with ha | hb
    · exact Or.inl ⟨l, (listGetEntry_ne_top_iff _ _).mpr ha⟩
    · exact Or.inr ⟨l, (listGetEntry_ne_top_iff _ _).mpr hb⟩
  y_mono l _ _ hle := listGetEntry_mono (Multiset.pairwise_sort _ (· ≤ ·)) hle
  z_mono l _ _ hle := listGetEntry_mono (Multiset.pairwise_sort _ (· ≤ ·)) hle

@[simp, grind =]
theorem DoubleTableau.ofMonomial_m {p q h : ℕ} (μ : ArcBVar p q h →₀ ℕ) :
    (DoubleTableau.ofMonomial μ).m = monomialRowCount μ := rfl

@[simp, grind =]
theorem DoubleTableau.ofMonomial_y {p q h : ℕ} (μ : ArcBVar p q h →₀ ℕ)
    (s : Fin (DoubleTableau.ofMonomial μ).m) (l : Fin h) :
    (DoubleTableau.ofMonomial μ).y s l = listGetEntry (monomialColAList μ l) s.1 := rfl

@[simp, grind =]
theorem DoubleTableau.ofMonomial_z {p q h : ℕ} (μ : ArcBVar p q h →₀ ℕ)
    (s : Fin (DoubleTableau.ofMonomial μ).m) (l : Fin h) :
    (DoubleTableau.ofMonomial μ).z s l = listGetEntry (monomialColBList μ l) s.1 := rfl

theorem finsupp_sum_apply {ι α : Type*} (s : Finset ι) (f : ι → α →₀ ℕ) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ h ih => simp only [Finset.sum_cons h, Finsupp.add_apply, ih]

private lemma sum_entryToMonomial_listGetEntry {p q h : ℕ} (L : List (ArcBVar p q h))
    {m : ℕ} (hm : L.length ≤ m) (v : ArcBVar p q h) :
    (∑ s : Fin m, entryToMonomial (listGetEntry L s.1)) v = L.count v := by
  induction L generalizing m with
  | nil => simp
  | cons x xs ih =>
    cases m with
    | zero => simp at hm
    | succ m' =>
      rw [Fin.sum_univ_succ, Finsupp.add_apply, Fin.val_zero,
        listGetEntry_of_lt (x :: xs) (Nat.succ_pos _), entryToMonomial_coe]
      have htail : (∑ i : Fin m', entryToMonomial (listGetEntry (x :: xs) (i.succ : ℕ))) v =
          (∑ i : Fin m', entryToMonomial (listGetEntry xs i.1)) v := by
        rw [finsupp_sum_apply, finsupp_sum_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [listGetEntry]
      rw [htail, ih (Nat.le_of_succ_le_succ hm), List.count_cons, Finsupp.single_apply]
      by_cases hxv : x = v <;> simp [hxv, Nat.add_comm]

theorem DoubleTableau.toMonomial_ofMonomial {p q h : ℕ} (μ : ArcBVar p q h →₀ ℕ) :
    (DoubleTableau.ofMonomial μ).toMonomial = μ := by
  ext v
  rw [DoubleTableau.toMonomial, Finsupp.add_apply]
  have hleA : ∀ l : Fin h, (monomialColAList μ l).length ≤ monomialRowCount μ := fun l ↦
    le_trans (le_max_left _ _) (Finset.le_sup (f := fun l : Fin h ↦
      max (monomialColAList μ l).length (monomialColBList μ l).length) (Finset.mem_univ l))
  have hleB : ∀ l : Fin h, (monomialColBList μ l).length ≤ monomialRowCount μ := fun l ↦
    le_trans (le_max_right _ _) (Finset.le_sup (f := fun l : Fin h ↦
      max (monomialColAList μ l).length (monomialColBList μ l).length) (Finset.mem_univ l))
  have hsumA : (∑ s : Fin (DoubleTableau.ofMonomial μ).m, ∑ l : Fin h,
      entryToMonomial ((DoubleTableau.ofMonomial μ).y s l)) v =
      ∑ l : Fin h, (monomialColAList μ l).count v := by
    rw [Finset.sum_comm, finsupp_sum_apply]
    exact Finset.sum_congr rfl fun l _ ↦ sum_entryToMonomial_listGetEntry _ (hleA l) v
  have hsumB : (∑ s : Fin (DoubleTableau.ofMonomial μ).m, ∑ l : Fin h,
      entryToMonomial ((DoubleTableau.ofMonomial μ).z s l)) v =
      ∑ l : Fin h, (monomialColBList μ l).count v := by
    rw [Finset.sum_comm, finsupp_sum_apply]
    exact Finset.sum_congr rfl fun l _ ↦ sum_entryToMonomial_listGetEntry _ (hleB l) v
  rw [hsumA, hsumB]
  have hcntA : ∀ l : Fin h, (monomialColAList μ l).count v =
      if isColAVar l v then μ v else 0 := fun l ↦ by
    rw [monomialColAList, ← Multiset.coe_count, Multiset.sort_eq, Multiset.count_filter,
      Finsupp.count_toMultiset]
  have hcntB : ∀ l : Fin h, (monomialColBList μ l).count v =
      if isColBVar l v then μ v else 0 := fun l ↦ by
    rw [monomialColBList, ← Multiset.coe_count, Multiset.sort_eq, Multiset.count_filter,
      Finsupp.count_toMultiset]
  simp only [hcntA, hcntB]
  cases v with
  | a i l₀ k =>
    have hB : ∀ l : Fin h, ¬ isColBVar l (.a (q := q) i l₀ k) := fun _ h ↦ h
    simp only [hB, ↓reduceIte, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single l₀
      (fun x _ hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hx) (by simp)]
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  | b j l₀ k =>
    have hA : ∀ l : Fin h, ¬ isColAVar l (.b (p := p) j l₀ k) := fun _ h ↦ h
    simp only [hA, ↓reduceIte, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single l₀
      (fun x _ hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hx) (by simp)]
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

private def entryListOfMono {p q h m : ℕ} (f : Fin m → ArcBEntry p q h) : List (ArcBVar p q h) :=
  (List.ofFn f).filterMap fun x ↦ x.recTopCoe none some

private lemma entryListOfMono_spec {p q h : ℕ} :
    ∀ {m : ℕ} (f : Fin m → ArcBEntry p q h), Monotone f →
      (entryListOfMono f).length ≤ m ∧
      (entryListOfMono f).Pairwise (· ≤ ·) ∧
      (∀ s : Fin m, listGetEntry (entryListOfMono f) s.1 = f s) ∧
      (∀ v : ArcBVar p q h, (entryListOfMono f).count v =
        (∑ s : Fin m, entryToMonomial (f s)) v)
  | 0, f, _ => by simp [entryListOfMono]
  | m + 1, f, hmono => by
    let f' : Fin m → ArcBEntry p q h := fun i ↦ f i.succ
    have hmono' : Monotone f' := fun i j hij ↦ hmono (Fin.succ_le_succ_iff.mpr hij)
    rcases entryListOfMono_spec f' hmono' with ⟨hlen', hpw', hget', hcnt'⟩
    rcases f0_eq : f 0 with _ | v₀
    · have hf_top : ∀ s : Fin (m + 1), f s = ⊤ := fun s ↦
        top_unique ((show (⊤ : ArcBEntry p q h) = f 0 from f0_eq.symm) ▸ hmono (Fin.zero_le s))
      have hempty : entryListOfMono f = [] := List.filterMap_eq_nil_iff.mpr fun x hx ↦ by
        rcases List.mem_ofFn.mp hx with ⟨s, rfl⟩; rw [hf_top s]; rfl
      rw [hempty]
      exact ⟨Nat.zero_le _, List.Pairwise.nil, fun s ↦ by simp [hf_top s],
        fun _ ↦ by simp [hf_top]⟩
    · have hv₀ : f 0 = (v₀ : ArcBEntry p q h) := f0_eq
      have hcons : entryListOfMono f = v₀ :: entryListOfMono f' := by
        simp [entryListOfMono, hv₀]; rfl
      rw [hcons]
      refine ⟨Nat.succ_le_succ hlen', List.Pairwise.cons (fun w hw ↦ ?_) hpw', ?_, fun v ↦ ?_⟩
      · rcases List.mem_iff_getElem.mp hw with ⟨idx, hidx, rfl⟩
        have hidx_m : idx < m := lt_of_lt_of_le hidx hlen'
        have h1 := hget' ⟨idx, hidx_m⟩
        rw [listGetEntry_of_lt _ hidx] at h1
        have hle0 : f 0 ≤ f' ⟨idx, hidx_m⟩ := hmono (Fin.zero_le _)
        rwa [hv₀, ← h1, WithTop.coe_le_coe] at hle0
      · intro s; refine Fin.cases (by simp [hv₀]) (fun i ↦ ?_) s
        simpa [listGetEntry] using hget' i
      · rw [Fin.sum_univ_succ, Finsupp.add_apply, hv₀, entryToMonomial_coe, ← hcnt' v,
          List.count_cons, Finsupp.single_apply]
        by_cases hv : v₀ = v <;> simp [hv, Nat.add_comm]

private lemma sort_filter_eq_entryListOfMono {p q h m : ℕ}
    (μ : ArcBVar p q h →₀ ℕ) (P : ArcBVar p q h → Prop) [DecidablePred P]
    (f : Fin m → ArcBEntry p q h) (hmono : Monotone f)
    (hvalid : ∀ (s : Fin m) (v : ArcBVar p q h), f s = v → P v)
    (hmu : ∀ v : ArcBVar p q h, P v → μ v = (∑ s : Fin m, entryToMonomial (f s)) v) :
    (μ.toMultiset.filter P).sort (· ≤ ·) = entryListOfMono f := by
  rcases entryListOfMono_spec f hmono with ⟨hlen, hpw, hget, hcnt⟩
  refine List.Perm.eq_of_sortedLE (Multiset.pairwise_sort _ (· ≤ ·)).sortedLE hpw.sortedLE ?_
  rw [← Multiset.coe_eq_coe, Multiset.sort_eq, Multiset.ext]
  intro v; rw [Multiset.count_filter, Finsupp.count_toMultiset, Multiset.coe_count]
  by_cases hpv : P v
  · simp [hpv, hmu v hpv, hcnt v]
  · simp only [hpv, ↓reduceIte]
    refine ((List.count_eq_zero (a := v) (l := entryListOfMono f)).mpr fun hmem ↦ hpv ?_).symm
    rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, rfl⟩
    have hidx_m : idx < m := lt_of_lt_of_le hidx hlen
    have h1 := hget ⟨idx, hidx_m⟩
    rw [listGetEntry_of_lt _ hidx] at h1
    exact hvalid ⟨idx, hidx_m⟩ _ h1.symm

theorem DoubleTableau.ofMonomial_toMonomial {p q h : ℕ} (T : DoubleTableau p q h) :
    DoubleTableau.ofMonomial T.toMonomial = T := by
  let μ := T.toMonomial
  have hcolA : ∀ l : Fin h, monomialColAList μ l = entryListOfMono (fun s ↦ T.y s l) := fun l ↦
    sort_filter_eq_entryListOfMono μ (isColAVar l) (fun s ↦ T.y s l) (T.y_mono l)
      (fun s v hv ↦ by rcases T.y_valid s l v hv with ⟨_, _, rfl⟩; rfl) fun v hv ↦ by
        rw [show μ = T.toMonomial from rfl, DoubleTableau.toMonomial, Finsupp.add_apply]
        have hz0 : (∑ s : Fin T.m, ∑ l' : Fin h, entryToMonomial (T.z s l')) v = 0 := by
          rw [finsupp_sum_apply]; refine Finset.sum_eq_zero fun s _ ↦ ?_
          rw [finsupp_sum_apply]; refine Finset.sum_eq_zero fun l' _ ↦ ?_
          rcases htz : T.z s l' with _ | w
          · rfl
          · rcases T.z_valid s l' w htz with ⟨_, _, rfl⟩
            exact Finsupp.single_eq_of_ne (by rintro rfl; exact hv)
        have hy_other : ∀ l' : Fin h, l' ≠ l →
            (∑ s : Fin T.m, entryToMonomial (T.y s l')) v = 0 := fun l' hne ↦ by
          rw [finsupp_sum_apply]; refine Finset.sum_eq_zero fun s _ ↦ ?_
          rcases hty : T.y s l' with _ | w
          · rfl
          · rcases T.y_valid s l' w hty with ⟨_, _, rfl⟩
            exact Finsupp.single_eq_of_ne (by rintro rfl; exact hne hv)
        rw [hz0, add_zero, Finset.sum_comm, finsupp_sum_apply,
          Finset.sum_eq_single l (fun l' _ hne ↦ hy_other l' hne) (by simp), finsupp_sum_apply]
  have hcolB : ∀ l : Fin h, monomialColBList μ l = entryListOfMono (fun s ↦ T.z s l) := fun l ↦
    sort_filter_eq_entryListOfMono μ (isColBVar l) (fun s ↦ T.z s l) (T.z_mono l)
      (fun s v hv ↦ by rcases T.z_valid s l v hv with ⟨_, _, rfl⟩; rfl) fun v hv ↦ by
        rw [show μ = T.toMonomial from rfl, DoubleTableau.toMonomial, Finsupp.add_apply]
        have hy0 : (∑ s : Fin T.m, ∑ l' : Fin h, entryToMonomial (T.y s l')) v = 0 := by
          rw [finsupp_sum_apply]; refine Finset.sum_eq_zero fun s _ ↦ ?_
          rw [finsupp_sum_apply]; refine Finset.sum_eq_zero fun l' _ ↦ ?_
          rcases hty : T.y s l' with _ | w
          · rfl
          · rcases T.y_valid s l' w hty with ⟨_, _, rfl⟩
            exact Finsupp.single_eq_of_ne (by rintro rfl; exact hv)
        have hz_other : ∀ l' : Fin h, l' ≠ l →
            (∑ s : Fin T.m, entryToMonomial (T.z s l')) v = 0 := fun l' hne ↦ by
          rw [finsupp_sum_apply]; refine Finset.sum_eq_zero fun s _ ↦ ?_
          rcases htz : T.z s l' with _ | w
          · rfl
          · rcases T.z_valid s l' w htz with ⟨_, _, rfl⟩
            exact Finsupp.single_eq_of_ne (by rintro rfl; exact hne hv)
        rw [hy0, zero_add, Finset.sum_comm, finsupp_sum_apply,
          Finset.sum_eq_single l (fun l' _ hne ↦ hz_other l' hne) (by simp), finsupp_sum_apply]
  have hm_eq : (DoubleTableau.ofMonomial μ).m = T.m := by
    change monomialRowCount μ = T.m
    apply le_antisymm
    · refine Finset.sup_le fun l _ ↦ max_le ?_ ?_
      · rw [hcolA l]; exact (entryListOfMono_spec (fun s ↦ T.y s l) (T.y_mono l)).1
      · rw [hcolB l]; exact (entryListOfMono_spec (fun s ↦ T.z s l) (T.z_mono l)).1
    · cases hm : T.m with
      | zero => exact Nat.zero_le _
      | succ m' =>
        rcases T.row_nonempty ⟨m', hm ▸ Nat.lt_succ_self m'⟩ with ⟨l, hy⟩ | ⟨l, hz⟩
        · have hget := (entryListOfMono_spec (fun s ↦ T.y s l) (T.y_mono l)).2.2.1
            ⟨m', hm ▸ Nat.lt_succ_self m'⟩
          have hlt : m' < (monomialColAList μ l).length := by
            rw [hcolA l, ← listGetEntry_ne_top_iff]; exact hget.symm ▸ hy
          exact Nat.succ_le_of_lt (lt_of_lt_of_le (lt_of_lt_of_le hlt (le_max_left _ _))
            (Finset.le_sup (f := fun l : Fin h ↦
              max (monomialColAList μ l).length (monomialColBList μ l).length)
              (Finset.mem_univ l)))
        · have hget := (entryListOfMono_spec (fun s ↦ T.z s l) (T.z_mono l)).2.2.1
            ⟨m', hm ▸ Nat.lt_succ_self m'⟩
          have hlt : m' < (monomialColBList μ l).length := by
            rw [hcolB l, ← listGetEntry_ne_top_iff]; exact hget.symm ▸ hz
          exact Nat.succ_le_of_lt (lt_of_lt_of_le (lt_of_lt_of_le hlt (le_max_right _ _))
            (Finset.le_sup (f := fun l : Fin h ↦
              max (monomialColAList μ l).length (monomialColBList μ l).length)
              (Finset.mem_univ l)))
  refine DoubleTableau.eq_of_m_y_z_eq hm_eq (fun s₁ s₂ hs l ↦ ?_) (fun s₁ s₂ hs l ↦ ?_)
  · rw [DoubleTableau.ofMonomial_y, hs, hcolA l]
    exact (entryListOfMono_spec (fun s ↦ T.y s l) (T.y_mono l)).2.2.1 s₂
  · rw [DoubleTableau.ofMonomial_z, hs, hcolB l]
    exact (entryListOfMono_spec (fun s ↦ T.z s l) (T.z_mono l)).2.2.1 s₂

/-- Explicit bijection between double tableaux $\mathcal{T}$ and monomials of $\mathfrak{B}$. -/
noncomputable def doubleTableauEquivMonomial (p q h : ℕ) :
    DoubleTableau p q h ≃ (ArcBVar p q h →₀ ℕ) where
  toFun := DoubleTableau.toMonomial
  invFun := DoubleTableau.ofMonomial
  left_inv := DoubleTableau.ofMonomial_toMonomial
  right_inv := DoubleTableau.toMonomial_ofMonomial

@[simp, grind =]
theorem doubleTableauEquivMonomial_apply {p q h : ℕ} (T : DoubleTableau p q h) :
    doubleTableauEquivMonomial p q h T = T.toMonomial := rfl

@[simp, grind =]
theorem doubleTableauEquivMonomial_symm_apply {p q h : ℕ} (μ : ArcBVar p q h →₀ ℕ) :
    (doubleTableauEquivMonomial p q h).symm μ = DoubleTableau.ofMonomial μ := rfl

/-- Reverse-column word $y_{s,h-1}\cdots y_{s,0} z_{s,h-1}\cdots z_{s,0}$ of row `s` of $T$. -/
def DoubleTableau.rowWord {p q h : ℕ} (T : DoubleTableau p q h) (s : Fin T.m) :
    List (ArcBEntry p q h) :=
  (List.ofFn fun l : Fin h ↦ T.y s l).reverse ++ (List.ofFn fun l : Fin h ↦ T.z s l).reverse

theorem DoubleTableau.rowWord_def {p q h : ℕ} (T : DoubleTableau p q h) (s : Fin T.m) :
    T.rowWord s = (List.ofFn fun l : Fin h ↦ T.y s l).reverse ++
      (List.ofFn fun l : Fin h ↦ T.z s l).reverse := rfl

@[simp, grind =]
theorem DoubleTableau.rowWord_length {p q h : ℕ} (T : DoubleTableau p q h) (s : Fin T.m) :
    (T.rowWord s).length = h + h := by
  simp [DoubleTableau.rowWord]

/-- Full reverse-column row-by-row word associated to a double tableau $T \in \mathcal{T}$. -/
def DoubleTableau.word {p q h : ℕ} (T : DoubleTableau p q h) : List (ArcBEntry p q h) :=
  (List.ofFn fun s : Fin T.m ↦ T.rowWord s).flatten

theorem DoubleTableau.word_def {p q h : ℕ} (T : DoubleTableau p q h) :
    T.word = (List.ofFn fun s : Fin T.m ↦ T.rowWord s).flatten := rfl

@[simp, grind =]
theorem DoubleTableau.word_length {p q h : ℕ} (T : DoubleTableau p q h) :
    T.word.length = T.m * (h + h) := by
  simp [DoubleTableau.word, Function.comp_def]

theorem DoubleTableau.word_injective {p q h : ℕ} :
    Function.Injective (DoubleTableau.word (p := p) (q := q) (h := h)) := by
  intro T₁ T₂ hw
  by_cases hh : h = 0
  · subst hh
    have hm₁ : T₁.m = 0 := by
      by_contra hne
      rcases T₁.row_nonempty ⟨0, Nat.pos_of_ne_zero hne⟩ with ⟨l, _⟩ | ⟨l, _⟩ <;>
        exact Fin.elim0 l
    have hm₂ : T₂.m = 0 := by
      by_contra hne
      rcases T₂.row_nonempty ⟨0, Nat.pos_of_ne_zero hne⟩ with ⟨l, _⟩ | ⟨l, _⟩ <;>
        exact Fin.elim0 l
    exact DoubleTableau.eq_of_m_y_z_eq (hm₁.trans hm₂.symm)
      (fun _ _ _ l ↦ Fin.elim0 l) (fun _ _ _ l ↦ Fin.elim0 l)
  · have hlen := congr_arg List.length hw
    rw [T₁.word_length, T₂.word_length] at hlen
    have hm : T₁.m = T₂.m := Nat.eq_of_mul_eq_mul_right (by omega) hlen
    rcases T₁ with ⟨m₁, y₁, z₁, yv₁, zv₁, rn₁, ym₁, zm₁⟩
    rcases T₂ with ⟨m₂, y₂, z₂, yv₂, zv₂, rn₂, ym₂, zm₂⟩
    dsimp only at hm; subst hm
    have hrows : ∀ (n : ℕ) (f g : Fin n → List (ArcBEntry p q h)),
        (∀ s, (f s).length = h + h) → (∀ s, (g s).length = h + h) →
        (List.ofFn f).flatten = (List.ofFn g).flatten → f = g := by
      intro n; induction n with
      | zero => intro f g _ _ _; exact funext fun s ↦ Fin.elim0 s
      | succ n ih =>
        intro f g hf hg hflat
        rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons] at hflat
        have hsplit := List.append_inj hflat ((hf 0).trans (hg 0).symm)
        have htail := ih (fun i ↦ f i.succ) (fun i ↦ g i.succ)
          (fun i ↦ hf i.succ) (fun i ↦ hg i.succ) hsplit.2
        exact funext fun s ↦ Fin.cases hsplit.1 (fun i ↦ congr_fun htail i) s
    let T₁' : DoubleTableau p q h := ⟨m₁, y₁, z₁, yv₁, zv₁, rn₁, ym₁, zm₁⟩
    let T₂' : DoubleTableau p q h := ⟨m₁, y₂, z₂, yv₂, zv₂, rn₂, ym₂, zm₂⟩
    have hr := hrows m₁ T₁'.rowWord T₂'.rowWord T₁'.rowWord_length T₂'.rowWord_length hw
    refine DoubleTableau.eq_of_m_y_z_eq rfl (fun s₁ s₂ hs l ↦ ?_) (fun s₁ s₂ hs l ↦ ?_)
    · have hss : s₁ = s₂ := Fin.ext hs; subst hss
      have hsplit := List.append_inj (congr_fun hr s₁) (by simp)
      have hl := congr_arg (fun L : List (ArcBEntry p q h) ↦ L[l.1]?)
        (List.reverse_injective hsplit.1)
      simpa using hl
    · have hss : s₁ = s₂ := Fin.ext hs; subst hss
      have hsplit := List.append_inj (congr_fun hr s₁) (by simp)
      have hl := congr_arg (fun L : List (ArcBEntry p q h) ↦ L[l.1]?)
        (List.reverse_injective hsplit.2)
      simpa using hl

/-- Reverse-column lexicographic linear order on double tableaux $\mathcal{T}$. -/
instance DoubleTableau.instLinearOrder {p q h : ℕ} : LinearOrder (DoubleTableau p q h) :=
  LinearOrder.lift' DoubleTableau.word DoubleTableau.word_injective

theorem DoubleTableau.lt_iff_word_lt {p q h : ℕ} (T₁ T₂ : DoubleTableau p q h) :
    T₁ < T₂ ↔ T₁.word < T₂.word := Iff.rfl

theorem DoubleTableau.le_iff_word_le {p q h : ℕ} (T₁ T₂ : DoubleTableau p q h) :
    T₁ ≤ T₂ ↔ T₁.word ≤ T₂.word := Iff.rfl

/-- Single-row double tableau associated to $E \in \mathcal{E}$ with $\mathrm{sz}(E) \le h$. -/
def singleRowTableau {p q h : ℕ} (E : ArcElemSeq p q) (hsz : E.sz ≤ h) : DoubleTableau p q h where
  m := 1
  y _ l := if hl : l.1 < E.sz then
      ((ArcBVar.a (E.u ⟨l.1, hl⟩) l (E.k ⟨l.1, hl⟩) : ArcBVar p q h) : ArcBEntry p q h)
    else ⊤
  z _ l := if hl : l.1 < E.sz then
      ((ArcBVar.b (E.v ⟨l.1, hl⟩) l (E.l ⟨l.1, hl⟩) : ArcBVar p q h) : ArcBEntry p q h)
    else ⊤
  y_valid _ l v hv := by
    split_ifs at hv with hl
    · rw [WithTop.coe_eq_coe] at hv; exact ⟨_, _, hv.symm⟩
    · exact absurd hv.symm WithTop.coe_ne_top
  z_valid _ l v hv := by
    split_ifs at hv with hl
    · rw [WithTop.coe_eq_coe] at hv; exact ⟨_, _, hv.symm⟩
    · exact absurd hv.symm WithTop.coe_ne_top
  row_nonempty _ := by
    have h0 : 0 < E.sz := E.sz_pos
    exact Or.inl ⟨⟨0, lt_of_lt_of_le h0 hsz⟩, by simp [h0]⟩
  y_mono _ s₁ s₂ _ := by rw [Subsingleton.elim s₁ s₂]
  z_mono _ s₁ s₂ _ := by rw [Subsingleton.elim s₁ s₂]

@[simp, grind =]
theorem singleRowTableau_m {p q h : ℕ} (E : ArcElemSeq p q) (hsz : E.sz ≤ h) :
    (singleRowTableau (q := q) E hsz).m = 1 := rfl

@[simp, grind =]
theorem singleRowTableau_y {p q h : ℕ} (E : ArcElemSeq p q) (hsz : E.sz ≤ h)
    (s : Fin (singleRowTableau E hsz).m) (l : Fin h) :
    (singleRowTableau E hsz).y s l =
      if hl : l.1 < E.sz then
        ((ArcBVar.a (E.u ⟨l.1, hl⟩) l (E.k ⟨l.1, hl⟩) : ArcBVar p q h) : ArcBEntry p q h)
      else ⊤ := rfl

@[simp, grind =]
theorem singleRowTableau_z {p q h : ℕ} (E : ArcElemSeq p q) (hsz : E.sz ≤ h)
    (s : Fin (singleRowTableau E hsz).m) (l : Fin h) :
    (singleRowTableau E hsz).z s l =
      if hl : l.1 < E.sz then
        ((ArcBVar.b (E.v ⟨l.1, hl⟩) l (E.l ⟨l.1, hl⟩) : ArcBVar p q h) : ArcBEntry p q h)
      else ⊤ := rfl

theorem IsStandardElemWord.domLE_of_le {p q : ℕ} {es : List (ArcElemSeq p q)}
    (hstd : IsStandardElemWord es) {i j : ℕ} (hij : i ≤ j) (hj : j < es.length) :
    (es[i]'(lt_of_le_of_lt hij hj)).DomLE (es[j]'hj) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact ArcElemSeq.domLE_refl _
  | succ d ih =>
    exact ArcElemSeq.domLE_trans (ih (Nat.le_add_right i d) (by omega)) (hstd.1 (i + d) hj)

/-- Double tableau $T(E_1 \cdots E_m) \in \mathcal{T}$ associated to a standard word in
$\mathcal{SM}(\mathcal{E}_h)$. -/
def tableauOfElemWord {p q h : ℕ} (es : List (ArcElemSeq p q)) (hstd : IsStandardElemWord es)
    (hsz : ∀ E ∈ es, E.sz ≤ h) : DoubleTableau p q h where
  m := es.length
  y s l := if hl : l.1 < (es[s.1]).sz then
      ((ArcBVar.a ((es[s.1]).u ⟨l.1, hl⟩) l ((es[s.1]).k ⟨l.1, hl⟩) :
        ArcBVar p q h) : ArcBEntry p q h)
    else ⊤
  z s l := if hl : l.1 < (es[s.1]).sz then
      ((ArcBVar.b ((es[s.1]).v ⟨l.1, hl⟩) l ((es[s.1]).l ⟨l.1, hl⟩) :
        ArcBVar p q h) : ArcBEntry p q h)
    else ⊤
  y_valid s l v hv := by
    split_ifs at hv with hl
    · rw [WithTop.coe_eq_coe] at hv; exact ⟨_, _, hv.symm⟩
    · exact absurd hv.symm WithTop.coe_ne_top
  z_valid s l v hv := by
    split_ifs at hv with hl
    · rw [WithTop.coe_eq_coe] at hv; exact ⟨_, _, hv.symm⟩
    · exact absurd hv.symm WithTop.coe_ne_top
  row_nonempty s := by
    have h0 : 0 < (es[s.1]).sz := (es[s.1]).sz_pos
    have hle : (es[s.1]).sz ≤ h := hsz _ (List.getElem_mem s.2)
    exact Or.inl ⟨⟨0, lt_of_lt_of_le h0 hle⟩, by simp [h0]⟩
  y_mono l s₁ s₂ hle := by
    rcases (ArcElemSeq.domLE_iff _ _).mp (hstd.domLE_of_le hle s₂.2) with ⟨_, hall⟩
    dsimp only; split_ifs with hl₁ hl₂ hl₂
    · rw [WithTop.coe_le_coe, ArcBVar.a_le_a_same_col_iff]; exact (hall ⟨l.1, hl₂⟩).1
    · exact le_top
    · omega
    · exact le_rfl
  z_mono l s₁ s₂ hle := by
    rcases (ArcElemSeq.domLE_iff _ _).mp (hstd.domLE_of_le hle s₂.2) with ⟨_, hall⟩
    dsimp only; split_ifs with hl₁ hl₂ hl₂
    · rw [WithTop.coe_le_coe, ArcBVar.b_le_b_same_col_iff]; exact (hall ⟨l.1, hl₂⟩).2
    · exact le_top
    · omega
    · exact le_rfl

@[simp, grind =]
theorem tableauOfElemWord_m {p q h : ℕ} (es : List (ArcElemSeq p q))
    (hstd : IsStandardElemWord es) (hsz : ∀ E ∈ es, E.sz ≤ h) :
    (tableauOfElemWord es hstd hsz).m = es.length := rfl

@[simp, grind =]
theorem tableauOfElemWord_y {p q h : ℕ} (es : List (ArcElemSeq p q))
    (hstd : IsStandardElemWord es) (hsz : ∀ E ∈ es, E.sz ≤ h)
    (s : Fin (tableauOfElemWord es hstd hsz).m) (l : Fin h) :
    (tableauOfElemWord es hstd hsz).y s l =
      if hl : l.1 < (es[s.1]).sz then
        ((ArcBVar.a ((es[s.1]).u ⟨l.1, hl⟩) l ((es[s.1]).k ⟨l.1, hl⟩) :
          ArcBVar p q h) : ArcBEntry p q h)
      else ⊤ := rfl

@[simp, grind =]
theorem tableauOfElemWord_z {p q h : ℕ} (es : List (ArcElemSeq p q))
    (hstd : IsStandardElemWord es) (hsz : ∀ E ∈ es, E.sz ≤ h)
    (s : Fin (tableauOfElemWord es hstd hsz).m) (l : Fin h) :
    (tableauOfElemWord es hstd hsz).z s l =
      if hl : l.1 < (es[s.1]).sz then
        ((ArcBVar.b ((es[s.1]).v ⟨l.1, hl⟩) l ((es[s.1]).l ⟨l.1, hl⟩) :
          ArcBVar p q h) : ArcBEntry p q h)
      else ⊤ := rfl

/-- The map $T \colon \mathcal{SM}(\mathcal{E}_h) \to \mathcal{T}$ (`tableauOfElemWord`) is
injective. -/
theorem tableauOfElemWord_injective {p q h : ℕ}
    {es₁ es₂ : List (ArcElemSeq p q)} {hstd₁ : IsStandardElemWord es₁}
    {hstd₂ : IsStandardElemWord es₂} {hsz₁ : ∀ E ∈ es₁, E.sz ≤ h}
    {hsz₂ : ∀ E ∈ es₂, E.sz ≤ h}
    (heq : tableauOfElemWord es₁ hstd₁ hsz₁ = tableauOfElemWord es₂ hstd₂ hsz₂) :
    es₁ = es₂ := by
  have hlen : es₁.length = es₂.length := congr_arg DoubleTableau.m heq
  refine List.ext_getElem hlen fun s hs₁ hs₂ ↦ ?_
  have hy_eq : ∀ l : Fin h,
      (if hl : l.1 < (es₁[s]).sz then
        ((ArcBVar.a ((es₁[s]).u ⟨l.1, hl⟩) l ((es₁[s]).k ⟨l.1, hl⟩) :
          ArcBVar p q h) : ArcBEntry p q h)
      else ⊤) =
      (if hl : l.1 < (es₂[s]).sz then
        ((ArcBVar.a ((es₂[s]).u ⟨l.1, hl⟩) l ((es₂[s]).k ⟨l.1, hl⟩) :
          ArcBVar p q h) : ArcBEntry p q h)
      else ⊤) := fun l ↦ by
    simpa only [tableauOfElemWord_y] using DoubleTableau.y_congr heq (s₁ := ⟨s, hs₁⟩)
      (s₂ := ⟨s, hs₂⟩) rfl l
  have hz_eq : ∀ l : Fin h,
      (if hl : l.1 < (es₁[s]).sz then
        ((ArcBVar.b ((es₁[s]).v ⟨l.1, hl⟩) l ((es₁[s]).l ⟨l.1, hl⟩) :
          ArcBVar p q h) : ArcBEntry p q h)
      else ⊤) =
      (if hl : l.1 < (es₂[s]).sz then
        ((ArcBVar.b ((es₂[s]).v ⟨l.1, hl⟩) l ((es₂[s]).l ⟨l.1, hl⟩) :
          ArcBVar p q h) : ArcBEntry p q h)
      else ⊤) := fun l ↦ by
    simpa only [tableauOfElemWord_z] using DoubleTableau.z_congr heq (s₁ := ⟨s, hs₁⟩)
      (s₂ := ⟨s, hs₂⟩) rfl l
  have hle₁ : (es₁[s]).sz ≤ h := hsz₁ _ (List.getElem_mem hs₁)
  have hle₂ : (es₂[s]).sz ≤ h := hsz₂ _ (List.getElem_mem hs₂)
  generalize es₁[s] = E₁ at hle₁ hy_eq hz_eq ⊢
  generalize es₂[s] = E₂ at hle₂ hy_eq hz_eq ⊢
  have hsz_eq : E₁.sz = E₂.sz := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hl := hy_eq ⟨E₁.sz, lt_of_lt_of_le hlt hle₂⟩
      simp only [lt_irrefl, ↓reduceDIte, hlt] at hl
      exact WithTop.coe_ne_top hl.symm
    · have hl := hy_eq ⟨E₂.sz, lt_of_lt_of_le hgt hle₁⟩
      simp only [lt_irrefl, ↓reduceDIte, hgt] at hl
      exact WithTop.coe_ne_top hl
  rcases E₁ with ⟨sz₁, _, u₁, k₁, v₁, l₁⟩
  rcases E₂ with ⟨sz₂, _, u₂, k₂, v₂, l₂⟩
  dsimp only at hsz_eq hle₁ hy_eq hz_eq; subst hsz_eq
  have hy_i : ∀ i : Fin sz₁,
      (ArcBVar.a (u₁ i) ⟨i.1, lt_of_lt_of_le i.2 hle₁⟩ (k₁ i) : ArcBVar p q h) =
        ArcBVar.a (u₂ i) ⟨i.1, lt_of_lt_of_le i.2 hle₁⟩ (k₂ i) := fun i ↦ by
    simpa [i.2] using hy_eq ⟨i.1, lt_of_lt_of_le i.2 hle₁⟩
  have hz_i : ∀ i : Fin sz₁,
      (ArcBVar.b (v₁ i) ⟨i.1, lt_of_lt_of_le i.2 hle₁⟩ (l₁ i) : ArcBVar p q h) =
        ArcBVar.b (v₂ i) ⟨i.1, lt_of_lt_of_le i.2 hle₁⟩ (l₂ i) := fun i ↦ by
    simpa [i.2] using hz_eq ⟨i.1, lt_of_lt_of_le i.2 hle₁⟩
  have hu : u₁ = u₂ := Function.Embedding.ext fun i ↦ by injection hy_i i
  have hk : k₁ = k₂ := funext fun i ↦ by injection hy_i i
  have hv : v₁ = v₂ := Function.Embedding.ext fun i ↦ by injection hz_i i
  have hl : l₁ = l₂ := funext fun i ↦ by injection hz_i i
  subst hu; subst hk; subst hv; subst hl; rfl

private lemma list_lex_lt_of_diff_defs {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α} (i : ℕ) (hi₁ : i < l₁.length) (hi₂ : i < l₂.length),
      (∀ j (hj : j < i), l₁[j]'(lt_trans hj hi₁) = l₂[j]'(lt_trans hj hi₂)) →
      l₁[i]'hi₁ < l₂[i]'hi₂ → l₁ < l₂
  | _ :: _, _ :: _, 0, _, _, _, hlt => List.Lex.rel hlt
  | x :: xs, y :: ys, i + 1, hi₁, hi₂, hpref, hlt => by
    have hxy : x = y := hpref 0 (Nat.succ_pos _); subst hxy
    exact List.Lex.cons (list_lex_lt_of_diff_defs i (Nat.lt_of_succ_lt_succ hi₁)
      (Nat.lt_of_succ_lt_succ hi₂) (fun j hj ↦ hpref (j + 1) (Nat.succ_lt_succ hj)) hlt)

private lemma list_first_diff_defs {α : Type*} :
    ∀ {l₁ l₂ : List α}, l₁.length = l₂.length → l₁ ≠ l₂ →
      ∃ i : ℕ, ∃ hi₁ : i < l₁.length, ∃ hi₂ : i < l₂.length,
        (∀ j (hj : j < i), l₁[j]'(lt_trans hj hi₁) = l₂[j]'(lt_trans hj hi₂)) ∧
        l₁[i]'hi₁ ≠ l₂[i]'hi₂
  | [], [], _, hne => absurd rfl hne
  | x :: xs, y :: ys, hlen, hne => by
    by_cases hxy : x = y
    · subst hxy
      rcases list_first_diff_defs (by simpa using hlen) (fun h ↦ hne (congr_arg (x :: ·) h)) with
        ⟨i, hi₁, hi₂, hpref, hdiff⟩
      exact ⟨i + 1, Nat.succ_lt_succ hi₁, Nat.succ_lt_succ hi₂, fun j hj ↦ by
        cases j with | zero => rfl | succ j => exact hpref j (Nat.lt_of_succ_lt_succ hj), hdiff⟩
    · exact ⟨0, Nat.succ_pos _, Nat.succ_pos _, fun _ hj ↦ absurd hj (Nat.not_lt_zero _), hxy⟩

private lemma ofFn_dite_lt_reverse {α : Type*} {h n : ℕ} (hn : n ≤ h) (topVal : α)
    (f : Fin n → Fin h → α) :
    (List.ofFn fun l : Fin h ↦ if hl : l.1 < n then f ⟨l.1, hl⟩ l else topVal).reverse =
      List.replicate (h - n) topVal ++
        (List.ofFn fun i : Fin n ↦ f i ⟨i.1, lt_of_lt_of_le i.2 hn⟩).reverse := by
  refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ ↦ ?_
  rw [List.getElem_reverse]; simp only [List.length_ofFn, List.getElem_ofFn]
  by_cases ht : t < h - n
  · rw [List.getElem_append_left (by simpa using ht), List.getElem_replicate]
    have hn' : ¬ (h - 1 - t < n) := by omega
    simp [hn']
  · rw [List.getElem_append_right (by simpa using not_lt.mp ht), List.getElem_reverse]
    have hy : h - 1 - t < n := by simp at ht₁; omega
    simp only [hy, ↓reduceDIte, List.length_replicate, List.length_ofFn, List.getElem_ofFn]
    have hidx : (⟨h - 1 - t, hy⟩ : Fin n) = ⟨n - 1 - (t - (h - n)), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hl : (⟨h - 1 - t, by simp at ht₁; omega⟩ : Fin h) =
        ⟨n - 1 - (t - (h - n)), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hl]

private lemma singleRowTableau_word_eq {p q h : ℕ} (E : ArcElemSeq p q) (hsz : E.sz ≤ h) :
    (singleRowTableau (q := q) E hsz).word =
      (List.replicate (h - E.sz) (⊤ : ArcBEntry p q h) ++
        (List.ofFn fun i : Fin E.sz ↦
          ((ArcBVar.a (E.u i) ⟨i.1, lt_of_lt_of_le i.2 hsz⟩ (E.k i) :
            ArcBVar p q h) : ArcBEntry p q h)).reverse) ++
      (List.replicate (h - E.sz) (⊤ : ArcBEntry p q h) ++
        (List.ofFn fun i : Fin E.sz ↦
          ((ArcBVar.b (E.v i) ⟨i.1, lt_of_lt_of_le i.2 hsz⟩ (E.l i) :
            ArcBVar p q h) : ArcBEntry p q h)).reverse) := by
  let s0 : Fin (singleRowTableau (q := q) E hsz).m := ⟨0, Nat.one_pos⟩
  change ((singleRowTableau (q := q) E hsz).rowWord s0 ++ []) = _
  rw [List.append_nil, DoubleTableau.rowWord]
  exact congr_arg₂ (· ++ ·)
    (ofFn_dite_lt_reverse hsz (⊤ : ArcBEntry p q h) fun i l ↦
      ((ArcBVar.a (E.u i) l (E.k i) : ArcBVar p q h) : ArcBEntry p q h))
    (ofFn_dite_lt_reverse hsz (⊤ : ArcBEntry p q h) fun i l ↦
      ((ArcBVar.b (E.v i) l (E.l i) : ArcBVar p q h) : ArcBEntry p q h))

private lemma list_append_lex_lt_iff_defs {α : Type*} [LinearOrder α] :
    ∀ {a₁ a₂ : List α} (b₁ b₂ : List α), a₁.length = a₂.length →
      (a₁ ++ b₁ < a₂ ++ b₂ ↔ a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ < b₂))
  | [], [], b₁, b₂, _ => by simp
  | x :: xs, y :: ys, b₁, b₂, hlen => by
    change List.Lex (· < ·) (x :: (xs ++ b₁)) (y :: (ys ++ b₂)) ↔
      List.Lex (· < ·) (x :: xs) (y :: ys) ∨ (x :: xs = y :: ys ∧ b₁ < b₂)
    constructor
    · intro h; cases h with
      | rel hxy => exact Or.inl (List.Lex.rel hxy)
      | cons htail =>
        rcases (list_append_lex_lt_iff_defs b₁ b₂ (by simpa using hlen)).mp htail with
          hxs | ⟨rfl, hb⟩
        · exact Or.inl (List.Lex.cons hxs)
        · exact Or.inr ⟨rfl, hb⟩
    · rintro (h | ⟨heq, hb⟩)
      · cases h with
        | rel hxy => exact List.Lex.rel hxy
        | cons hxs =>
          exact List.Lex.cons ((list_append_lex_lt_iff_defs b₁ b₂
            (by simpa using hlen)).mpr (Or.inl hxs))
      · injection heq with hxy hxs; subst hxy; subst hxs
        exact List.Lex.cons ((list_append_lex_lt_iff_defs b₁ b₂ rfl).mpr (Or.inr ⟨rfl, hb⟩))

private lemma list_ofFn_reverse_lt_of_lt {α β : Type*} [LinearOrder α] [LinearOrder β] {n : ℕ}
    {f₁ f₂ : Fin n → α} {g₁ g₂ : Fin n → β}
    (heq : ∀ i, f₁ i = f₂ i → g₁ i = g₂ i) (hlt : ∀ i, f₁ i < f₂ i → g₁ i < g₂ i)
    (h : (List.ofFn f₁).reverse < (List.ofFn f₂).reverse) :
    (List.ofFn g₁).reverse < (List.ofFn g₂).reverse := by
  rcases list_first_diff_defs (by simp) (ne_of_lt h) with ⟨idx, hi₁, hi₂, hpref, hdiff⟩
  have hlt_idx : (List.ofFn f₁).reverse[idx]'hi₁ < (List.ofFn f₂).reverse[idx]'hi₂ := by
    by_contra hge
    exact absurd h (not_lt_of_gt (list_lex_lt_of_diff_defs idx hi₂ hi₁
      (fun j hj ↦ (hpref j hj).symm) (lt_of_le_of_ne (not_lt.mp hge) hdiff.symm)))
  have hidx_n : idx < n := by simpa using hi₁
  refine list_lex_lt_of_diff_defs idx (by simp [hidx_n]) (by simp [hidx_n]) (fun j hj ↦ ?_) ?_
  · have hj_eq := hpref j hj
    rw [List.getElem_reverse, List.getElem_reverse] at hj_eq ⊢
    simp only [List.length_ofFn, List.getElem_ofFn] at hj_eq ⊢
    exact heq ⟨n - 1 - j, by omega⟩ hj_eq
  · rw [List.getElem_reverse, List.getElem_reverse] at hlt_idx ⊢
    simp only [List.length_ofFn, List.getElem_ofFn] at hlt_idx ⊢
    exact hlt ⟨n - 1 - idx, by omega⟩ hlt_idx

private lemma singleRowTableau_lt_of_sz_gt {p q h : ℕ} {E₁ E₂ : ArcElemSeq p q}
    (h₁ : E₁.sz ≤ h) (h₂ : E₂.sz ≤ h) (hsz : E₂.sz < E₁.sz) :
    singleRowTableau (q := q) E₁ h₁ < singleRowTableau E₂ h₂ := by
  rw [DoubleTableau.lt_iff_word_lt, singleRowTableau_word_eq, singleRowTableau_word_eq,
    list_append_lex_lt_iff_defs _ _ (by simp; omega)]
  left
  refine list_lex_lt_of_diff_defs (h - E₁.sz) (by simp; omega) (by simp; omega)
    (fun j hj ↦ ?_) ?_
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_replicate, List.getElem_replicate]
  · rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp; omega),
      List.getElem_replicate, List.getElem_reverse]
    simp only [List.length_replicate, Nat.sub_self, List.length_ofFn, List.getElem_ofFn]
    exact WithTop.coe_lt_top _

private lemma singleRowTableau_lt_of_word_lt {p q h : ℕ} {E₁ E₂ : ArcElemSeq p q}
    (h₁ : E₁.sz ≤ h) (h₂ : E₂.sz ≤ h) (hsz : E₂.sz = E₁.sz) (hw : E₁.word < E₂.word) :
    singleRowTableau (q := q) E₁ h₁ < singleRowTableau E₂ h₂ := by
  rcases E₁ with ⟨sz₁, hp₁, u₁, k₁, v₁, l₁⟩
  rcases E₂ with ⟨sz₂, hp₂, u₂, k₂, v₂, l₂⟩
  dsimp only at hsz h₁ h₂; subst hsz
  let A : ArcElemSeq p q := ⟨sz₂, hp₁, u₁, k₁, v₁, l₁⟩
  let B : ArcElemSeq p q := ⟨sz₂, hp₂, u₂, k₂, v₂, l₂⟩
  change A.word < B.word at hw
  rw [ArcElemSeq.word_def, ArcElemSeq.word_def,
    list_append_lex_lt_iff_defs _ _ (by simp [A, B])] at hw
  rw [DoubleTableau.lt_iff_word_lt, singleRowTableau_word_eq, singleRowTableau_word_eq,
    list_append_lex_lt_iff_defs _ _ (by simp)]
  have ha_eq : ∀ i : Fin sz₂, toLex (k₁ i, (u₁ i : ℕ)) = toLex (k₂ i, (u₂ i : ℕ)) →
      ((ArcBVar.a (u₁ i) ⟨i.1, lt_of_lt_of_le i.2 h₁⟩ (k₁ i) : ArcBVar p q h) :
        ArcBEntry p q h) =
      ((ArcBVar.a (u₂ i) ⟨i.1, lt_of_lt_of_le i.2 h₂⟩ (k₂ i) : ArcBVar p q h) :
        ArcBEntry p q h) := fun i heq ↦ by
    rcases Prod.mk.inj (congr_arg ofLex heq) with ⟨hk, hu⟩; rw [hk, Fin.ext hu]
  rcases hw with hleft | ⟨heq_left, hright⟩
  · left; rw [list_append_lex_lt_iff_defs _ _ (by simp)]
    exact Or.inr ⟨rfl, list_ofFn_reverse_lt_of_lt ha_eq (fun i hlt ↦ by
      rw [WithTop.coe_lt_coe, ArcBVar.a_lt_a_iff]
      simpa [Prod.Lex.toLex_lt_toLex] using hlt) hleft⟩
  · right; refine ⟨congr_arg (_ ++ ·) ?_, ?_⟩
    · refine List.reverse_injective (congr_arg List.reverse heq_left |> fun hrev ↦ ?_)
      rw [List.reverse_reverse, List.reverse_reverse] at hrev
      refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
      have hi : i < sz₂ := by simpa using hi₁
      have heqi := congr_arg (fun L : List (ℕ ×ₗ ℕ) ↦ L[i]?) hrev
      simp only [A, B, List.getElem?_ofFn, hi, ↓reduceDIte, Option.some.injEq] at heqi
      simpa using ha_eq ⟨i, hi⟩ heqi
    · rw [list_append_lex_lt_iff_defs _ _ (by simp)]
      exact Or.inr ⟨rfl, list_ofFn_reverse_lt_of_lt
        (fun i heq ↦ by
          rcases Prod.mk.inj (congr_arg ofLex heq) with ⟨hl, hv⟩; rw [hl, Fin.ext hv])
        (fun i hlt ↦ by
          rw [WithTop.coe_lt_coe, ArcBVar.b_lt_b_iff]
          simpa [Prod.Lex.toLex_lt_toLex] using hlt) hright⟩

/-- On element sequences of equal weight, `singleRowTableau` strictly preserves and reflects the
linear order $\prec$. -/
theorem singleRowTableau_lt_iff_of_wt_eq {p q h : ℕ} {E₁ E₂ : ArcElemSeq p q}
    (h₁ : E₁.sz ≤ h) (h₂ : E₂.sz ≤ h) (hwt : E₁.wt = E₂.wt) :
    singleRowTableau (q := q) E₁ h₁ < singleRowTableau E₂ h₂ ↔ E₁ < E₂ := by
  have hmono : ∀ {A B : ArcElemSeq p q} (ha : A.sz ≤ h) (hb : B.sz ≤ h),
      A.wt = B.wt → A < B → singleRowTableau (q := q) A ha < singleRowTableau B hb := by
    intro A B ha hb hab hlt
    rcases (ArcElemSeq.lt_iff A B).mp hlt with hsz | ⟨_, hwt_lt⟩ | ⟨hsz, _, hw⟩
    · exact singleRowTableau_lt_of_sz_gt ha hb hsz
    · exact absurd hab hwt_lt.ne
    · exact singleRowTableau_lt_of_word_lt ha hb hsz hw
  constructor
  · intro hlt
    rcases lt_trichotomy E₁ E₂ with h | rfl | h
    · exact h
    · exact absurd hlt (lt_irrefl _)
    · exact absurd (hmono h₂ h₁ hwt.symm h) (not_lt_of_gt hlt)
  · exact hmono h₁ h₂ hwt

theorem singleRowTableau_le_iff_of_wt_eq {p q h : ℕ} {E₁ E₂ : ArcElemSeq p q}
    (h₁ : E₁.sz ≤ h) (h₂ : E₂.sz ≤ h) (hwt : E₁.wt = E₂.wt) :
    singleRowTableau (q := q) E₁ h₁ ≤ singleRowTableau E₂ h₂ ↔ E₁ ≤ E₂ := by
  rw [← not_lt, ← not_lt, singleRowTableau_lt_iff_of_wt_eq h₂ h₁ hwt.symm]

private lemma k_last_eq_wt_of_singleton_std {p q : ℕ} {E : ArcElemSeq p q}
    (hs : IsStandardElemWord [E]) (hlast : E.sz - 1 < E.sz) :
    E.k ⟨E.sz - 1, hlast⟩ = E.wt := by
  have hmax : E = maxElemOfMinor E.norm := hs.2.1 (by simp)
  have h1 : ∀ {X Y : ArcElemSeq p q} (heq : X = Y) (hx : X.sz - 1 < X.sz)
      (hy : Y.sz - 1 < Y.sz), X.k ⟨X.sz - 1, hx⟩ = Y.k ⟨Y.sz - 1, hy⟩ := by
    rintro X _ rfl _ _; rfl
  rw [h1 hmax hlast (Nat.sub_lt E.norm.sz_pos Nat.one_pos)]
  change (if E.norm.sz - 1 = E.norm.sz - 1 then E.norm.wt else 0) = E.wt
  simp

/-- On single-factor standard words in $\mathcal{SM}(\mathcal{E}_h)$, $T(E_1) \prec T(E_2)$ holds
if and only if $E_1 \prec E_2$. -/
theorem tableauOfElemWord_singleton_lt_iff {p q h : ℕ} {E₁ E₂ : ArcElemSeq p q}
    (hs₁ : IsStandardElemWord [E₁]) (hs₂ : IsStandardElemWord [E₂])
    (hsz₁ : ∀ E ∈ [E₁], E.sz ≤ h) (hsz₂ : ∀ E ∈ [E₂], E.sz ≤ h) :
    tableauOfElemWord [E₁] hs₁ hsz₁ < tableauOfElemWord [E₂] hs₂ hsz₂ ↔ E₁ < E₂ := by
  have h₁ : E₁.sz ≤ h := hsz₁ E₁ (by simp)
  have h₂ : E₂.sz ≤ h := hsz₂ E₂ (by simp)
  have heq₁ : tableauOfElemWord [E₁] hs₁ hsz₁ = singleRowTableau E₁ h₁ :=
    DoubleTableau.eq_of_m_y_z_eq rfl
      (fun ⟨s₁, hs₁'⟩ _ _ _ ↦ by have hs : s₁ = 0 := Nat.lt_one_iff.mp hs₁'; subst hs; rfl)
      (fun ⟨s₁, hs₁'⟩ _ _ _ ↦ by have hs : s₁ = 0 := Nat.lt_one_iff.mp hs₁'; subst hs; rfl)
  have heq₂ : tableauOfElemWord [E₂] hs₂ hsz₂ = singleRowTableau E₂ h₂ :=
    DoubleTableau.eq_of_m_y_z_eq rfl
      (fun ⟨s₁, hs₁'⟩ _ _ _ ↦ by have hs : s₁ = 0 := Nat.lt_one_iff.mp hs₁'; subst hs; rfl)
      (fun ⟨s₁, hs₁'⟩ _ _ _ ↦ by have hs : s₁ = 0 := Nat.lt_one_iff.mp hs₁'; subst hs; rfl)
  rw [heq₁, heq₂]
  have hmono : ∀ {A B : ArcElemSeq p q} (hsa : IsStandardElemWord [A])
      (hsb : IsStandardElemWord [B]) (ha : A.sz ≤ h) (hb : B.sz ≤ h),
      A < B → singleRowTableau (q := q) A ha < singleRowTableau B hb := by
    intro A B hsa hsb ha hb hlt
    rcases (ArcElemSeq.lt_iff A B).mp hlt with hsz | ⟨hsz, hwt_lt⟩ | ⟨hsz, _, hw⟩
    · exact singleRowTableau_lt_of_sz_gt ha hb hsz
    · rw [DoubleTableau.lt_iff_word_lt, singleRowTableau_word_eq, singleRowTableau_word_eq,
        list_append_lex_lt_iff_defs _ _ (by simp; omega)]
      left; rw [list_append_lex_lt_iff_defs _ _ (by simp [hsz])]
      right; refine ⟨by simp [hsz], ?_⟩
      refine list_lex_lt_of_diff_defs 0
        (by simp only [List.length_reverse, List.length_ofFn]; exact A.sz_pos)
        (by simp only [List.length_reverse, List.length_ofFn]; exact B.sz_pos)
        (fun _ hj ↦ absurd hj (Nat.not_lt_zero _)) ?_
      rw [List.getElem_reverse, List.getElem_reverse]
      simp only [List.length_ofFn, Nat.sub_zero, List.getElem_ofFn, WithTop.coe_lt_coe,
        ArcBVar.a_lt_a_iff]
      left
      rw [k_last_eq_wt_of_singleton_std hsa _, k_last_eq_wt_of_singleton_std hsb _]
      exact hwt_lt
    · exact singleRowTableau_lt_of_word_lt ha hb hsz hw
  constructor
  · intro hlt
    rcases lt_trichotomy E₁ E₂ with h | rfl | h
    · exact h
    · exact absurd hlt (lt_irrefl _)
    · exact absurd (hmono hs₂ hs₁ h₂ h₁ h) (not_lt_of_gt hlt)
  · exact hmono hs₁ hs₂ h₁ h₂

end Papers.arxiv_2108_06864
