module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadiusz Bochniak, Leszek Hadasz,
   Piotr Korcyl, Błażej Ruba, "Dynamics of a lattice 2-group gauge theory model",
   arXiv:2105.05671 (v2), https://arxiv.org/abs/2105.05671, DOI: 10.1007/JHEP09(2021)068.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2105_05671.Defs

/-!
# Nonlocal Order Parameters, Topological Charges, and 1-Form Symmetries

This module formalizes the loop order-parameter and $1$-form symmetry theory of Section 2.2
(`\label{order}`, `main.tex:144-198`) of `arXiv:2105.05671v2`:
Polyakov loops $p_\mu(x)$, topological charges $Q_\mu = p_\mu(x)^2$, the electric $1$-form
symmetry, the
$Q_\mu$-reversing transformation, and the transverse-volume averaged
Polyakov loop $P_\mu$ together with its squared expansion and
plaquette-only dependence (`main.tex:257`). Polyakov surfaces and $2$-form symmetry
(`main.tex:200-226`) are formalized in `Papers.arxiv_2105_05671.PolyakovSurface`.

## Main declarations

- `polyakovSum`, `polyakovLoop`, `topologicalChargeAt`, `topologicalCharge`: Polyakov loop and
  position-independent $\mathbb{Z}_2$ topological charge $Q_\mu \in \{1, -1\}$.
- `electricOneFormSym`, `chargeReversingMap`: electric $1$-form symmetry $\mathbb{Z}_2^{(1)}$ and
  $Q_\mu$-reversing transformation of $S_1$.
- `TransverseHyperplane`, `polyakovLoopAvg`: transverse volume
  $V_\perp = \prod_{\nu \neq \mu} L_\nu$ and order parameter $P_\mu$, with squared expansion and
  plaquette-only invariance.

## Source correspondence

- `main.tex:146-157`, `\label{eq:topological charge}`:
  `polyakovLoop`, `polyakovLoop_eq_I_pow`, `I_pow_zmod4_add`, `polyakovLoop_mem_fourthRoots`,
  `polyakovLoop_eq_of_plaquette_eq_zero`, `topologicalChargeAt_eq_of_isFakeFlatLink`,
  `topologicalCharge`, `card_topologicalSector_types`.
- `main.tex:158-177`, `\label{eq:Q_trans}`:
  `electricOneFormSym`, `polyakovLoop_electricOneFormSym_self`, `totalAction_electricOneFormSym`,
  `chargeReversingMap`, `plaquetteAction_chargeReversingLink`,
  `topologicalCharge_chargeReversingLink_self`, `exists_cubeAction_chargeReversingMap_ne`.
- `main.tex:180-198`, `257`, `\label{eq:pmu_avg}`: `polyakovLoopAvg`,
  `polyakovLoopAvg_sq_eq_sum`, `polyakovLoopAvg_eq_of_plaquette_eq`.

## Formalization Notes

None in Section 2.2.
-/

@[expose] public section

namespace Papers.arxiv_2105_05671

/-! ### 1. Coordinate Line and Torus Shift Utilities -/

/-- Replacing the $\mu$-th coordinate of a lattice site $x$ by $c \in \mathbb{Z}_{L_\mu}$. -/
def withCoord {D : ℕ} {L : Fin D → ℕ} (x : TorusSite D L) (μ : Fin D) (c : ZMod (L μ)) :
    TorusSite D L :=
  Function.update x μ c

theorem withCoord_def {D : ℕ} {L : Fin D → ℕ} (x : TorusSite D L) (μ : Fin D) (c : ZMod (L μ)) :
    withCoord x μ c = Function.update x μ c := rfl

@[simp]
theorem withCoord_same {D : ℕ} {L : Fin D → ℕ} (x : TorusSite D L) (μ : Fin D)
    (c : ZMod (L μ)) : withCoord x μ c μ = c := by
  simp [withCoord]

@[simp]
theorem withCoord_ne {D : ℕ} {L : Fin D → ℕ} (x : TorusSite D L) {μ ν : Fin D}
    (c : ZMod (L μ)) (h : ν ≠ μ) : withCoord x μ c ν = x ν := by
  simp [withCoord, h]

@[simp]
theorem withCoord_self {D : ℕ} {L : Fin D → ℕ} (x : TorusSite D L) (μ : Fin D) :
    withCoord x μ (x μ) = x := by
  simp [withCoord]

theorem shift_unitVec_eq_withCoord {D : ℕ} {L : Fin D → ℕ} (x : TorusSite D L) (μ : Fin D)
    (j : ℕ) : x + j • unitVec L μ = withCoord x μ (x μ + (j : ZMod (L μ))) := by
  funext ν
  by_cases h : ν = μ
  · subst h
    simp [withCoord, unitVec_def]
  · simp [withCoord, unitVec_def, h]

theorem withCoord_add_unitVec_same {D : ℕ} {L : Fin D → ℕ} (x : TorusSite D L) (μ : Fin D)
    (c : ZMod (L μ)) : withCoord x μ c + unitVec L μ = withCoord x μ (c + 1) := by
  funext ν
  by_cases h : ν = μ
  · subst h
    simp [withCoord, unitVec_def]
  · simp [withCoord, unitVec_def, h]

theorem withCoord_add_unitVec_ne {D : ℕ} {L : Fin D → ℕ} (x : TorusSite D L) {μ ν : Fin D}
    (h : μ ≠ ν) (c : ZMod (L μ)) :
    withCoord x μ c + unitVec L ν = withCoord (x + unitVec L ν) μ c := by
  funext ρ
  by_cases hρ : ρ = μ
  · subst hρ
    simp [withCoord, unitVec_def, h]
  · simp [withCoord, hρ]

/-- Equivalence between `Fin n` and `ZMod n` for `NeZero n`. -/
def finEquivZMod (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun j := (j.val : ZMod n)
  invFun c := ⟨c.val, ZMod.val_lt c⟩
  left_inv j := by
    ext
    exact ZMod.val_cast_of_lt j.isLt
  right_inv c := ZMod.natCast_zmod_val c

/-- Decomposition of any site $x \in \mathrm{TorusSite}\,D\,L$ into basis shifts from $0$. -/
theorem torusSite_eq_sum_unitVec {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (x : TorusSite D L) :
    (∑ μ : Fin D, (x μ).val • unitVec L μ) = x := by
  funext ρ
  simp only [Finset.sum_apply, Pi.smul_apply]
  have hsum : (∑ μ : Fin D, (x μ).val • unitVec L μ ρ) =
      ∑ μ : Fin D, if ρ = μ then ((x μ).val : ZMod (L ρ)) else 0 := by
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    by_cases h : ρ = μ
    · subst h
      simp
    · simp [h]
  rw [hsum, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  exact ZMod.natCast_zmod_val (x ρ)

/-- A function on the periodic torus invariant under every unit lattice shift is constant. -/
theorem torusSite_eq_of_unitVec_invariant {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    {α : Type*} (f : TorusSite D L → α)
    (hstep : ∀ (ν : Fin D) (z : TorusSite D L), f (z + unitVec L ν) = f z)
    (x y : TorusSite D L) : f x = f y := by
  have hn : ∀ (k : ℕ) (ν : Fin D) (z : TorusSite D L), f (z + k • unitVec L ν) = f z := by
    intro k ν z
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul, ← add_assoc, hstep ν (z + k • unitVec L ν), ih]
  have hfin : ∀ (s : Finset (Fin D)) (z : TorusSite D L),
      f (∑ ν ∈ s, (z ν).val • unitVec L ν) = f 0 := by
    intro s z
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, add_comm, hn (z a).val a, ih]
  calc
    f x = f (∑ ν : Fin D, (x ν).val • unitVec L ν) := by rw [torusSite_eq_sum_unitVec]
    _ = f 0 := hfin Finset.univ x
    _ = f (∑ ν : Fin D, (y ν).val • unitVec L ν) := (hfin Finset.univ y).symm
    _ = f y := by rw [torusSite_eq_sum_unitVec]

/-! ### 2. Polyakov Loop and Topological Charge -/

/-- $\mathbb{Z}_4$-valued holonomy sum $\sum_{j=0}^{L_\mu - 1} m_\mu(x + j\widehat{\mu})$ around
direction $\mu$ (`main.tex:149`). -/
def polyakovSum {D : ℕ} {L : Fin D → ℕ} (m : LinkField D L) (μ : Fin D) (x : TorusSite D L) :
    ZMod 4 :=
  ∑ j : Fin (L μ), m μ (x + (j : ℕ) • unitVec L μ)

theorem polyakovSum_def {D : ℕ} {L : Fin D → ℕ} (m : LinkField D L) (μ : Fin D)
    (x : TorusSite D L) :
    polyakovSum m μ x = ∑ j : Fin (L μ), m μ (x + (j : ℕ) • unitVec L μ) := rfl

/-- Polyakov loop $p_\mu(x) = \exp\bigl(\frac{\mathrm{i}\pi}{2} \sum_{j=0}^{L_\mu - 1}
m_\mu(x + j\widehat{\mu})\bigr)$ (`main.tex:149`). -/
noncomputable def polyakovLoop {D : ℕ} {L : Fin D → ℕ} (m : LinkField D L) (μ : Fin D)
    (x : TorusSite D L) : ℂ :=
  Complex.exp ((Complex.I * Real.pi / 2) *
    ∑ j : Fin (L μ), ((m μ (x + (j : ℕ) • unitVec L μ)).val : ℂ))

/-- Reindexing `polyakovSum` over all coordinates $c \in \mathbb{Z}_{L_\mu}$ along the line. -/
theorem polyakovSum_eq_sum_withCoord {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (m : LinkField D L) (μ : Fin D) (x : TorusSite D L) :
    polyakovSum m μ x = ∑ c : ZMod (L μ), m μ (withCoord x μ c) := by
  unfold polyakovSum
  have h1 : (∑ j : Fin (L μ), m μ (x + (j : ℕ) • unitVec L μ)) =
      ∑ c : ZMod (L μ), m μ (withCoord x μ (x μ + c)) := by
    refine Fintype.sum_equiv (finEquivZMod (L μ)) _ _ fun j ↦ ?_
    rw [shift_unitVec_eq_withCoord]
    rfl
  rw [h1]
  exact Fintype.sum_equiv (Equiv.addLeft (x μ)) _ _ fun c ↦ rfl

private lemma cexp_half_pi_I : Complex.exp (Complex.I * Real.pi / 2) = Complex.I := by
  have h : Complex.I * Real.pi / 2 = (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_mul_I]
  norm_cast
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma I_pow_mod_four (n : ℕ) : Complex.I ^ n = Complex.I ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

private lemma zmod4_val_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    (∑ i ∈ s, f i).val = (∑ i ∈ s, (f i).val) % 4 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ZMod.val_add, ih, Nat.add_mod_mod]

/-- Homomorphism property $\mathrm{i}^{a + b} = \mathrm{i}^a \mathrm{i}^b$ for `ZMod 4`
exponents. -/
theorem I_pow_zmod4_add (a b : ZMod 4) :
    Complex.I ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
  rw [ZMod.val_add, ← I_pow_mod_four, pow_add]

/-- Algebraic evaluation $p_\mu(x) = \mathrm{i}^{\mathrm{polyakovSum}(m, \mu, x)}$. -/
theorem polyakovLoop_eq_I_pow {D : ℕ} {L : Fin D → ℕ} (m : LinkField D L) (μ : Fin D)
    (x : TorusSite D L) :
    polyakovLoop m μ x = Complex.I ^ (polyakovSum m μ x).val := by
  unfold polyakovLoop polyakovSum
  set N : ℕ := ∑ j : Fin (L μ), (m μ (x + (j : ℕ) • unitVec L μ)).val
  have hcast : (∑ j : Fin (L μ), ((m μ (x + (j : ℕ) • unitVec L μ)).val : ℂ)) = (N : ℂ) := by
    simp [N]
  rw [hcast]
  have hexp : (Complex.I * Real.pi / 2) * (N : ℂ) = (N : ℕ) * (Complex.I * Real.pi / 2) := by
    ring
  rw [hexp, Complex.exp_nat_mul, cexp_half_pi_I, I_pow_mod_four]
  congr 1
  symm
  exact zmod4_val_sum Finset.univ (fun j : Fin (L μ) ↦ m μ (x + (j : ℕ) • unitVec L μ))

/-- The Polyakov loop takes values in $\{1, -1, \mathrm{i}, -\mathrm{i}\}$ (`main.tex:151`). -/
theorem polyakovLoop_mem_fourthRoots {D : ℕ} {L : Fin D → ℕ} (m : LinkField D L) (μ : Fin D)
    (x : TorusSite D L) :
    polyakovLoop m μ x = 1 ∨ polyakovLoop m μ x = -1 ∨
      polyakovLoop m μ x = Complex.I ∨ polyakovLoop m μ x = -Complex.I := by
  rw [polyakovLoop_eq_I_pow]
  have hlt : (polyakovSum m μ x).val < 4 := ZMod.val_lt _
  have hcases : (polyakovSum m μ x).val = 0 ∨ (polyakovSum m μ x).val = 1 ∨
      (polyakovSum m μ x).val = 2 ∨ (polyakovSum m μ x).val = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · left
    rw [h0]
    simp
  · right
    right
    left
    rw [h1]
    simp
  · right
    left
    rw [h2, Complex.I_sq]
  · right
    right
    right
    rw [h3, Complex.I_pow_three]

@[simp]
theorem norm_polyakovLoop {D : ℕ} {L : Fin D → ℕ} (m : LinkField D L) (μ : Fin D)
    (x : TorusSite D L) : ‖polyakovLoop m μ x‖ = 1 := by
  rw [polyakovLoop_eq_I_pow, norm_pow, Complex.norm_I, one_pow]

theorem star_polyakovLoop_eq_inv {D : ℕ} {L : Fin D → ℕ} (m : LinkField D L) (μ : Fin D)
    (x : TorusSite D L) : star (polyakovLoop m μ x) = (polyakovLoop m μ x)⁻¹ := by
  rcases polyakovLoop_mem_fourthRoots m μ x with h | h | h | h
  · rw [h]; simp
  · rw [h]; simp
  · rw [h]; simp
  · rw [h]; simp

/-- Gauge invariance of `polyakovSum` under site gauge transformations. -/
@[simp]
theorem polyakovSum_siteGaugeLink {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (ξ : TorusSite D L → ZMod 4) (m : LinkField D L) (μ : Fin D) (x : TorusSite D L) :
    polyakovSum (siteGaugeLink ξ m) μ x = polyakovSum m μ x := by
  rw [polyakovSum_eq_sum_withCoord, polyakovSum_eq_sum_withCoord]
  have h1 : (∑ c : ZMod (L μ), siteGaugeLink ξ m μ (withCoord x μ c)) =
      (∑ c : ZMod (L μ), m μ (withCoord x μ c)) +
        ((∑ c : ZMod (L μ), ξ (withCoord x μ (c + 1))) -
          ∑ c : ZMod (L μ), ξ (withCoord x μ c)) := by
    simp only [siteGaugeLink_def, withCoord_add_unitVec_same, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    ring
  rw [h1]
  have hshift : (∑ c : ZMod (L μ), ξ (withCoord x μ (c + 1))) =
      ∑ c : ZMod (L μ), ξ (withCoord x μ c) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun c ↦ rfl
  rw [hshift, sub_self, add_zero]

/-- Gauge invariance of `polyakovLoop` under site gauge transformations (`main.tex:142`, `149`). -/
@[simp]
theorem polyakovLoop_siteGaugeLink {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (ξ : TorusSite D L → ZMod 4) (m : LinkField D L) (μ : Fin D) (x : TorusSite D L) :
    polyakovLoop (siteGaugeLink ξ m) μ x = polyakovLoop m μ x := by
  rw [polyakovLoop_eq_I_pow, polyakovLoop_eq_I_pow, polyakovSum_siteGaugeLink]

/-- `polyakovSum` is invariant under translation along its winding direction $\mu$. -/
@[simp]
theorem polyakovSum_add_unitVec_same {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (m : LinkField D L) (μ : Fin D) (x : TorusSite D L) :
    polyakovSum m μ (x + unitVec L μ) = polyakovSum m μ x := by
  rw [polyakovSum_eq_sum_withCoord, polyakovSum_eq_sum_withCoord]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h : withCoord (x + unitVec L μ) μ c = withCoord x μ c := by
    funext ρ
    by_cases hρ : ρ = μ
    · subst hρ; simp [withCoord]
    · simp [withCoord, hρ]
  rw [h]

/-- Difference of `polyakovSum` across a transverse step $\widehat{\nu}$ ($\mu < \nu$). -/
theorem polyakovSum_add_unitVec_of_lt {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (m : LinkField D L) {μ ν : Fin D} (hμν : μ < ν) (x : TorusSite D L) :
    polyakovSum m μ (x + unitVec L ν) - polyakovSum m μ x =
      -∑ c : ZMod (L μ), plaquette m ⟨(μ, ν), hμν⟩ (withCoord x μ c) := by
  rw [polyakovSum_eq_sum_withCoord, polyakovSum_eq_sum_withCoord]
  have htele : (∑ c : ZMod (L μ), m ν (withCoord x μ (c + 1))) =
      ∑ c : ZMod (L μ), m ν (withCoord x μ c) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun c ↦ rfl
  have hstep : ∀ c : ZMod (L μ),
      m μ (withCoord (x + unitVec L ν) μ c) - m μ (withCoord x μ c) =
        -plaquette m ⟨(μ, ν), hμν⟩ (withCoord x μ c) +
          (m ν (withCoord x μ (c + 1)) - m ν (withCoord x μ c)) := by
    intro c
    let p : OrientedPair D := ⟨(μ, ν), hμν⟩
    have hp1 : p.1.1 = μ := rfl
    have hp2 : p.1.2 = ν := rfl
    change m μ (withCoord (x + unitVec L ν) μ c) - m μ (withCoord x μ c) =
      -plaquette m p (withCoord x μ c) +
        (m ν (withCoord x μ (c + 1)) - m ν (withCoord x μ c))
    rw [← withCoord_add_unitVec_ne x (ne_of_lt hμν) c, plaquette_def, hp1, hp2,
      withCoord_add_unitVec_same]
    ring
  rw [← Finset.sum_sub_distrib]
  calc
    (∑ c : ZMod (L μ), (m μ (withCoord (x + unitVec L ν) μ c) - m μ (withCoord x μ c))) =
        (∑ c : ZMod (L μ), -plaquette m ⟨(μ, ν), hμν⟩ (withCoord x μ c)) +
          ((∑ c : ZMod (L μ), m ν (withCoord x μ (c + 1))) -
            ∑ c : ZMod (L μ), m ν (withCoord x μ c)) := by
      simp only [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = -∑ c : ZMod (L μ), plaquette m ⟨(μ, ν), hμν⟩ (withCoord x μ c) := by
      rw [htele, sub_self, add_zero, Finset.sum_neg_distrib]

/-- Difference of `polyakovSum` across a transverse step $\widehat{\nu}$ ($\nu < \mu$). -/
theorem polyakovSum_add_unitVec_of_gt {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (m : LinkField D L) {μ ν : Fin D} (hνμ : ν < μ) (x : TorusSite D L) :
    polyakovSum m μ (x + unitVec L ν) - polyakovSum m μ x =
      ∑ c : ZMod (L μ), plaquette m ⟨(ν, μ), hνμ⟩ (withCoord x μ c) := by
  rw [polyakovSum_eq_sum_withCoord, polyakovSum_eq_sum_withCoord]
  have htele : (∑ c : ZMod (L μ), m ν (withCoord x μ (c + 1))) =
      ∑ c : ZMod (L μ), m ν (withCoord x μ c) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun c ↦ rfl
  have hstep : ∀ c : ZMod (L μ),
      m μ (withCoord (x + unitVec L ν) μ c) - m μ (withCoord x μ c) =
        plaquette m ⟨(ν, μ), hνμ⟩ (withCoord x μ c) +
          (m ν (withCoord x μ (c + 1)) - m ν (withCoord x μ c)) := by
    intro c
    let p : OrientedPair D := ⟨(ν, μ), hνμ⟩
    have hp1 : p.1.1 = ν := rfl
    have hp2 : p.1.2 = μ := rfl
    change m μ (withCoord (x + unitVec L ν) μ c) - m μ (withCoord x μ c) =
      plaquette m p (withCoord x μ c) +
        (m ν (withCoord x μ (c + 1)) - m ν (withCoord x μ c))
    rw [← withCoord_add_unitVec_ne x (ne_of_gt hνμ) c, plaquette_def, hp1, hp2,
      withCoord_add_unitVec_same]
    ring
  rw [← Finset.sum_sub_distrib]
  calc
    (∑ c : ZMod (L μ), (m μ (withCoord (x + unitVec L ν) μ c) - m μ (withCoord x μ c))) =
        (∑ c : ZMod (L μ), plaquette m ⟨(ν, μ), hνμ⟩ (withCoord x μ c)) +
          ((∑ c : ZMod (L μ), m ν (withCoord x μ (c + 1))) -
            ∑ c : ZMod (L μ), m ν (withCoord x μ c)) := by
      simp only [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = ∑ c : ZMod (L μ), plaquette m ⟨(ν, μ), hνμ⟩ (withCoord x μ c) := by
      rw [htele, sub_self, add_zero]

/-- When all plaquettes $f_{\mu\nu}(x)$ vanish, $p_\mu(x)$ is independent of $x$
(`main.tex:151`). -/
theorem polyakovLoop_eq_of_plaquette_eq_zero {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    {m : LinkField D L} (hflat : ∀ (p : OrientedPair D) (z : TorusSite D L), plaquette m p z = 0)
    (μ : Fin D) (x y : TorusSite D L) :
    polyakovLoop m μ x = polyakovLoop m μ y := by
  rw [polyakovLoop_eq_I_pow, polyakovLoop_eq_I_pow]
  congr 2
  refine torusSite_eq_of_unitVec_invariant (polyakovSum m μ) (fun ν z ↦ ?_) x y
  rcases lt_trichotomy μ ν with hlt | rfl | hgt
  · have h := polyakovSum_add_unitVec_of_lt m hlt z
    have h0 : (∑ c : ZMod (L μ), plaquette m ⟨(μ, ν), hlt⟩ (withCoord z μ c)) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ hflat _ _
    rw [h0, neg_zero, sub_eq_zero] at h
    exact h
  · exact polyakovSum_add_unitVec_same m μ z
  · have h := polyakovSum_add_unitVec_of_gt m hgt z
    have h0 : (∑ c : ZMod (L μ), plaquette m ⟨(ν, μ), hgt⟩ (withCoord z μ c)) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ hflat _ _
    rw [h0, sub_eq_zero] at h
    exact h

/-- When all plaquettes are even (`IsFakeFlatLink`), $2 \cdot \mathrm{polyakovSum}(m, \mu, x)$ is
independent of $x$. -/
theorem two_mul_polyakovSum_eq_of_isFakeFlatLink {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    {m : LinkField D L} (hm : IsFakeFlatLink m) (μ : Fin D) (x y : TorusSite D L) :
    2 * polyakovSum m μ x = 2 * polyakovSum m μ y := by
  refine torusSite_eq_of_unitVec_invariant (fun z ↦ 2 * polyakovSum m μ z) (fun ν z ↦ ?_) x y
  rcases lt_trichotomy μ ν with hlt | rfl | hgt
  · have h := congrArg (2 * ·) (polyakovSum_add_unitVec_of_lt m hlt z)
    rw [mul_sub, mul_neg, Finset.mul_sum] at h
    have h0 : (∑ c : ZMod (L μ), 2 * plaquette m ⟨(μ, ν), hlt⟩ (withCoord z μ c)) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ hm _ _
    rw [h0, neg_zero, sub_eq_zero] at h
    exact h
  · rw [polyakovSum_add_unitVec_same]
  · have h := congrArg (2 * ·) (polyakovSum_add_unitVec_of_gt m hgt z)
    rw [mul_sub, Finset.mul_sum] at h
    have h0 : (∑ c : ZMod (L μ), 2 * plaquette m ⟨(ν, μ), hgt⟩ (withCoord z μ c)) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ hm _ _
    rw [h0, sub_eq_zero] at h
    exact h

/-- Pointwise topological charge expression $Q_\mu(x) = p_\mu(x)^2$ (`main.tex:154`). -/
noncomputable def topologicalChargeAt {D : ℕ} {L : Fin D → ℕ} (m : LinkField D L) (μ : Fin D)
    (x : TorusSite D L) : ℂ :=
  (polyakovLoop m μ x) ^ 2

theorem topologicalChargeAt_def {D : ℕ} {L : Fin D → ℕ} (m : LinkField D L) (μ : Fin D)
    (x : TorusSite D L) :
    topologicalChargeAt m μ x = (polyakovLoop m μ x) ^ 2 := rfl

private lemma I_pow_sq_eq_of_two_mul_eq {a b : ZMod 4} (h : 2 * a = 2 * b) :
    (Complex.I ^ a.val) ^ 2 = (Complex.I ^ b.val) ^ 2 := by
  have hab : 2 * (a - b) = 0 := by rw [mul_sub, h, sub_self]
  have heq : a = b + (a - b) := by ring
  rw [heq, I_pow_zmod4_add, mul_pow]
  rcases (two_mul_eq_zero_iff (a - b)).mp hab with h0 | h2
  · rw [h0]; simp
  · rw [h2]
    have hv : (2 : ZMod 4).val = 2 := rfl
    rw [hv, Complex.I_sq]
    norm_num

/-- Under fake flatness (`IsFakeFlatLink`), $Q_\mu = p_\mu(x)^2$ is independent of the site $x$
(`main.tex:155`). -/
theorem topologicalChargeAt_eq_of_isFakeFlatLink {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    {m : LinkField D L} (hm : IsFakeFlatLink m) (μ : Fin D) (x y : TorusSite D L) :
    topologicalChargeAt m μ x = topologicalChargeAt m μ y := by
  unfold topologicalChargeAt
  rw [polyakovLoop_eq_I_pow, polyakovLoop_eq_I_pow]
  exact I_pow_sq_eq_of_two_mul_eq (two_mul_polyakovSum_eq_of_isFakeFlatLink hm μ x y)

/-- Global topological charge $Q_\mu = p_\mu(0)^2 \in \{1, -1\}$ (`main.tex:153-156`). -/
noncomputable def topologicalCharge {D : ℕ} {L : Fin D → ℕ}
    (m : LinkField D L) (μ : Fin D) : ℂ :=
  topologicalChargeAt m μ 0

theorem topologicalCharge_def {D : ℕ} {L : Fin D → ℕ}
    (m : LinkField D L) (μ : Fin D) :
    topologicalCharge m μ = topologicalChargeAt m μ 0 := rfl

/-- Boolean topological sector label $s : \mathrm{Fin}\,D \to \mathrm{Bool}$ (`false` for
$Q_\mu = 1$, `true` for $Q_\mu = -1$), representing the $2^D$ disjoint sectors (`main.tex:156`). -/
abbrev TopologicalSector (D : ℕ) : Type :=
  Fin D → Bool

theorem card_topologicalSector_types (D : ℕ) :
    Fintype.card (TopologicalSector D) = 2 ^ D := by
  simp [TopologicalSector]

/-- Boolean sector extracted from the parity of `polyakovSum m μ 0`. -/
def sectorOfLink {D : ℕ} {L : Fin D → ℕ} (m : LinkField D L) :
    TopologicalSector D :=
  fun μ ↦ decide ((polyakovSum m μ 0).val % 2 = 1)

theorem sectorOfLink_def {D : ℕ} {L : Fin D → ℕ} (m : LinkField D L) :
    sectorOfLink m = fun μ ↦ decide ((polyakovSum m μ 0).val % 2 = 1) := rfl

theorem topologicalCharge_eq_sector_sign {D : ℕ} {L : Fin D → ℕ}
    (m : LinkField D L) (μ : Fin D) :
    topologicalCharge m μ = if sectorOfLink m μ then -1 else 1 := by
  unfold topologicalCharge topologicalChargeAt sectorOfLink
  rw [polyakovLoop_eq_I_pow]
  have hlt : (polyakovSum m μ 0).val < 4 := ZMod.val_lt _
  have hcases : (polyakovSum m μ 0).val = 0 ∨ (polyakovSum m μ 0).val = 1 ∨
      (polyakovSum m μ 0).val = 2 ∨ (polyakovSum m μ 0).val = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · rw [h0]; simp
  · rw [h1]; simp
  · rw [h2]; norm_num [Complex.I_sq]
  · rw [h3, Complex.I_pow_three]; norm_num [Complex.I_sq]

/-- Equivalence between `topologicalCharge m μ = 1` and `zmod4Sign (polyakovSum m μ x) = 1` on
even-plaquette link fields. -/
theorem zmod4Sign_polyakovSum_eq_one_of_topologicalCharge_eq_one {D : ℕ} {L : Fin D → ℕ}
    [∀ μ, NeZero (L μ)] {m : LinkField D L} (hm : IsFakeFlatLink m) {μ : Fin D}
    (hQ : topologicalCharge m μ = 1) (x : TorusSite D L) :
    zmod4Sign (polyakovSum m μ x) = 1 := by
  have hsec : sectorOfLink m μ = false := by
    rw [topologicalCharge_eq_sector_sign] at hQ
    cases hs : sectorOfLink m μ
    · rfl
    · rw [hs] at hQ
      norm_num at hQ
  have h0 : 2 * polyakovSum m μ 0 = 0 := by
    have hmod : ¬((polyakovSum m μ 0).val % 2 = 1) := of_decide_eq_false hsec
    have hgen : ∀ s : ZMod 4, ¬(s.val % 2 = 1) → 2 * s = 0 := by decide
    exact hgen (polyakovSum m μ 0) hmod
  have hx : 2 * polyakovSum m μ x = 0 := by
    rw [two_mul_polyakovSum_eq_of_isFakeFlatLink hm μ x 0, h0]
  rcases (two_mul_eq_zero_iff (polyakovSum m μ x)).mp hx with hs0 | hs2
  · rw [hs0, zmod4Sign_zero]
  · rw [hs2, zmod4Sign_two]

/-- Each $Q_\mu$ takes one of the two values $1$ or $-1$ (`main.tex:156`). -/
theorem topologicalCharge_eq_one_or_neg_one {D : ℕ} {L : Fin D → ℕ}
    (m : LinkField D L) (μ : Fin D) :
    topologicalCharge m μ = 1 ∨ topologicalCharge m μ = -1 := by
  rw [topologicalCharge_eq_sector_sign]
  cases sectorOfLink m μ
  · left; rfl
  · right; rfl

@[simp]
theorem topologicalCharge_siteGaugeLink {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (ξ : TorusSite D L → ZMod 4) (m : LinkField D L) (μ : Fin D) :
    topologicalCharge (siteGaugeLink ξ m) μ = topologicalCharge m μ := by
  simp [topologicalCharge, topologicalChargeAt]

@[simp]
theorem sectorOfLink_siteGaugeLink {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (ξ : TorusSite D L → ZMod 4) (m : LinkField D L) :
    sectorOfLink (siteGaugeLink ξ m) = sectorOfLink m := by
  funext μ
  simp [sectorOfLink]

/-- Canonical flat link configuration realizing an arbitrary topological sector
$s \in \{0, 1\}^D$ (`main.tex:156`, `300`). -/
def canonicalSectorLink {D : ℕ} {L : Fin D → ℕ}
    (s : TopologicalSector D) : LinkField D L :=
  fun μ x ↦ if s μ && decide (x μ = 0) then 1 else 0

theorem canonicalSectorLink_def {D : ℕ} {L : Fin D → ℕ}
    (s : TopologicalSector D) :
    canonicalSectorLink (L := L) s = fun μ x ↦ if s μ && decide (x μ = 0) then 1 else 0 := rfl

@[simp]
theorem plaquette_canonicalSectorLink {D : ℕ} {L : Fin D → ℕ}
    (s : TopologicalSector D) (p : OrientedPair D) (x : TorusSite D L) :
    plaquette (canonicalSectorLink s) p x = 0 := by
  rw [plaquette_def]
  rcases p with ⟨⟨μ, ν⟩, hμν⟩
  dsimp only [canonicalSectorLink]
  have h1 : (x + unitVec L ν) μ = x μ := by simp [ne_of_lt hμν]
  have h2 : (x + unitVec L μ) ν = x ν := by simp [ne_of_gt hμν]
  simp only [h1, h2]
  ring

theorem isFakeFlat_canonicalSectorLink {D : ℕ} {L : Fin D → ℕ}
    (s : TopologicalSector D) :
    IsFakeFlat ⟨canonicalSectorLink (L := L) s, 0⟩ := by
  intro p x
  simp [plaquette_canonicalSectorLink]

@[simp]
theorem polyakovSum_canonicalSectorLink {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (s : TopologicalSector D) (μ : Fin D) (x : TorusSite D L) :
    polyakovSum (canonicalSectorLink s) μ x = if s μ then 1 else 0 := by
  rw [polyakovSum_eq_sum_withCoord]
  have hsum : (∑ c : ZMod (L μ), canonicalSectorLink s μ (withCoord x μ c)) =
      ∑ c : ZMod (L μ), if c = 0 then (if s μ then (1 : ZMod 4) else 0) else 0 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [canonicalSectorLink, withCoord_same]
    by_cases hc : c = 0
    · subst hc
      cases s μ
      · simp
      · simp
    · simp [hc]
  rw [hsum, Finset.sum_ite_eq']
  simp

@[simp]
theorem sectorOfLink_canonicalSectorLink {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (s : TopologicalSector D) :
    sectorOfLink (canonicalSectorLink (L := L) s) = s := by
  funext μ
  simp only [sectorOfLink, polyakovSum_canonicalSectorLink]
  cases s μ
  · decide
  · decide

/-! ### 3. Electric 1-Form Symmetry and Charge-Reversing Transformation -/

/-- Electric $1$-form symmetry transformation $m_\nu(x) \mapsto m_\nu(x) + 2 \delta_{\mu,\nu}
\delta_{x_\mu, 0}$, $n \mapsto n$ (`main.tex:159-165`). -/
def electricOneFormSym {D : ℕ} {L : Fin D → ℕ} (μ : Fin D)
    (cfg : GaugeConfig D L) : GaugeConfig D L where
  m := fun ν x ↦ cfg.m ν x + if ν = μ ∧ x μ = 0 then 2 else 0
  n := cfg.n

@[simp]
theorem electricOneFormSym_involutive {D : ℕ} {L : Fin D → ℕ} (μ : Fin D)
    (cfg : GaugeConfig D L) :
    electricOneFormSym μ (electricOneFormSym μ cfg) = cfg := by
  apply GaugeConfig.ext
  · funext ν x
    simp only [electricOneFormSym]
    by_cases h : ν = μ ∧ x μ = 0
    · simp only [h, and_self, ite_true, add_assoc]
      have h22 : (2 : ZMod 4) + 2 = 0 := by decide
      rw [h22, add_zero]
    · simp [h]
  · rfl

@[simp]
theorem plaquette_electricOneFormSym {D : ℕ} {L : Fin D → ℕ} (μ : Fin D)
    (cfg : GaugeConfig D L) (p : OrientedPair D) (x : TorusSite D L) :
    plaquette (electricOneFormSym μ cfg).m p x = plaquette cfg.m p x := by
  rw [plaquette_def, plaquette_def]
  rcases p with ⟨⟨α, β⟩, hαβ⟩
  dsimp only [electricOneFormSym]
  by_cases hα : α = μ
  · subst hα
    have hβ : β ≠ α := ne_of_gt hαβ
    have hx : (x + unitVec L β) α = x α := by simp [ne_of_lt hαβ]
    simp only [true_and, hβ, false_and, ite_false, hx]
    ring
  · by_cases hβ : β = μ
    · subst hβ
      have hx : (x + unitVec L α) β = x β := by simp [ne_of_gt hαβ]
      simp only [hα, false_and, ite_false, true_and, hx]
      ring
    · simp only [hα, hβ, false_and, ite_false]
      ring

theorem isFakeFlat_electricOneFormSym {D : ℕ} {L : Fin D → ℕ} (μ : Fin D)
    {cfg : GaugeConfig D L} (h : IsFakeFlat cfg) :
    IsFakeFlat (electricOneFormSym μ cfg) := by
  intro p x
  rw [plaquette_electricOneFormSym]
  exact h p x

@[simp]
theorem cubeObservable_electricOneFormSym {D : ℕ} {L : Fin D → ℕ} (μ : Fin D)
    (cfg : GaugeConfig D L) (t : OrientedTriple D) (x : TorusSite D L) :
    cubeObservable (electricOneFormSym μ cfg) t x = cubeObservable cfg t x := by
  have hsign : ∀ (ν : Fin D) (z : TorusSite D L),
      zmod4Sign ((electricOneFormSym μ cfg).m ν z) = zmod4Sign (cfg.m ν z) := by
    intro ν z
    simp only [electricOneFormSym]
    by_cases h : ν = μ ∧ z μ = 0
    · simp only [h, and_self, ite_true]
      have h2 : (2 : ZMod 4) = 2 * 1 := by decide
      rw [h2, zmod4Sign_add_two_mul]
    · simp [h]
  simp only [cubeObservable_def, hsign]
  rfl

@[simp]
theorem totalAction_electricOneFormSym {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (J₁ J₂ : ℝ) (μ : Fin D) (cfg : GaugeConfig D L) :
    totalAction J₁ J₂ (electricOneFormSym μ cfg) = totalAction J₁ J₂ cfg := by
  simp [totalAction_def, plaquetteAction_def, cubeAction_def]

/-- Electric $1$-form symmetry flips the sign of $p_\mu(x)$ (`main.tex:158`). -/
@[simp]
theorem polyakovLoop_electricOneFormSym_self {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (μ : Fin D) (cfg : GaugeConfig D L) (x : TorusSite D L) :
    polyakovLoop (electricOneFormSym μ cfg).m μ x = -polyakovLoop cfg.m μ x := by
  have hsum : polyakovSum (electricOneFormSym μ cfg).m μ x = polyakovSum cfg.m μ x + 2 := by
    rw [polyakovSum_eq_sum_withCoord, polyakovSum_eq_sum_withCoord]
    simp only [electricOneFormSym, true_and, withCoord_same, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [polyakovLoop_eq_I_pow, polyakovLoop_eq_I_pow, hsum, I_pow_zmod4_add]
  have h2 : (2 : ZMod 4).val = 2 := rfl
  rw [h2, Complex.I_sq]
  ring

/-- Electric $1$-form symmetry leaves $p_\nu(x)$ unchanged for $\nu \neq \mu$ (`main.tex:158`). -/
@[simp]
theorem polyakovLoop_electricOneFormSym_ne {D : ℕ} {L : Fin D → ℕ}
    {μ ν : Fin D} (h : ν ≠ μ) (cfg : GaugeConfig D L) (x : TorusSite D L) :
    polyakovLoop (electricOneFormSym μ cfg).m ν x = polyakovLoop cfg.m ν x := by
  rw [polyakovLoop_eq_I_pow, polyakovLoop_eq_I_pow]
  congr 2
  unfold polyakovSum
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [electricOneFormSym, h]

/-- Electric $1$-form symmetry preserves every topological charge $Q_\nu$ (`main.tex:158`). -/
@[simp]
theorem sectorOfLink_electricOneFormSym {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (μ : Fin D) (cfg : GaugeConfig D L) :
    sectorOfLink (electricOneFormSym μ cfg).m = sectorOfLink cfg.m := by
  funext ν
  by_cases h : ν = μ
  · subst h
    have hsum : polyakovSum (electricOneFormSym ν cfg).m ν 0 = polyakovSum cfg.m ν 0 + 2 := by
      rw [polyakovSum_eq_sum_withCoord, polyakovSum_eq_sum_withCoord]
      simp only [electricOneFormSym, true_and, withCoord_same, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [sectorOfLink, hsum]
    have hgen : ∀ s : ZMod 4, decide ((s + 2).val % 2 = 1) = decide (s.val % 2 = 1) := by decide
    exact hgen (polyakovSum cfg.m ν 0)
  · simp only [sectorOfLink]
    have hsum : polyakovSum (electricOneFormSym μ cfg).m ν 0 = polyakovSum cfg.m ν 0 := by
      unfold polyakovSum
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [electricOneFormSym, h]
    rw [hsum]

/-- $Q_\mu$-reversing transformation $m_\nu(x) \mapsto m_\nu(x) + \delta_{\mu,\nu}\delta_{x_\mu,0}$
on link variables (`main.tex:169-175`). -/
def chargeReversingLink {D : ℕ} {L : Fin D → ℕ} (μ : Fin D)
    (m : LinkField D L) : LinkField D L :=
  fun ν x ↦ m ν x + if ν = μ ∧ x μ = 0 then 1 else 0

/-- Full configuration $Q_\mu$-reversing transformation (`main.tex:169-175`). -/
def chargeReversingMap {D : ℕ} {L : Fin D → ℕ} (μ : Fin D)
    (cfg : GaugeConfig D L) : GaugeConfig D L where
  m := chargeReversingLink μ cfg.m
  n := cfg.n

theorem chargeReversingMap_def {D : ℕ} {L : Fin D → ℕ} (μ : Fin D)
    (cfg : GaugeConfig D L) :
    chargeReversingMap μ cfg = ⟨chargeReversingLink μ cfg.m, cfg.n⟩ := rfl

@[simp]
theorem plaquette_chargeReversingLink {D : ℕ} {L : Fin D → ℕ} (μ : Fin D)
    (m : LinkField D L) (p : OrientedPair D) (x : TorusSite D L) :
    plaquette (chargeReversingLink μ m) p x = plaquette m p x := by
  rw [plaquette_def, plaquette_def]
  rcases p with ⟨⟨α, β⟩, hαβ⟩
  dsimp only [chargeReversingLink]
  by_cases hα : α = μ
  · subst hα
    have hβ : β ≠ α := ne_of_gt hαβ
    have hx : (x + unitVec L β) α = x α := by simp [ne_of_lt hαβ]
    simp only [true_and, hβ, false_and, ite_false, hx]
    ring
  · by_cases hβ : β = μ
    · subst hβ
      have hx : (x + unitVec L α) β = x β := by simp [ne_of_gt hαβ]
      simp only [hα, false_and, ite_false, true_and, hx]
      ring
    · simp only [hα, hβ, false_and, ite_false]
      ring

theorem isFakeFlat_chargeReversingMap {D : ℕ} {L : Fin D → ℕ} (μ : Fin D)
    {cfg : GaugeConfig D L} (h : IsFakeFlat cfg) :
    IsFakeFlat (chargeReversingMap μ cfg) := by
  intro p x
  simp only [chargeReversingMap, plaquette_chargeReversingLink]
  exact h p x

@[simp]
theorem plaquetteAction_chargeReversingLink {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (μ : Fin D) (m : LinkField D L) :
    plaquetteAction (chargeReversingLink μ m) = plaquetteAction m := by
  simp [plaquetteAction_def]

/-- The $Q_\mu$-reversing map multiplies $p_\mu(x)$ by $\mathrm{i}$ (`main.tex:168`). -/
@[simp]
theorem polyakovLoop_chargeReversingLink_self {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (μ : Fin D) (m : LinkField D L) (x : TorusSite D L) :
    polyakovLoop (chargeReversingLink μ m) μ x = Complex.I * polyakovLoop m μ x := by
  have hsum : polyakovSum (chargeReversingLink μ m) μ x = 1 + polyakovSum m μ x := by
    rw [polyakovSum_eq_sum_withCoord, polyakovSum_eq_sum_withCoord]
    simp only [chargeReversingLink, true_and, withCoord_same, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [polyakovLoop_eq_I_pow, polyakovLoop_eq_I_pow, hsum, I_pow_zmod4_add]
  have hv1 : (1 : ZMod 4).val = 1 := rfl
  rw [hv1, pow_one]

/-- The $Q_\mu$-reversing map flips the sign of $Q_\mu$ (`main.tex:168`). -/
@[simp]
theorem topologicalCharge_chargeReversingLink_self {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (μ : Fin D) (m : LinkField D L) :
    topologicalCharge (chargeReversingLink μ m) μ = -topologicalCharge m μ := by
  unfold topologicalCharge topologicalChargeAt
  rw [polyakovLoop_chargeReversingLink_self, mul_pow, Complex.I_sq]
  ring

@[simp]
theorem sectorOfLink_chargeReversingLink {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (μ : Fin D) (m : LinkField D L) :
    sectorOfLink (chargeReversingLink μ m) = Function.update (sectorOfLink m) μ
      (!(sectorOfLink m μ)) := by
  funext ν
  by_cases h : ν = μ
  · subst h
    have hsum : polyakovSum (chargeReversingLink ν m) ν 0 = polyakovSum m ν 0 + 1 := by
      rw [polyakovSum_eq_sum_withCoord, polyakovSum_eq_sum_withCoord]
      simp only [chargeReversingLink, true_and, withCoord_same, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [sectorOfLink, Function.update_self, hsum]
    have hgen : ∀ s : ZMod 4, decide ((s + 1).val % 2 = 1) = !decide (s.val % 2 = 1) := by decide
    exact hgen (polyakovSum m ν 0)
  · simp only [Function.update_of_ne h, sectorOfLink]
    have hsum : polyakovSum (chargeReversingLink μ m) ν 0 = polyakovSum m ν 0 := by
      unfold polyakovSum
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [chargeReversingLink, h]
    rw [hsum]

/-- Explicit 4D fake-flat witness showing `chargeReversingMap` changes cube observables and $S_2$,
so it is not a symmetry of the full action (`main.tex:176`). -/
theorem exists_cubeAction_chargeReversingMap_ne :
    ∃ cfg : GaugeConfig 4 (fun _ ↦ 2),
      IsFakeFlat cfg ∧
        cubeAction (chargeReversingMap 0 cfg) ≠ cubeAction cfg := by
  let L4 : Fin 4 → ℕ := fun _ ↦ 2
  let x1000 : TorusSite 4 L4 := unitVec L4 0
  let ψ : LinkField 4 L4 := fun μ z ↦ if μ = 1 ∧ z = x1000 then 1 else 0
  let cfg0 : GaugeConfig 4 L4 := ⟨fun μ z ↦ 2 * ψ μ z, fun p z ↦ plaquette ψ p z⟩
  have hff : IsFakeFlat cfg0 := by
    intro p z
    simp only [cfg0, plaquette_def]
    ring
  have hcubes0 : ∀ (t : OrientedTriple 4) (z : TorusSite 4 L4), cubeObservable cfg0 t z = 0 := by
    intro t z
    simp_rw [cubeObservable_def]
    simp only [cfg0, zmod4Sign_two_mul, one_mul]
    exact coboundary_plaquette_eq_zero ψ t z
  refine ⟨cfg0, hff, ?_⟩
  have hff1 : IsFakeFlat (chargeReversingMap 0 cfg0) := isFakeFlat_chargeReversingMap 0 hff
  have hmin0 : cubeAction cfg0 =
      -((Fintype.card (TorusSite 4 L4) * Fintype.card (OrientedTriple 4) : ℕ) : ℝ) :=
    (cubeAction_eq_min_iff_of_isFakeFlat hff).mpr hcubes0
  intro heq
  rw [hmin0, cubeAction_eq_min_iff_of_isFakeFlat hff1] at heq
  let t012 : OrientedTriple 4 := ⟨(0, 1, 2), ⟨by decide, by decide⟩⟩
  have hdiff : cubeObservable (chargeReversingMap 0 cfg0) t012 0 - cubeObservable cfg0 t012 0 =
      (zmod4Sign ((chargeReversingMap 0 cfg0).m 0 0) - zmod4Sign (cfg0.m 0 0)) *
        plaquette ψ t012.face23 (0 + unitVec L4 0) := by
    have hm1 : (chargeReversingMap 0 cfg0).m 1 0 = cfg0.m 1 0 := by
      simp [chargeReversingMap, chargeReversingLink]
    have hm2 : (chargeReversingMap 0 cfg0).m 2 0 = cfg0.m 2 0 := by
      simp [chargeReversingMap, chargeReversingLink]
    simp_rw [cubeObservable_def]
    simp only [t012, hm1, hm2]
    change (_ - _) = (zmod4Sign ((chargeReversingMap 0 cfg0).m 0 0) - zmod4Sign (cfg0.m 0 0)) *
      cfg0.n t012.face23 (0 + unitVec L4 0)
    have hn : ∀ p z, (chargeReversingMap 0 cfg0).n p z = cfg0.n p z := fun _ _ ↦ rfl
    simp only [hn]
    ring
  rw [heq t012 0, hcubes0 t012 0, sub_self, zero_add] at hdiff
  have hs0 : zmod4Sign (cfg0.m 0 0) = 1 := by simp [cfg0]
  have hs1 : zmod4Sign ((chargeReversingMap 0 cfg0).m 0 0) = -1 := by
    have hm0 : cfg0.m 0 0 = 0 := by simp [cfg0, ψ]
    simp [chargeReversingMap, chargeReversingLink, hm0]
  have hp23 : plaquette ψ t012.face23 x1000 = 1 := by
    have hf1 : t012.face23.1.1 = 1 := rfl
    have hf2 : t012.face23.1.2 = 2 := rfl
    rw [plaquette_def, hf1, hf2]
    have hne2 : x1000 + unitVec L4 2 ≠ x1000 := by
      intro h
      have h2 := congrFun h 2
      simp [x1000] at h2
    simp [ψ, hne2]
  rw [hs1, hs0, hp23] at hdiff
  exact absurd hdiff.symm (by decide)

/-! ### 4. Volume-Averaged Polyakov Loop $P_\mu$ -/

/-- Transverse hyperplane $\{x \mid x_\mu = 0\}$ perpendicular to direction $\mu$
(`main.tex:184`). -/
def TransverseHyperplane (D : ℕ) (L : Fin D → ℕ) (μ : Fin D) : Type :=
  { x : TorusSite D L // x μ = 0 }

instance instDecidableEqTransverseHyperplane (D : ℕ) (L : Fin D → ℕ)
    (μ : Fin D) : DecidableEq (TransverseHyperplane D L μ) :=
  inferInstanceAs (DecidableEq { x : TorusSite D L // x μ = 0 })

instance instFintypeTransverseHyperplane (D : ℕ) (L : Fin D → ℕ) [∀ ν, NeZero (L ν)]
    (μ : Fin D) : Fintype (TransverseHyperplane D L μ) :=
  inferInstanceAs (Fintype { x : TorusSite D L // x μ = 0 })

/-- Equivalence between `TransverseHyperplane D L μ` and coordinates on `ν ≠ μ`. -/
def transverseHyperplaneEquiv {D : ℕ} {L : Fin D → ℕ} (μ : Fin D) :
    TransverseHyperplane D L μ ≃ ∀ ν : { ν : Fin D // ν ≠ μ }, ZMod (L ν.1) where
  toFun x ν := x.1 ν.1
  invFun g := ⟨fun ν ↦ if h : ν = μ then 0 else g ⟨ν, h⟩, by simp⟩
  left_inv x := by
    apply Subtype.ext
    funext ν
    by_cases h : ν = μ
    · subst h
      simp [x.2]
    · simp [h]
  right_inv g := by
    funext ⟨ν, hν⟩
    simp [hν]

/-- The cardinality of `TransverseHyperplane D L μ` equals the transverse volume
$V_\perp = \prod_{\nu \neq \mu} L_\nu$ (`main.tex:184`). -/
theorem card_transverseHyperplane {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)] (μ : Fin D) :
    Fintype.card (TransverseHyperplane D L μ) = ∏ ν ∈ Finset.univ.erase μ, L ν := by
  rw [Fintype.card_congr (transverseHyperplaneEquiv μ), Fintype.card_pi]
  simp only [ZMod.card]
  have hsub : (∏ ν : { ν : Fin D // ν ≠ μ }, L ν.1) =
      ∏ ν ∈ Finset.univ.filter (fun ν : Fin D ↦ ν ≠ μ), L ν := by
    exact (Finset.prod_subtype (Finset.univ.filter (fun ν : Fin D ↦ ν ≠ μ))
      (fun _ ↦ by simp) (fun ν ↦ L ν)).symm
  rw [hsub]
  congr 1
  ext ν
  simp

/-- Volume-averaged Polyakov loop $P_\mu = \bigl| V_\perp^{-1} \sum_x p_\mu(x) \bigr|$ over the
transverse hyperplane (`main.tex:182`). -/
noncomputable def polyakovLoopAvg {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (m : LinkField D L) (μ : Fin D) : ℝ :=
  ‖((Fintype.card (TransverseHyperplane D L μ) : ℕ) : ℂ)⁻¹ *
    ∑ x : TransverseHyperplane D L μ, polyakovLoop m μ x.1‖

theorem polyakovLoopAvg_def {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (m : LinkField D L) (μ : Fin D) :
    polyakovLoopAvg m μ =
      ‖((Fintype.card (TransverseHyperplane D L μ) : ℕ) : ℂ)⁻¹ *
        ∑ x : TransverseHyperplane D L μ, polyakovLoop m μ x.1‖ := rfl

/-- Squared Polyakov loop average expansion
$P_\mu^2 = V_\perp^{-2} \sum_{x, y} p_\mu(x) p_\mu(y)^{-1}$ (`main.tex:187`). -/
theorem polyakovLoopAvg_sq_eq_sum {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (m : LinkField D L) (μ : Fin D) :
    ((polyakovLoopAvg m μ : ℂ) ^ 2) =
      ((Fintype.card (TransverseHyperplane D L μ) : ℕ) : ℂ)⁻¹ ^ 2 *
        ∑ x : TransverseHyperplane D L μ, ∑ y : TransverseHyperplane D L μ,
          polyakovLoop m μ x.1 * (polyakovLoop m μ y.1)⁻¹ := by
  unfold polyakovLoopAvg
  set z : ℂ := ((Fintype.card (TransverseHyperplane D L μ) : ℕ) : ℂ)⁻¹ *
    ∑ x : TransverseHyperplane D L μ, polyakovLoop m μ x.1
  have hnorm : ((‖z‖ : ℂ) ^ 2) = z * star z := by
    calc
      ((‖z‖ : ℂ) ^ 2) = ((‖z‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      _ = (Complex.normSq z : ℂ) := by rw [Complex.normSq_eq_norm_sq]
      _ = z * star z := (Complex.mul_conj z).symm
  rw [hnorm]
  have hstar : star z = ((Fintype.card (TransverseHyperplane D L μ) : ℕ) : ℂ)⁻¹ *
      ∑ y : TransverseHyperplane D L μ, (polyakovLoop m μ y.1)⁻¹ := by
    simp only [z, star_mul', star_inv₀, Complex.star_def, map_natCast, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    exact star_polyakovLoop_eq_inv m μ y.1
  rw [hstar]
  simp only [z]
  calc
    (((Fintype.card (TransverseHyperplane D L μ) : ℕ) : ℂ)⁻¹ *
        ∑ x : TransverseHyperplane D L μ, polyakovLoop m μ x.1) *
      (((Fintype.card (TransverseHyperplane D L μ) : ℕ) : ℂ)⁻¹ *
        ∑ y : TransverseHyperplane D L μ, (polyakovLoop m μ y.1)⁻¹) =
      ((Fintype.card (TransverseHyperplane D L μ) : ℕ) : ℂ)⁻¹ ^ 2 *
        ((∑ x : TransverseHyperplane D L μ, polyakovLoop m μ x.1) *
          ∑ y : TransverseHyperplane D L μ, (polyakovLoop m μ y.1)⁻¹) := by ring
    _ = ((Fintype.card (TransverseHyperplane D L μ) : ℕ) : ℂ)⁻¹ ^ 2 *
        ∑ x : TransverseHyperplane D L μ, ∑ y : TransverseHyperplane D L μ,
          polyakovLoop m μ x.1 * (polyakovLoop m μ y.1)⁻¹ := by
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]

/-- Relative Polyakov loop ratio $p_\mu(x) p_\mu(y)^{-1}$ depends solely on the plaquette
observables $f_{\alpha\beta}$ (`main.tex:178`, `257`). -/
theorem polyakovSum_sub_eq_of_plaquette_eq {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    {m₁ m₂ : LinkField D L}
    (hplaq : ∀ (p : OrientedPair D) (z : TorusSite D L), plaquette m₁ p z = plaquette m₂ p z)
    (μ : Fin D) (x y : TorusSite D L) :
    polyakovSum m₁ μ x - polyakovSum m₁ μ y = polyakovSum m₂ μ x - polyakovSum m₂ μ y := by
  have hconst := torusSite_eq_of_unitVec_invariant
    (fun z ↦ polyakovSum m₁ μ z - polyakovSum m₂ μ z)
    (fun ν z ↦ ?_) x y
  · linear_combination hconst
  · rcases lt_trichotomy μ ν with hlt | rfl | hgt
    · have h1 := polyakovSum_add_unitVec_of_lt m₁ hlt z
      have h2 := polyakovSum_add_unitVec_of_lt m₂ hlt z
      have hsum : (∑ c : ZMod (L μ), plaquette m₁ ⟨(μ, ν), hlt⟩ (withCoord z μ c)) =
          ∑ c : ZMod (L μ), plaquette m₂ ⟨(μ, ν), hlt⟩ (withCoord z μ c) :=
        Finset.sum_congr rfl fun c _ ↦ hplaq _ _
      rw [hsum] at h1
      linear_combination h1 - h2
    · simp
    · have h1 := polyakovSum_add_unitVec_of_gt m₁ hgt z
      have h2 := polyakovSum_add_unitVec_of_gt m₂ hgt z
      have hsum : (∑ c : ZMod (L μ), plaquette m₁ ⟨(ν, μ), hgt⟩ (withCoord z μ c)) =
          ∑ c : ZMod (L μ), plaquette m₂ ⟨(ν, μ), hgt⟩ (withCoord z μ c) :=
        Finset.sum_congr rfl fun c _ ↦ hplaq _ _
      rw [hsum] at h1
      linear_combination h1 - h2

/-- The order parameter $P_\mu$ depends solely on plaquette observables $f_{\alpha\beta}$
(`main.tex:257`), and in particular is invariant under `chargeReversingLink`. -/
theorem polyakovLoopAvg_eq_of_plaquette_eq {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    {m₁ m₂ : LinkField D L}
    (hplaq : ∀ (p : OrientedPair D) (z : TorusSite D L), plaquette m₁ p z = plaquette m₂ p z)
    (μ : Fin D) :
    polyakovLoopAvg m₁ μ = polyakovLoopAvg m₂ μ := by
  unfold polyakovLoopAvg
  set δ : ZMod 4 := polyakovSum m₁ μ 0 - polyakovSum m₂ μ 0
  have hrel : ∀ x : TransverseHyperplane D L μ,
      polyakovLoop m₁ μ x.1 = Complex.I ^ δ.val * polyakovLoop m₂ μ x.1 := by
    intro x
    have hsub := polyakovSum_sub_eq_of_plaquette_eq hplaq μ x.1 0
    have hsum : polyakovSum m₁ μ x.1 = δ + polyakovSum m₂ μ x.1 := by
      simp only [δ]
      linear_combination hsub
    rw [polyakovLoop_eq_I_pow, polyakovLoop_eq_I_pow, hsum, I_pow_zmod4_add]
  have hsum_eq :
      (∑ x : TransverseHyperplane D L μ, polyakovLoop m₁ μ x.1) =
        Complex.I ^ δ.val * ∑ x : TransverseHyperplane D L μ, polyakovLoop m₂ μ x.1 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ hrel x
  rw [hsum_eq]
  have hmul :
      ((Fintype.card (TransverseHyperplane D L μ) : ℕ) : ℂ)⁻¹ *
          (Complex.I ^ δ.val * ∑ x : TransverseHyperplane D L μ, polyakovLoop m₂ μ x.1) =
        Complex.I ^ δ.val *
          (((Fintype.card (TransverseHyperplane D L μ) : ℕ) : ℂ)⁻¹ *
            ∑ x : TransverseHyperplane D L μ, polyakovLoop m₂ μ x.1) := by ring
  rw [hmul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]

@[simp]
theorem polyakovLoopAvg_siteGaugeLink {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (ξ : TorusSite D L → ZMod 4) (m : LinkField D L) (μ : Fin D) :
    polyakovLoopAvg (siteGaugeLink ξ m) μ = polyakovLoopAvg m μ :=
  polyakovLoopAvg_eq_of_plaquette_eq (fun p z ↦ plaquette_siteGaugeLink ξ m p z) μ

@[simp]
theorem polyakovLoopAvg_chargeReversingLink {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (α : Fin D) (m : LinkField D L) (μ : Fin D) :
    polyakovLoopAvg (chargeReversingLink α m) μ = polyakovLoopAvg m μ :=
  polyakovLoopAvg_eq_of_plaquette_eq (fun p z ↦ plaquette_chargeReversingLink α m p z) μ

end Papers.arxiv_2105_05671
