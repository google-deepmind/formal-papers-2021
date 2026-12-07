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

public import PaperLib.GroupTheory.GroupAction.CrossedModule.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Lattice 2-Group Degrees of Freedom, Action, and Gauge Freedom

This module formalizes Section 2.1 (`\label{DOF}`, `main.tex:82-143`) of `arXiv:2105.05671v2`,
including the underlying finite crossed module $\mathbb{Z}_4 \xrightarrow{\cdot 2} \mathbb{Z}_4$
with alternating inversion action $m \rhd n = (-1)^m n$, the periodic $D$-dimensional torus
lattice, link and face degrees of freedom, plaquette curvature $f_{\mu\nu}(x)$, the fake-flatness
constraint $2 n_{\mu\nu}(x) = f_{\mu\nu}(x)$, the elementary cube
observable $g_{\mu\nu\rho}(x)$, the Wilson-type 2-group lattice action
$S = J_1 S_1(m) + J_2 S_2(m, n)$, and site and link gauge transformations.

## Main declarations

- `zmod4Sign`, `ZMod4Top`, `zmod4DoubleHom`, `isCrossedModule_zmod4DoubleHom`:
  the crossed module $(\mathbb{Z}_4, \mathbb{Z}_4, \cdot 2, (-1)^m \cdot)$ underlying the model.
- `TorusSite`, `unitVec`, `OrientedPair`, `OrientedTriple`, `LinkField`, `FaceField`,
  `GaugeConfig`: periodic $D$-dimensional torus lattice and $\mathbb{Z}_4$-valued 1-form and
  2-form lattice fields.
- `plaquette`, `IsFakeFlat`, `IsFakeFlatLink`, `cubeObservable`: plaquette Wilson loop
  $f_{\mu\nu}(x)$, fake-flatness constraint, and cube Wilson surface $g_{\mu\nu\rho}(x)$.
- `evenSign`, `plaquetteAction`, `cubeAction`, `totalAction`: action functionals $S_1$, $S_2$,
  and $S$ together with ground-state minimization and excitation-cost theorems.
- `siteGaugeTransform`, `linkGaugeTransform`: site ($\xi(x) \in \mathbb{Z}_4$) and link
  ($\psi_\mu(x) \in \{0, 2\}$) gauge transformations and their invariance properties.

## Source correspondence

- `main.tex:84-98`, `\label{fig:deg_plaq}`: `TorusSite`, `unitVec`, `OrientedPair`,
  `OrientedTriple`, `LinkField`, `FaceField`, `GaugeConfig`.
- `main.tex:99-105`, `\label{eq:fake_flatness}`: `plaquette`, `IsFakeFlat`, `IsFakeFlatLink`,
  `two_mul_plaquette_of_isFakeFlat`, `exists_isFakeFlat_iff_isFakeFlatLink`,
  `two_mul_sub_face_of_isFakeFlat`, `exists_isFakeFlat_odd_link`.
- `main.tex:106-116`, `\label{eq:cube_def}`: `cubeObservable`,
  `two_mul_cubeObservable_of_isFakeFlat`.
- `main.tex:117-122`, `\label{eq:action}`: `evenSign`, `plaquetteAction`, `cubeAction`,
  `totalAction`, `plaquetteAction_ge_neg_card`, `plaquetteAction_eq_min_iff`,
  `cubeAction_ge_neg_card`, `cubeAction_eq_min_iff_of_isFakeFlat`.
- `main.tex:127-143`, `\label{eq:edge_gauge_trans}`: `siteGaugeTransform`,
  `linkGaugeTransform`, `isFakeFlat_siteGaugeTransform`, `cubeObservable_siteGaugeTransform`,
  `totalAction_siteGaugeTransform`, `isFakeFlat_linkGaugeTransform`,
  `cubeObservable_linkGaugeTransform`, `totalAction_linkGaugeTransform`.

## Formalization Notes

None in Section 2.1.
-/

@[expose] public section

namespace Papers.arxiv_2105_05671

open PaperLib

/-! ### 1. Arithmetic on `ZMod 4` and the Underlying Crossed Module -/

/-- Parity sign $(-1)^m \in \{1, -1\} \subset \mathbb{Z}_4$ for $m \in \mathbb{Z}_4$. -/
def zmod4Sign (m : ZMod 4) : ZMod 4 :=
  if m.val % 2 = 0 then 1 else -1

@[simp]
theorem zmod4Sign_zero : zmod4Sign 0 = 1 := by
  decide

@[simp]
theorem zmod4Sign_one : zmod4Sign 1 = -1 := by
  decide

@[simp]
theorem zmod4Sign_two : zmod4Sign 2 = 1 := by
  decide

@[simp]
theorem zmod4Sign_three : zmod4Sign 3 = -1 := by
  decide

/-- The parity sign in `ZMod 4` converts addition into multiplication. -/
@[simp]
theorem zmod4Sign_add (a b : ZMod 4) : zmod4Sign (a + b) = zmod4Sign a * zmod4Sign b := by
  revert a b
  decide

@[simp]
theorem zmod4Sign_neg (a : ZMod 4) : zmod4Sign (-a) = zmod4Sign a := by
  revert a
  decide

@[simp]
theorem zmod4Sign_sub (a b : ZMod 4) : zmod4Sign (a - b) = zmod4Sign a * zmod4Sign b := by
  rw [sub_eq_add_neg, zmod4Sign_add, zmod4Sign_neg]

@[simp]
theorem zmod4Sign_mul_self (a : ZMod 4) : zmod4Sign a * zmod4Sign a = 1 := by
  revert a
  decide

@[simp]
theorem zmod4Sign_two_mul (a : ZMod 4) : zmod4Sign (2 * a) = 1 := by
  revert a
  decide

theorem zmod4Sign_add_two_mul (a b : ZMod 4) : zmod4Sign (a + 2 * b) = zmod4Sign a := by
  rw [zmod4Sign_add, zmod4Sign_two_mul, mul_one]

/-- Doubling in `ZMod 4` is invariant under multiplication by `zmod4Sign`. -/
@[simp]
theorem two_mul_zmod4Sign_mul (m n : ZMod 4) : 2 * (zmod4Sign m * n) = 2 * n := by
  revert m n
  decide

/-- An element $z \in \mathbb{Z}_4$ satisfies $2z = 0$ if and only if $z \in \{0, 2\}$. -/
theorem two_mul_eq_zero_iff (z : ZMod 4) : 2 * z = 0 ↔ z = 0 ∨ z = 2 := by
  revert z
  decide

/-- An element $z \in \mathbb{Z}_4$ lies in the image of $\cdot 2$ iff $2z = 0$. -/
theorem exists_two_mul_eq_iff (z : ZMod 4) : (∃ n : ZMod 4, 2 * n = z) ↔ 2 * z = 0 := by
  revert z
  decide

/-- Every even element of `ZMod 4` is fixed by `zmod4Sign` multiplication. -/
theorem zmod4Sign_mul_of_two_mul_eq_zero (m z : ZMod 4) (hz : 2 * z = 0) :
    zmod4Sign m * z = z := by
  rcases (two_mul_eq_zero_iff z).mp hz with rfl | rfl
  · simp
  · revert m
    decide

/-- Negating an even element of `ZMod 4` leaves it unchanged. -/
theorem neg_eq_self_of_two_mul_eq_zero {z : ZMod 4} (hz : 2 * z = 0) : -z = z := by
  rcases (two_mul_eq_zero_iff z).mp hz with rfl | rfl
  · decide
  · decide

/-- If $a + b - c - d \in \mathbb{Z}_4$ is even, then `zmod4Sign (a + b) = zmod4Sign (c + d)`. -/
theorem zmod4Sign_add_eq_of_sub_even {a b c d : ZMod 4} (h : 2 * (a + b - c - d) = 0) :
    zmod4Sign (a + b) = zmod4Sign (c + d) := by
  revert a b c d h
  decide

/-- Wrapper type equipping `Multiplicative (ZMod 4)` with the crossed-module top-group structure
used in `arXiv:2105.05671v2`. -/
@[ext]
structure ZMod4Top where
  /-- Underlying element of `Multiplicative (ZMod 4)`. -/
  val : Multiplicative (ZMod 4)
  deriving DecidableEq, Fintype

instance instGroupZMod4Top : CommGroup ZMod4Top where
  mul a b := ⟨a.val * b.val⟩
  one := ⟨1⟩
  inv a := ⟨a.val⁻¹⟩
  mul_assoc a b c := by
    ext
    exact mul_assoc a.val b.val c.val
  one_mul a := by
    ext
    exact one_mul a.val
  mul_one a := by
    ext
    exact mul_one a.val
  inv_mul_cancel a := by
    ext
    exact inv_mul_cancel a.val
  mul_comm a b := by
    ext
    exact mul_comm a.val b.val

@[simp]
theorem ZMod4Top.one_val : (1 : ZMod4Top).val = 1 := rfl

@[simp]
theorem ZMod4Top.mul_val (a b : ZMod4Top) : (a * b).val = a.val * b.val := rfl

@[simp]
theorem ZMod4Top.inv_val (a : ZMod4Top) : a⁻¹.val = a.val⁻¹ := rfl

/-- Distributive multiplicative action of `Multiplicative (ZMod 4)` on `ZMod4Top` by
$m \rhd n = (-1)^m n$. -/
instance instMulDistribMulActionZMod4Top :
    MulDistribMulAction (Multiplicative (ZMod 4)) ZMod4Top where
  smul m n := ⟨Multiplicative.ofAdd (zmod4Sign (Multiplicative.toAdd m) *
    Multiplicative.toAdd n.val)⟩
  one_smul n := by
    ext
    change Multiplicative.ofAdd (zmod4Sign 0 * Multiplicative.toAdd n.val) = n.val
    simp
  mul_smul m₁ m₂ n := by
    ext
    change Multiplicative.ofAdd (zmod4Sign (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂) *
      Multiplicative.toAdd n.val) =
      Multiplicative.ofAdd (zmod4Sign (Multiplicative.toAdd m₁) *
        (zmod4Sign (Multiplicative.toAdd m₂) * Multiplicative.toAdd n.val))
    rw [zmod4Sign_add, mul_assoc]
  smul_one m := by
    ext
    change Multiplicative.ofAdd (zmod4Sign (Multiplicative.toAdd m) *
      Multiplicative.toAdd (1 : Multiplicative (ZMod 4))) = 1
    simp
  smul_mul m n₁ n₂ := by
    ext
    change Multiplicative.ofAdd (zmod4Sign (Multiplicative.toAdd m) *
      (Multiplicative.toAdd n₁.val + Multiplicative.toAdd n₂.val)) =
      Multiplicative.ofAdd (zmod4Sign (Multiplicative.toAdd m) * Multiplicative.toAdd n₁.val) *
        Multiplicative.ofAdd (zmod4Sign (Multiplicative.toAdd m) * Multiplicative.toAdd n₂.val)
    rw [← ofAdd_add, mul_add]

/-- Boundary homomorphism $\Delta : \Phi \to \mathcal{E}$ sending $n \in \mathbb{Z}_4$ to $2n$. -/
def zmod4DoubleHom : ZMod4Top →* Multiplicative (ZMod 4) where
  toFun n := Multiplicative.ofAdd (2 * Multiplicative.toAdd n.val)
  map_one' := by
    change Multiplicative.ofAdd (2 * Multiplicative.toAdd (1 : Multiplicative (ZMod 4))) = 1
    simp
  map_mul' a b := by
    change Multiplicative.ofAdd (2 * (Multiplicative.toAdd a.val + Multiplicative.toAdd b.val)) =
      Multiplicative.ofAdd (2 * Multiplicative.toAdd a.val) *
        Multiplicative.ofAdd (2 * Multiplicative.toAdd b.val)
    rw [← ofAdd_add, mul_add]

/-- The pair $(\mathbb{Z}_4, \mathbb{Z}_4, \cdot 2, (-1)^m \cdot)$ forms a genuine crossed module
of finite groups (`IsCrossedModule`). -/
instance isCrossedModule_zmod4DoubleHom : IsCrossedModule zmod4DoubleHom :=
  isCrossedModule_iff.mpr
    ⟨fun g t ↦ by
      change Multiplicative.ofAdd (2 * (zmod4Sign (Multiplicative.toAdd g) *
        Multiplicative.toAdd t.val)) = g * zmod4DoubleHom t * g⁻¹
      rw [two_mul_zmod4Sign_mul, mul_comm g, mul_inv_cancel_right]
      rfl,
    fun t s ↦ by
      ext
      change Multiplicative.ofAdd (zmod4Sign (2 * Multiplicative.toAdd t.val) *
        Multiplicative.toAdd s.val) = (t * s * t⁻¹).val
      rw [zmod4Sign_two_mul, one_mul, mul_comm t s, mul_inv_cancel_right, ofAdd_toAdd]⟩

/-- In the model's crossed module, $\mathcal{E} = \mathbb{Z}_4$ acts trivially on $\ker(\Delta)$. -/
theorem zmod4DoubleHom_smul_of_mem_ker (g : Multiplicative (ZMod 4)) {t : ZMod4Top}
    (ht : t ∈ zmod4DoubleHom.ker) : g • t = t := by
  ext
  have h0 : 2 * Multiplicative.toAdd t.val = 0 := Multiplicative.ofAdd.injective ht
  change Multiplicative.ofAdd (zmod4Sign (Multiplicative.toAdd g) * Multiplicative.toAdd t.val) =
    t.val
  rw [zmod4Sign_mul_of_two_mul_eq_zero _ _ h0, ofAdd_toAdd]

/-- In the model's crossed module, $\mathrm{im}(\Delta)$ acts trivially on all of $\Phi$. -/
theorem zmod4DoubleHom_range_smul_trivial (t s : ZMod4Top) : zmod4DoubleHom t • s = s := by
  rw [(isCrossedModule_iff.mp isCrossedModule_zmod4DoubleHom).2 t s, mul_comm t s,
    mul_inv_cancel_right]

/-! ### 2. Periodic Lattice Geometry and Degrees of Freedom -/

/-- A site $x = (x_0, \dots, x_{D-1})$ of the $D$-dimensional periodic torus with side lengths
$L_\mu$ (`main.tex:84`). -/
abbrev TorusSite (D : ℕ) (L : Fin D → ℕ) : Type :=
  ∀ μ : Fin D, ZMod (L μ)

/-- Unit lattice basis vector $\widehat{\mu}$ in direction $\mu$ (`main.tex:84`). -/
def unitVec {D : ℕ} (L : Fin D → ℕ) (μ : Fin D) : TorusSite D L :=
  Pi.single μ 1

theorem unitVec_def {D : ℕ} (L : Fin D → ℕ) (μ : Fin D) :
    unitVec L μ = Pi.single μ 1 := rfl

@[simp]
theorem unitVec_apply_self {D : ℕ} (L : Fin D → ℕ) (μ : Fin D) :
    unitVec L μ μ = 1 :=
  Pi.single_eq_same μ 1

@[simp]
theorem unitVec_apply_ne {D : ℕ} (L : Fin D → ℕ) {μ ν : Fin D} (h : ν ≠ μ) :
    unitVec L μ ν = 0 :=
  Pi.single_eq_of_ne h 1

/-- Strictly ordered coordinate direction pairs $\mu < \nu$ indexing elementary faces. -/
def OrientedPair (D : ℕ) : Type :=
  { p : Fin D × Fin D // p.1 < p.2 }

instance instDecidableEqOrientedPair (D : ℕ) : DecidableEq (OrientedPair D) :=
  inferInstanceAs (DecidableEq { p : Fin D × Fin D // p.1 < p.2 })

instance instFintypeOrientedPair (D : ℕ) : Fintype (OrientedPair D) :=
  inferInstanceAs (Fintype { p : Fin D × Fin D // p.1 < p.2 })

/-- Strictly ordered coordinate triples $\mu < \nu < \rho$ indexing elementary 3-cubes. -/
def OrientedTriple (D : ℕ) : Type :=
  { t : Fin D × Fin D × Fin D // t.1 < t.2.1 ∧ t.2.1 < t.2.2 }

instance instDecidableEqOrientedTriple (D : ℕ) : DecidableEq (OrientedTriple D) :=
  inferInstanceAs (DecidableEq { t : Fin D × Fin D × Fin D // t.1 < t.2.1 ∧ t.2.1 < t.2.2 })

instance instFintypeOrientedTriple (D : ℕ) : Fintype (OrientedTriple D) :=
  inferInstanceAs (Fintype { t : Fin D × Fin D × Fin D // t.1 < t.2.1 ∧ t.2.1 < t.2.2 })

/-- Face boundary pair $(\mu, \nu)$ of an oriented 3-cube $(\mu, \nu, \rho)$. -/
def OrientedTriple.face12 {D : ℕ} (t : OrientedTriple D) : OrientedPair D :=
  ⟨(t.1.1, t.1.2.1), t.2.1⟩

/-- Face boundary pair $(\mu, \rho)$ of an oriented 3-cube $(\mu, \nu, \rho)$. -/
def OrientedTriple.face13 {D : ℕ} (t : OrientedTriple D) : OrientedPair D :=
  ⟨(t.1.1, t.1.2.2), lt_trans t.2.1 t.2.2⟩

/-- Face boundary pair $(\nu, \rho)$ of an oriented 3-cube $(\mu, \nu, \rho)$. -/
def OrientedTriple.face23 {D : ℕ} (t : OrientedTriple D) : OrientedPair D :=
  ⟨(t.1.2.1, t.1.2.2), t.2.2⟩

theorem OrientedTriple.face12_def {D : ℕ} (t : OrientedTriple D) :
    t.face12 = ⟨(t.1.1, t.1.2.1), t.2.1⟩ := rfl

theorem OrientedTriple.face13_def {D : ℕ} (t : OrientedTriple D) :
    t.face13 = ⟨(t.1.1, t.1.2.2), lt_trans t.2.1 t.2.2⟩ := rfl

theorem OrientedTriple.face23_def {D : ℕ} (t : OrientedTriple D) :
    t.face23 = ⟨(t.1.2.1, t.1.2.2), t.2.2⟩ := rfl

/-- Link field $m_\mu(x) \in \mathbb{Z}_4$ on oriented lattice links (`main.tex:95`). -/
abbrev LinkField (D : ℕ) (L : Fin D → ℕ) : Type :=
  Fin D → TorusSite D L → ZMod 4

/-- Face field $n_{\mu\nu}(x) \in \mathbb{Z}_4$ on oriented lattice squares $\mu < \nu$
(`main.tex:96`). -/
abbrev FaceField (D : ℕ) (L : Fin D → ℕ) : Type :=
  OrientedPair D → TorusSite D L → ZMod 4

/-- Full lattice 2-group field configuration $(m, n)$ (`main.tex:93-98`, Fig. 1). -/
@[ext]
structure GaugeConfig (D : ℕ) (L : Fin D → ℕ) where
  /-- Link variables $m_\mu(x) \in \mathbb{Z}_4$. -/
  m : LinkField D L
  /-- Face variables $n_{\mu\nu}(x) \in \mathbb{Z}_4$ for $\mu < \nu$. -/
  n : FaceField D L

instance instDecidableEqGaugeConfig (D : ℕ) (L : Fin D → ℕ) [∀ μ, NeZero (L μ)] :
    DecidableEq (GaugeConfig D L) :=
  fun c₁ c₂ ↦ decidable_of_iff (c₁.m = c₂.m ∧ c₁.n = c₂.n)
    ⟨fun ⟨hm, hn⟩ ↦ GaugeConfig.ext hm hn, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

instance instFintypeGaugeConfig (D : ℕ) (L : Fin D → ℕ) [∀ μ, NeZero (L μ)] :
    Fintype (GaugeConfig D L) :=
  Fintype.ofEquiv (LinkField D L × FaceField D L)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun c ↦ (c.m, c.n)
      left_inv := fun p ↦ by cases p; rfl
      right_inv := fun c ↦ by cases c; rfl }

instance instZeroGaugeConfig (D : ℕ) (L : Fin D → ℕ) : Zero (GaugeConfig D L) :=
  ⟨⟨0, 0⟩⟩

@[simp]
theorem zero_m {D : ℕ} {L : Fin D → ℕ} : (0 : GaugeConfig D L).m = 0 := rfl

@[simp]
theorem zero_n {D : ℕ} {L : Fin D → ℕ} : (0 : GaugeConfig D L).n = 0 := rfl

/-! ### 3. Plaquette, Fake Flatness, and Cube Observable -/

/-- Plaquette observable $f_{\mu\nu}(x) = m_\mu(x) + m_\nu(x + \widehat{\mu})
- m_\mu(x + \widehat{\nu}) - m_\nu(x)$ (`main.tex:101-104`). -/
def plaquette {D : ℕ} {L : Fin D → ℕ} (m : LinkField D L) (p : OrientedPair D)
    (x : TorusSite D L) : ZMod 4 :=
  m p.1.1 x + m p.1.2 (x + unitVec L p.1.1) - m p.1.1 (x + unitVec L p.1.2) - m p.1.2 x

theorem plaquette_def {D : ℕ} {L : Fin D → ℕ} (m : LinkField D L) (p : OrientedPair D)
    (x : TorusSite D L) :
    plaquette m p x =
      m p.1.1 x + m p.1.2 (x + unitVec L p.1.1) - m p.1.1 (x + unitVec L p.1.2) - m p.1.2 x :=
  rfl

@[simp]
theorem plaquette_zero {D : ℕ} {L : Fin D → ℕ} (p : OrientedPair D) (x : TorusSite D L) :
    plaquette (0 : LinkField D L) p x = 0 := by
  simp [plaquette]

theorem plaquette_add {D : ℕ} {L : Fin D → ℕ} (m₁ m₂ : LinkField D L) (p : OrientedPair D)
    (x : TorusSite D L) :
    plaquette (m₁ + m₂) p x = plaquette m₁ p x + plaquette m₂ p x := by
  simp only [plaquette, Pi.add_apply]
  ring

theorem plaquette_sub {D : ℕ} {L : Fin D → ℕ} (m₁ m₂ : LinkField D L) (p : OrientedPair D)
    (x : TorusSite D L) :
    plaquette (m₁ - m₂) p x = plaquette m₁ p x - plaquette m₂ p x := by
  simp only [plaquette, Pi.sub_apply]
  ring

/-- The fake-flatness constraint $2 n_{\mu\nu}(x) = f_{\mu\nu}(x)$ for all $x$ and $\mu < \nu$
(`main.tex:100-103`). -/
def IsFakeFlat {D : ℕ} {L : Fin D → ℕ} (cfg : GaugeConfig D L) : Prop :=
  ∀ (p : OrientedPair D) (x : TorusSite D L), 2 * cfg.n p x = plaquette cfg.m p x

/-- Link-sector compatibility condition requiring every plaquette $f_{\mu\nu}(x)$ to be even in
$\mathbb{Z}_4$ (`main.tex:104`). -/
def IsFakeFlatLink {D : ℕ} {L : Fin D → ℕ} (m : LinkField D L) : Prop :=
  ∀ (p : OrientedPair D) (x : TorusSite D L), 2 * plaquette m p x = 0

theorem isFakeFlat_iff {D : ℕ} {L : Fin D → ℕ} (cfg : GaugeConfig D L) :
    IsFakeFlat cfg ↔
      ∀ (p : OrientedPair D) (x : TorusSite D L), 2 * cfg.n p x = plaquette cfg.m p x :=
  Iff.rfl

theorem isFakeFlatLink_iff {D : ℕ} {L : Fin D → ℕ} (m : LinkField D L) :
    IsFakeFlatLink m ↔ ∀ (p : OrientedPair D) (x : TorusSite D L), 2 * plaquette m p x = 0 :=
  Iff.rfl

@[simp]
theorem isFakeFlat_zero {D : ℕ} {L : Fin D → ℕ} : IsFakeFlat (0 : GaugeConfig D L) := by
  intro p x
  simp [plaquette]

@[simp]
theorem isFakeFlatLink_zero {D : ℕ} {L : Fin D → ℕ} : IsFakeFlatLink (0 : LinkField D L) := by
  intro p x
  simp [plaquette]

/-- Fake flatness forces every plaquette observable $f_{\mu\nu}(x)$ to be even (`main.tex:104`). -/
theorem two_mul_plaquette_of_isFakeFlat {D : ℕ} {L : Fin D → ℕ} {cfg : GaugeConfig D L}
    (h : IsFakeFlat cfg) (p : OrientedPair D) (x : TorusSite D L) :
    2 * plaquette cfg.m p x = 0 := by
  rw [← h p x, ← mul_assoc]
  have h4 : (2 : ZMod 4) * 2 = 0 := by decide
  rw [h4, zero_mul]

theorem IsFakeFlat.isFakeFlatLink {D : ℕ} {L : Fin D → ℕ} {cfg : GaugeConfig D L}
    (h : IsFakeFlat cfg) : IsFakeFlatLink cfg.m :=
  two_mul_plaquette_of_isFakeFlat h

/-- A link field $m$ admits a fake-flat face partner $n$ iff all plaquettes $f_{\mu\nu}(x)$ are
even (`main.tex:104`). -/
theorem exists_isFakeFlat_iff_isFakeFlatLink {D : ℕ} {L : Fin D → ℕ} (m : LinkField D L) :
    (∃ n : FaceField D L, IsFakeFlat ⟨m, n⟩) ↔ IsFakeFlatLink m := by
  constructor
  · rintro ⟨n, hn⟩
    exact hn.isFakeFlatLink
  · intro hm
    refine ⟨fun p x ↦ (((plaquette m p x).val / 2 : ℕ) : ZMod 4), fun p x ↦ ?_⟩
    dsimp only
    rcases (two_mul_eq_zero_iff (plaquette m p x)).mp (hm p x) with h0 | h2
    · rw [h0]
      decide
    · rw [h2]
      decide

/-- The link variables determine $n_{\mu\nu}(x)$ modulo 2 (`main.tex:104`). -/
theorem two_mul_sub_face_of_isFakeFlat {D : ℕ} {L : Fin D → ℕ} {m : LinkField D L}
    {n₁ n₂ : FaceField D L} (h₁ : IsFakeFlat ⟨m, n₁⟩) (h₂ : IsFakeFlat ⟨m, n₂⟩)
    (p : OrientedPair D) (x : TorusSite D L) :
    2 * (n₁ p x - n₂ p x) = 0 := by
  rw [mul_sub, h₁ p x, h₂ p x, sub_self]

/-- Non-vacuity witness (`main.tex:105`): a fake-flat configuration can have odd link variables
$m_\mu(x) \notin \{0, 2\}$ while all plaquettes $f_{\mu\nu}(x)$ are even. -/
theorem exists_isFakeFlat_odd_link (D : ℕ) (L : Fin D → ℕ) [NeZero D] :
    ∃ cfg : GaugeConfig D L, IsFakeFlat cfg ∧ 2 * cfg.m 0 0 ≠ 0 := by
  refine ⟨⟨fun _ _ ↦ 1, 0⟩, fun p x ↦ ?_, ?_⟩
  · simp [plaquette]
  · change (2 : ZMod 4) * 1 ≠ 0
    decide

/-- Discrete Bianchi identity: the coboundary of `plaquette m` on every 3-cube vanishes
identically in `ZMod 4`. -/
theorem coboundary_plaquette_eq_zero {D : ℕ} {L : Fin D → ℕ} (m : LinkField D L)
    (t : OrientedTriple D) (x : TorusSite D L) :
    -plaquette m t.face12 x + plaquette m t.face13 x - plaquette m t.face23 x +
      plaquette m t.face12 (x + unitVec L t.1.2.2) -
      plaquette m t.face13 (x + unitVec L t.1.2.1) +
      plaquette m t.face23 (x + unitVec L t.1.1) = 0 := by
  rcases t with ⟨⟨μ, ν, ρ⟩, hμν, hνρ⟩
  simp only [OrientedTriple.face12, OrientedTriple.face13, OrientedTriple.face23, plaquette]
  have h12 : unitVec L μ + unitVec L ν = unitVec L ν + unitVec L μ := add_comm _ _
  have h13 : unitVec L μ + unitVec L ρ = unitVec L ρ + unitVec L μ := add_comm _ _
  have h23 : unitVec L ν + unitVec L ρ = unitVec L ρ + unitVec L ν := add_comm _ _
  simp only [add_assoc, h12, h13, h23]
  ring

/-- Elementary 3-cube Wilson surface observable $g_{\mu\nu\rho}(x)$ (`main.tex:108-111`). -/
def cubeObservable {D : ℕ} {L : Fin D → ℕ} (cfg : GaugeConfig D L) (t : OrientedTriple D)
    (x : TorusSite D L) : ZMod 4 :=
  -cfg.n t.face12 x + cfg.n t.face13 x - cfg.n t.face23 x +
    zmod4Sign (cfg.m t.1.2.2 x) * cfg.n t.face12 (x + unitVec L t.1.2.2) -
    zmod4Sign (cfg.m t.1.2.1 x) * cfg.n t.face13 (x + unitVec L t.1.2.1) +
    zmod4Sign (cfg.m t.1.1 x) * cfg.n t.face23 (x + unitVec L t.1.1)

theorem cubeObservable_def {D : ℕ} {L : Fin D → ℕ} (cfg : GaugeConfig D L) (t : OrientedTriple D)
    (x : TorusSite D L) :
    cubeObservable cfg t x =
      -cfg.n t.face12 x + cfg.n t.face13 x - cfg.n t.face23 x +
        zmod4Sign (cfg.m t.1.2.2 x) * cfg.n t.face12 (x + unitVec L t.1.2.2) -
        zmod4Sign (cfg.m t.1.2.1 x) * cfg.n t.face13 (x + unitVec L t.1.2.1) +
        zmod4Sign (cfg.m t.1.1 x) * cfg.n t.face23 (x + unitVec L t.1.1) := rfl

@[simp]
theorem cubeObservable_zero {D : ℕ} {L : Fin D → ℕ} (t : OrientedTriple D) (x : TorusSite D L) :
    cubeObservable (0 : GaugeConfig D L) t x = 0 := by
  simp [cubeObservable]

/-- Fake flatness forces all cube observables $g_{\mu\nu\rho}(x)$ to be even in $\mathbb{Z}_4$
(`main.tex:113`). -/
theorem two_mul_cubeObservable_of_isFakeFlat {D : ℕ} {L : Fin D → ℕ} {cfg : GaugeConfig D L}
    (h : IsFakeFlat cfg) (t : OrientedTriple D) (x : TorusSite D L) :
    2 * cubeObservable cfg t x = 0 := by
  unfold cubeObservable
  have hdist :
      2 * (-cfg.n t.face12 x + cfg.n t.face13 x - cfg.n t.face23 x +
        zmod4Sign (cfg.m t.1.2.2 x) * cfg.n t.face12 (x + unitVec L t.1.2.2) -
        zmod4Sign (cfg.m t.1.2.1 x) * cfg.n t.face13 (x + unitVec L t.1.2.1) +
        zmod4Sign (cfg.m t.1.1 x) * cfg.n t.face23 (x + unitVec L t.1.1)) =
      -(2 * cfg.n t.face12 x) + 2 * cfg.n t.face13 x - 2 * cfg.n t.face23 x +
        2 * (zmod4Sign (cfg.m t.1.2.2 x) * cfg.n t.face12 (x + unitVec L t.1.2.2)) -
        2 * (zmod4Sign (cfg.m t.1.2.1 x) * cfg.n t.face13 (x + unitVec L t.1.2.1)) +
        2 * (zmod4Sign (cfg.m t.1.1 x) * cfg.n t.face23 (x + unitVec L t.1.1)) := by
    ring
  rw [hdist, two_mul_zmod4Sign_mul, two_mul_zmod4Sign_mul, two_mul_zmod4Sign_mul]
  rw [h t.face12 x, h t.face13 x, h t.face23 x]
  rw [h t.face12 (x + unitVec L t.1.2.2), h t.face13 (x + unitVec L t.1.2.1),
    h t.face23 (x + unitVec L t.1.1)]
  exact coboundary_plaquette_eq_zero cfg.m t x

/-! ### 4. Lattice Action and Ground-State Minimization -/

/-- Real sign $(-1)^{\lfloor z / 2 \rfloor} \in \{1, -1\}$ representing $(-1)^{z/2}$ on even
elements $z \in \{0, 2\} \subset \mathbb{Z}_4$ (`main.tex:119`). -/
def evenSign (z : ZMod 4) : ℝ :=
  (-1 : ℝ) ^ (z.val / 2)

@[simp]
theorem evenSign_zero : evenSign 0 = 1 := by
  simp [evenSign]

@[simp]
theorem evenSign_two : evenSign 2 = -1 := by
  have h : (2 : ZMod 4).val = 2 := rfl
  simp [evenSign, h]

theorem evenSign_eq_one_or_neg_one (z : ZMod 4) : evenSign z = 1 ∨ evenSign z = -1 := by
  have hlt : z.val < 4 := ZMod.val_lt z
  have hdiv : z.val / 2 = 0 ∨ z.val / 2 = 1 := by omega
  rcases hdiv with h0 | h1
  · left
    simp [evenSign, h0]
  · right
    simp [evenSign, h1]

theorem evenSign_le_one (z : ZMod 4) : evenSign z ≤ 1 := by
  rcases evenSign_eq_one_or_neg_one z with h | h
  · rw [h]
  · rw [h]
    norm_num

theorem neg_one_le_evenSign (z : ZMod 4) : -1 ≤ evenSign z := by
  rcases evenSign_eq_one_or_neg_one z with h | h
  · rw [h]
    norm_num
  · rw [h]

theorem abs_evenSign_sub_le_two (z₁ z₂ : ZMod 4) : |evenSign z₁ - evenSign z₂| ≤ 2 := by
  rw [abs_le]
  constructor
  · linarith [neg_one_le_evenSign z₁, evenSign_le_one z₂]
  · linarith [evenSign_le_one z₁, neg_one_le_evenSign z₂]

theorem evenSign_eq_one_sub_val_of_even {z : ZMod 4} (hz : 2 * z = 0) :
    evenSign z = 1 - (z.val : ℝ) := by
  rcases (two_mul_eq_zero_iff z).mp hz with rfl | rfl
  · simp
  · have h : (2 : ZMod 4).val = 2 := rfl
    rw [evenSign_two, h]
    norm_num

theorem evenSign_eq_one_iff_of_even {z : ZMod 4} (hz : 2 * z = 0) :
    evenSign z = 1 ↔ z = 0 := by
  rcases (two_mul_eq_zero_iff z).mp hz with rfl | rfl
  · simp
  · rw [evenSign_two]
    constructor
    · intro h
      norm_num at h
    · intro h
      exact absurd h (by decide)

/-- Dimensionless link Wilson action $S_1(m) = -\sum_x \sum_{\mu < \nu} (-1)^{f_{\mu\nu}(x)/2}$
(`main.tex:119`). -/
def plaquetteAction {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)] (m : LinkField D L) : ℝ :=
  -∑ x : TorusSite D L, ∑ p : OrientedPair D, evenSign (plaquette m p x)

/-- Dimensionless cube Wilson action $S_2(m, n) = -\sum_x \sum_{\mu < \nu < \rho}
(-1)^{g_{\mu\nu\rho}(x)/2}$ (`main.tex:119`). -/
def cubeAction {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)] (cfg : GaugeConfig D L) : ℝ :=
  -∑ x : TorusSite D L, ∑ t : OrientedTriple D, evenSign (cubeObservable cfg t x)

/-- Full lattice 2-group action $S = J_1 S_1(m) + J_2 S_2(m, n)$ (`main.tex:119`). -/
def totalAction {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)] (J₁ J₂ : ℝ)
    (cfg : GaugeConfig D L) : ℝ :=
  J₁ * plaquetteAction cfg.m + J₂ * cubeAction cfg

theorem plaquetteAction_def {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)] (m : LinkField D L) :
    plaquetteAction m =
      -∑ x : TorusSite D L, ∑ p : OrientedPair D, evenSign (plaquette m p x) := rfl

theorem cubeAction_def {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)] (cfg : GaugeConfig D L) :
    cubeAction cfg =
      -∑ x : TorusSite D L, ∑ t : OrientedTriple D, evenSign (cubeObservable cfg t x) := rfl

theorem totalAction_def {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)] (J₁ J₂ : ℝ)
    (cfg : GaugeConfig D L) :
    totalAction J₁ J₂ cfg = J₁ * plaquetteAction cfg.m + J₂ * cubeAction cfg := rfl

/-- Lower bound on $S_1(m)$ attained when all plaquettes vanish (`main.tex:121`). -/
theorem plaquetteAction_ge_neg_card {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (m : LinkField D L) :
    -((Fintype.card (TorusSite D L) * Fintype.card (OrientedPair D) : ℕ) : ℝ) ≤
      plaquetteAction m := by
  unfold plaquetteAction
  rw [neg_le_neg_iff]
  calc
    (∑ x : TorusSite D L, ∑ p : OrientedPair D, evenSign (plaquette m p x)) ≤
        ∑ _x : TorusSite D L, ∑ _p : OrientedPair D, (1 : ℝ) := by
      refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun p _ ↦ evenSign_le_one _
    _ = ((Fintype.card (TorusSite D L) * Fintype.card (OrientedPair D) : ℕ) : ℝ) := by
      simp [Nat.cast_mul]

/-- For an even-plaquette link field, $S_1(m)$ achieves its global minimum iff all plaquettes
$f_{\mu\nu}(x)$ vanish (`main.tex:121`). -/
theorem plaquetteAction_eq_min_iff {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    {m : LinkField D L} (hm : IsFakeFlatLink m) :
    plaquetteAction m =
      -((Fintype.card (TorusSite D L) * Fintype.card (OrientedPair D) : ℕ) : ℝ) ↔
      ∀ (p : OrientedPair D) (x : TorusSite D L), plaquette m p x = 0 := by
  unfold plaquetteAction
  have hconst :
      ((Fintype.card (TorusSite D L) * Fintype.card (OrientedPair D) : ℕ) : ℝ) =
        ∑ _x : TorusSite D L, ∑ _p : OrientedPair D, (1 : ℝ) := by
    simp [Nat.cast_mul]
  rw [neg_inj, hconst]
  constructor
  · intro hsum p x
    have hle : ∀ (y : TorusSite D L) (q : OrientedPair D),
        evenSign (plaquette m q y) ≤ 1 := fun y q ↦ evenSign_le_one _
    have hx_eq : (∑ q : OrientedPair D, evenSign (plaquette m q x)) =
        ∑ _q : OrientedPair D, (1 : ℝ) := by
      have hsub := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (f := fun y ↦ ∑ q : OrientedPair D, evenSign (plaquette m q y))
        (g := fun _y ↦ ∑ _q : OrientedPair D, (1 : ℝ))
        (fun y _ ↦ Finset.sum_le_sum fun q _ ↦ hle y q)).mp hsum
      exact hsub x (Finset.mem_univ x)
    have hp_eq : evenSign (plaquette m p x) = 1 := by
      have hsub := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (f := fun q ↦ evenSign (plaquette m q x))
        (g := fun _q : OrientedPair D ↦ (1 : ℝ))
        (fun q _ ↦ hle x q)).mp hx_eq
      exact hsub p (Finset.mem_univ p)
    exact (evenSign_eq_one_iff_of_even (hm p x)).mp hp_eq
  · intro hzero
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hzero p x, evenSign_zero]

/-- Lower bound on $S_2(m, n)$ attained when all cubes vanish (`main.tex:122`). -/
theorem cubeAction_ge_neg_card {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (cfg : GaugeConfig D L) :
    -((Fintype.card (TorusSite D L) * Fintype.card (OrientedTriple D) : ℕ) : ℝ) ≤
      cubeAction cfg := by
  unfold cubeAction
  rw [neg_le_neg_iff]
  calc
    (∑ x : TorusSite D L, ∑ t : OrientedTriple D, evenSign (cubeObservable cfg t x)) ≤
        ∑ _x : TorusSite D L, ∑ _t : OrientedTriple D, (1 : ℝ) := by
      refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun t _ ↦ evenSign_le_one _
    _ = ((Fintype.card (TorusSite D L) * Fintype.card (OrientedTriple D) : ℕ) : ℝ) := by
      simp [Nat.cast_mul]

/-- For a fake-flat configuration, $S_2(m, n)$ achieves its global minimum iff all cube
observables $g_{\mu\nu\rho}(x)$ vanish (`main.tex:122`). -/
theorem cubeAction_eq_min_iff_of_isFakeFlat {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    {cfg : GaugeConfig D L} (hcfg : IsFakeFlat cfg) :
    cubeAction cfg =
      -((Fintype.card (TorusSite D L) * Fintype.card (OrientedTriple D) : ℕ) : ℝ) ↔
      ∀ (t : OrientedTriple D) (x : TorusSite D L), cubeObservable cfg t x = 0 := by
  unfold cubeAction
  have hconst :
      ((Fintype.card (TorusSite D L) * Fintype.card (OrientedTriple D) : ℕ) : ℝ) =
        ∑ _x : TorusSite D L, ∑ _t : OrientedTriple D, (1 : ℝ) := by
    simp [Nat.cast_mul]
  rw [neg_inj, hconst]
  constructor
  · intro hsum t x
    have hle : ∀ (y : TorusSite D L) (s : OrientedTriple D),
        evenSign (cubeObservable cfg s y) ≤ 1 := fun y s ↦ evenSign_le_one _
    have hx_eq : (∑ s : OrientedTriple D, evenSign (cubeObservable cfg s x)) =
        ∑ _s : OrientedTriple D, (1 : ℝ) := by
      have hsub := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (f := fun y ↦ ∑ s : OrientedTriple D, evenSign (cubeObservable cfg s y))
        (g := fun _y ↦ ∑ _s : OrientedTriple D, (1 : ℝ))
        (fun y _ ↦ Finset.sum_le_sum fun s _ ↦ hle y s)).mp hsum
      exact hsub x (Finset.mem_univ x)
    have ht_eq : evenSign (cubeObservable cfg t x) = 1 := by
      have hsub := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (f := fun s ↦ evenSign (cubeObservable cfg s x))
        (g := fun _s : OrientedTriple D ↦ (1 : ℝ))
        (fun s _ ↦ hle x s)).mp hx_eq
      exact hsub t (Finset.mem_univ t)
    exact (evenSign_eq_one_iff_of_even (two_mul_cubeObservable_of_isFakeFlat hcfg t x)).mp ht_eq
  · intro hzero
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hzero t x, evenSign_zero]

/-- Excitation cost of $2 J_1$ per plaquette equal to $2$ (`main.tex:121`). -/
theorem plaquette_excitation_cost (J₁ : ℝ) :
    -J₁ * evenSign 2 - (-J₁ * evenSign 0) = 2 * J₁ := by
  rw [evenSign_two, evenSign_zero]
  ring

/-- Excitation cost of $2 J_2$ per cube equal to $2$ (`main.tex:122`). -/
theorem cube_excitation_cost (J₂ : ℝ) :
    -J₂ * evenSign 2 - (-J₂ * evenSign 0) = 2 * J₂ := by
  rw [evenSign_two, evenSign_zero]
  ring

/-! ### 5. Site and Link Gauge Transformations -/

/-- Site gauge transformation on link variables $m_\mu(x) \mapsto m_\mu(x) + \xi(x + \widehat{\mu})
- \xi(x)$ (`main.tex:130`). -/
def siteGaugeLink {D : ℕ} {L : Fin D → ℕ} (ξ : TorusSite D L → ZMod 4) (m : LinkField D L) :
    LinkField D L :=
  fun μ x ↦ m μ x + ξ (x + unitVec L μ) - ξ x

/-- Site gauge transformation on full configurations:
$m_\mu(x) \mapsto m_\mu(x) + \xi(x + \widehat{\mu}) - \xi(x)$ and
$n_{\mu\nu}(x) \mapsto (-1)^{\xi(x)} n_{\mu\nu}(x)$ (`main.tex:129-132`). -/
def siteGaugeTransform {D : ℕ} {L : Fin D → ℕ} (ξ : TorusSite D L → ZMod 4)
    (cfg : GaugeConfig D L) : GaugeConfig D L where
  m := siteGaugeLink ξ cfg.m
  n := fun p x ↦ zmod4Sign (ξ x) * cfg.n p x

theorem siteGaugeLink_def {D : ℕ} {L : Fin D → ℕ} (ξ : TorusSite D L → ZMod 4)
    (m : LinkField D L) :
    siteGaugeLink ξ m = fun μ x ↦ m μ x + ξ (x + unitVec L μ) - ξ x := rfl

theorem siteGaugeTransform_def {D : ℕ} {L : Fin D → ℕ} (ξ : TorusSite D L → ZMod 4)
    (cfg : GaugeConfig D L) :
    siteGaugeTransform ξ cfg =
      ⟨siteGaugeLink ξ cfg.m, fun p x ↦ zmod4Sign (ξ x) * cfg.n p x⟩ := rfl

@[simp]
theorem siteGaugeLink_zero {D : ℕ} {L : Fin D → ℕ} (m : LinkField D L) :
    siteGaugeLink 0 m = m := by
  funext μ x
  simp [siteGaugeLink]

theorem siteGaugeLink_add {D : ℕ} {L : Fin D → ℕ} (ξ₁ ξ₂ : TorusSite D L → ZMod 4)
    (m : LinkField D L) :
    siteGaugeLink (ξ₁ + ξ₂) m = siteGaugeLink ξ₂ (siteGaugeLink ξ₁ m) := by
  funext μ x
  simp only [siteGaugeLink, Pi.add_apply]
  ring

@[simp]
theorem siteGaugeTransform_zero {D : ℕ} {L : Fin D → ℕ} (cfg : GaugeConfig D L) :
    siteGaugeTransform 0 cfg = cfg := by
  ext μ x
  · simp [siteGaugeTransform]
  · simp [siteGaugeTransform]

theorem siteGaugeTransform_add {D : ℕ} {L : Fin D → ℕ} (ξ₁ ξ₂ : TorusSite D L → ZMod 4)
    (cfg : GaugeConfig D L) :
    siteGaugeTransform (ξ₁ + ξ₂) cfg =
      siteGaugeTransform ξ₂ (siteGaugeTransform ξ₁ cfg) := by
  ext μ x
  · exact congrFun (congrFun (siteGaugeLink_add ξ₁ ξ₂ cfg.m) μ) x
  · simp only [siteGaugeTransform, Pi.add_apply, zmod4Sign_add]
    ring

/-- Plaquette observables $f_{\mu\nu}(x)$ are invariant under site gauge transformations
(`main.tex:127`). -/
@[simp]
theorem plaquette_siteGaugeLink {D : ℕ} {L : Fin D → ℕ} (ξ : TorusSite D L → ZMod 4)
    (m : LinkField D L) (p : OrientedPair D) (x : TorusSite D L) :
    plaquette (siteGaugeLink ξ m) p x = plaquette m p x := by
  rcases p with ⟨⟨μ, ν⟩, hμν⟩
  simp only [plaquette, siteGaugeLink]
  have hcomm : x + unitVec L μ + unitVec L ν = x + unitVec L ν + unitVec L μ := by
    rw [add_assoc, add_comm (unitVec L μ) (unitVec L ν), ← add_assoc]
  rw [hcomm]
  ring

/-- Site gauge transformations preserve the fake-flatness constraint (`main.tex:127`). -/
theorem isFakeFlat_siteGaugeTransform {D : ℕ} {L : Fin D → ℕ} (ξ : TorusSite D L → ZMod 4)
    {cfg : GaugeConfig D L} (h : IsFakeFlat cfg) :
    IsFakeFlat (siteGaugeTransform ξ cfg) := by
  intro p x
  simp only [siteGaugeTransform, two_mul_zmod4Sign_mul, plaquette_siteGaugeLink]
  exact h p x

/-- Under a site gauge transformation, the cube observable transforms equivariantly as
$g_{\mu\nu\rho}(x) \mapsto (-1)^{\xi(x)} g_{\mu\nu\rho}(x)$. -/
theorem cubeObservable_siteGaugeTransform_raw {D : ℕ} {L : Fin D → ℕ}
    (ξ : TorusSite D L → ZMod 4) (cfg : GaugeConfig D L) (t : OrientedTriple D)
    (x : TorusSite D L) :
    cubeObservable (siteGaugeTransform ξ cfg) t x =
      zmod4Sign (ξ x) * cubeObservable cfg t x := by
  unfold cubeObservable siteGaugeTransform siteGaugeLink
  have h3 : zmod4Sign (cfg.m t.1.2.2 x + ξ (x + unitVec L t.1.2.2) - ξ x) *
      (zmod4Sign (ξ (x + unitVec L t.1.2.2)) * cfg.n t.face12 (x + unitVec L t.1.2.2)) =
      zmod4Sign (ξ x) * (zmod4Sign (cfg.m t.1.2.2 x) *
        cfg.n t.face12 (x + unitVec L t.1.2.2)) := by
    rw [zmod4Sign_sub, zmod4Sign_add]
    calc
      zmod4Sign (cfg.m t.1.2.2 x) * zmod4Sign (ξ (x + unitVec L t.1.2.2)) * zmod4Sign (ξ x) *
          (zmod4Sign (ξ (x + unitVec L t.1.2.2)) * cfg.n t.face12 (x + unitVec L t.1.2.2)) =
        zmod4Sign (ξ x) * (zmod4Sign (cfg.m t.1.2.2 x) *
          (zmod4Sign (ξ (x + unitVec L t.1.2.2)) * zmod4Sign (ξ (x + unitVec L t.1.2.2))) *
          cfg.n t.face12 (x + unitVec L t.1.2.2)) := by ring
      _ = zmod4Sign (ξ x) * (zmod4Sign (cfg.m t.1.2.2 x) *
          cfg.n t.face12 (x + unitVec L t.1.2.2)) := by rw [zmod4Sign_mul_self, mul_one]
  have h2 : zmod4Sign (cfg.m t.1.2.1 x + ξ (x + unitVec L t.1.2.1) - ξ x) *
      (zmod4Sign (ξ (x + unitVec L t.1.2.1)) * cfg.n t.face13 (x + unitVec L t.1.2.1)) =
      zmod4Sign (ξ x) * (zmod4Sign (cfg.m t.1.2.1 x) *
        cfg.n t.face13 (x + unitVec L t.1.2.1)) := by
    rw [zmod4Sign_sub, zmod4Sign_add]
    calc
      zmod4Sign (cfg.m t.1.2.1 x) * zmod4Sign (ξ (x + unitVec L t.1.2.1)) * zmod4Sign (ξ x) *
          (zmod4Sign (ξ (x + unitVec L t.1.2.1)) * cfg.n t.face13 (x + unitVec L t.1.2.1)) =
        zmod4Sign (ξ x) * (zmod4Sign (cfg.m t.1.2.1 x) *
          (zmod4Sign (ξ (x + unitVec L t.1.2.1)) * zmod4Sign (ξ (x + unitVec L t.1.2.1))) *
          cfg.n t.face13 (x + unitVec L t.1.2.1)) := by ring
      _ = zmod4Sign (ξ x) * (zmod4Sign (cfg.m t.1.2.1 x) *
          cfg.n t.face13 (x + unitVec L t.1.2.1)) := by rw [zmod4Sign_mul_self, mul_one]
  have h1 : zmod4Sign (cfg.m t.1.1 x + ξ (x + unitVec L t.1.1) - ξ x) *
      (zmod4Sign (ξ (x + unitVec L t.1.1)) * cfg.n t.face23 (x + unitVec L t.1.1)) =
      zmod4Sign (ξ x) * (zmod4Sign (cfg.m t.1.1 x) *
        cfg.n t.face23 (x + unitVec L t.1.1)) := by
    rw [zmod4Sign_sub, zmod4Sign_add]
    calc
      zmod4Sign (cfg.m t.1.1 x) * zmod4Sign (ξ (x + unitVec L t.1.1)) * zmod4Sign (ξ x) *
          (zmod4Sign (ξ (x + unitVec L t.1.1)) * cfg.n t.face23 (x + unitVec L t.1.1)) =
        zmod4Sign (ξ x) * (zmod4Sign (cfg.m t.1.1 x) *
          (zmod4Sign (ξ (x + unitVec L t.1.1)) * zmod4Sign (ξ (x + unitVec L t.1.1))) *
          cfg.n t.face23 (x + unitVec L t.1.1)) := by ring
      _ = zmod4Sign (ξ x) * (zmod4Sign (cfg.m t.1.1 x) *
          cfg.n t.face23 (x + unitVec L t.1.1)) := by rw [zmod4Sign_mul_self, mul_one]
  rw [h3, h2, h1]
  ring

/-- On fake-flat configurations, cube observables $g_{\mu\nu\rho}(x)$ are strictly invariant under
site gauge transformations (`main.tex:127`, `142`). -/
theorem cubeObservable_siteGaugeTransform {D : ℕ} {L : Fin D → ℕ}
    (ξ : TorusSite D L → ZMod 4) {cfg : GaugeConfig D L} (h : IsFakeFlat cfg)
    (t : OrientedTriple D) (x : TorusSite D L) :
    cubeObservable (siteGaugeTransform ξ cfg) t x = cubeObservable cfg t x := by
  rw [cubeObservable_siteGaugeTransform_raw]
  exact zmod4Sign_mul_of_two_mul_eq_zero (ξ x) _ (two_mul_cubeObservable_of_isFakeFlat h t x)

@[simp]
theorem plaquetteAction_siteGaugeLink {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (ξ : TorusSite D L → ZMod 4) (m : LinkField D L) :
    plaquetteAction (siteGaugeLink ξ m) = plaquetteAction m := by
  simp [plaquetteAction]

theorem cubeAction_siteGaugeTransform {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (ξ : TorusSite D L → ZMod 4) {cfg : GaugeConfig D L} (h : IsFakeFlat cfg) :
    cubeAction (siteGaugeTransform ξ cfg) = cubeAction cfg := by
  unfold cubeAction
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [cubeObservable_siteGaugeTransform ξ h t x]

theorem totalAction_siteGaugeTransform {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (J₁ J₂ : ℝ) (ξ : TorusSite D L → ZMod 4) {cfg : GaugeConfig D L} (h : IsFakeFlat cfg) :
    totalAction J₁ J₂ (siteGaugeTransform ξ cfg) = totalAction J₁ J₂ cfg := by
  unfold totalAction
  rw [show (siteGaugeTransform ξ cfg).m = siteGaugeLink ξ cfg.m from rfl]
  rw [plaquetteAction_siteGaugeLink, cubeAction_siteGaugeTransform ξ h]

/-- Predicate characterizing link gauge parameters $\psi_\mu(x) \in \{0, 2\} \subset \mathbb{Z}_4$
(`main.tex:134`). -/
def IsEvenLinkField {D : ℕ} {L : Fin D → ℕ} (ψ : LinkField D L) : Prop :=
  ∀ (μ : Fin D) (x : TorusSite D L), 2 * ψ μ x = 0

/-- Link gauge transformation $m_\mu(x) \mapsto m_\mu(x)$ and
$n_{\mu\nu}(x) \mapsto n_{\mu\nu}(x) + \psi_\mu(x) + \psi_\nu(x + \widehat{\mu})
- \psi_\mu(x + \widehat{\nu}) - \psi_\nu(x)$ (`main.tex:135-141`). -/
def linkGaugeTransform {D : ℕ} {L : Fin D → ℕ} (ψ : LinkField D L)
    (cfg : GaugeConfig D L) : GaugeConfig D L where
  m := cfg.m
  n := fun p x ↦ cfg.n p x + plaquette ψ p x

theorem isEvenLinkField_iff {D : ℕ} {L : Fin D → ℕ} (ψ : LinkField D L) :
    IsEvenLinkField ψ ↔ ∀ (μ : Fin D) (x : TorusSite D L), 2 * ψ μ x = 0 := Iff.rfl

theorem linkGaugeTransform_def {D : ℕ} {L : Fin D → ℕ} (ψ : LinkField D L)
    (cfg : GaugeConfig D L) :
    linkGaugeTransform ψ cfg = ⟨cfg.m, fun p x ↦ cfg.n p x + plaquette ψ p x⟩ := rfl

@[simp]
theorem linkGaugeTransform_m {D : ℕ} {L : Fin D → ℕ} (ψ : LinkField D L) (cfg : GaugeConfig D L) :
    (linkGaugeTransform ψ cfg).m = cfg.m := rfl

@[simp]
theorem linkGaugeTransform_zero {D : ℕ} {L : Fin D → ℕ} (cfg : GaugeConfig D L) :
    linkGaugeTransform 0 cfg = cfg := by
  ext μ x
  · rfl
  · simp [linkGaugeTransform]

theorem linkGaugeTransform_add {D : ℕ} {L : Fin D → ℕ} (ψ₁ ψ₂ : LinkField D L)
    (cfg : GaugeConfig D L) :
    linkGaugeTransform (ψ₁ + ψ₂) cfg =
      linkGaugeTransform ψ₂ (linkGaugeTransform ψ₁ cfg) := by
  ext μ x
  · rfl
  · simp only [linkGaugeTransform, plaquette_add]
    ring

/-- Even link fields have even plaquette coboundaries. -/
theorem two_mul_plaquette_of_isEvenLinkField {D : ℕ} {L : Fin D → ℕ} {ψ : LinkField D L}
    (hψ : IsEvenLinkField ψ) (p : OrientedPair D) (x : TorusSite D L) :
    2 * plaquette ψ p x = 0 := by
  unfold plaquette
  have h1 : 2 * (ψ p.1.1 x + ψ p.1.2 (x + unitVec L p.1.1) -
      ψ p.1.1 (x + unitVec L p.1.2) - ψ p.1.2 x) =
      2 * ψ p.1.1 x + 2 * ψ p.1.2 (x + unitVec L p.1.1) -
      2 * ψ p.1.1 (x + unitVec L p.1.2) - 2 * ψ p.1.2 x := by ring
  rw [h1, hψ p.1.1 x, hψ p.1.2 (x + unitVec L p.1.1),
    hψ p.1.1 (x + unitVec L p.1.2), hψ p.1.2 x]
  simp

/-- Link gauge transformations with $\psi_\mu(x) \in \{0, 2\}$ preserve fake flatness
(`main.tex:127`, `134-141`). -/
theorem isFakeFlat_linkGaugeTransform {D : ℕ} {L : Fin D → ℕ} {ψ : LinkField D L}
    (hψ : IsEvenLinkField ψ) {cfg : GaugeConfig D L} (h : IsFakeFlat cfg) :
    IsFakeFlat (linkGaugeTransform ψ cfg) := by
  intro p x
  simp only [linkGaugeTransform, mul_add, two_mul_plaquette_of_isEvenLinkField hψ, add_zero]
  exact h p x

/-- Link gauge transformations with $\psi_\mu(x) \in \{0, 2\}$ preserve all cube observables
$g_{\mu\nu\rho}(x)$ (`main.tex:127`, `142`). -/
theorem cubeObservable_linkGaugeTransform {D : ℕ} {L : Fin D → ℕ} {ψ : LinkField D L}
    (hψ : IsEvenLinkField ψ) (cfg : GaugeConfig D L) (t : OrientedTriple D)
    (x : TorusSite D L) :
    cubeObservable (linkGaugeTransform ψ cfg) t x = cubeObservable cfg t x := by
  unfold cubeObservable linkGaugeTransform
  simp only [mul_add]
  rw [zmod4Sign_mul_of_two_mul_eq_zero _ _
    (two_mul_plaquette_of_isEvenLinkField hψ t.face12 (x + unitVec L t.1.2.2))]
  rw [zmod4Sign_mul_of_two_mul_eq_zero _ _
    (two_mul_plaquette_of_isEvenLinkField hψ t.face13 (x + unitVec L t.1.2.1))]
  rw [zmod4Sign_mul_of_two_mul_eq_zero _ _
    (two_mul_plaquette_of_isEvenLinkField hψ t.face23 (x + unitVec L t.1.1))]
  have hcob := coboundary_plaquette_eq_zero ψ t x
  linear_combination hcob

theorem cubeAction_linkGaugeTransform {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    {ψ : LinkField D L} (hψ : IsEvenLinkField ψ) (cfg : GaugeConfig D L) :
    cubeAction (linkGaugeTransform ψ cfg) = cubeAction cfg := by
  unfold cubeAction
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [cubeObservable_linkGaugeTransform hψ cfg t x]

theorem totalAction_linkGaugeTransform {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (J₁ J₂ : ℝ) {ψ : LinkField D L} (hψ : IsEvenLinkField ψ) (cfg : GaugeConfig D L) :
    totalAction J₁ J₂ (linkGaugeTransform ψ cfg) = totalAction J₁ J₂ cfg := by
  simp [totalAction, cubeAction_linkGaugeTransform hψ]

end Papers.arxiv_2105_05671
