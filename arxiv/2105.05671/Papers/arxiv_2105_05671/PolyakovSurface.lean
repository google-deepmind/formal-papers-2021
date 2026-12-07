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

public import Papers.arxiv_2105_05671.OrderParameters

/-!
# Polyakov Surfaces, Path Independence, and Electric 2-Form Symmetry

This module formalizes the surface order-parameter and $2$-form symmetry theory of Section 2.2
(`\label{order}`, `main.tex:200-226`) and the flat-cube constancy of Polyakov surfaces used in
Section 2.4 (`main.tex:345`) of `arXiv:2105.05671v2`:
in-plane parallel-transport path systems, the Polyakov surface sum $\Sigma_{\mu\nu}(x)$, its
evenness and invariance under site and link gauge transformations, the Polyakov plane observable
$p_{\mu\nu}(x) = \exp(\frac{\mathrm{i}\pi}{2} \Sigma_{\mu\nu}(x))$,
independence from the choice of parallel-transport paths when either $Q_\mu = Q_\nu = 1$ or all
$f_{\mu\nu}(y) = 0$ (together with an explicit path-dependence witness when $Q_\mu = -1$ and
$f_{\mu\nu} \neq 0$), constancy of $p_{\mu\nu}(x)$ across the torus when all cube observables
vanish and either $Q_\mu = Q_\nu = 1$ or $f = 0$, the electric $2$-form symmetry, and the
volume-averaged Polyakov plane $P_{\mu\nu}$.

## Main declarations

- `planeSite`, `walkEnd`, `parallelTransport`, `PlanePathSystem`, `canonicalPlanePathSystem`:
  coordinate planes and lattice parallel transport of face variables.
- `polyakovSurfaceSum`, `polyakovPlaneWith`, `polyakovPlane`: $\Sigma_{\mu\nu}(x)$ and
  $p_{\mu\nu}(x)$, together with evenness and gauge-invariance theorems.
- `polyakovPlaneWith_path_indep_of_plaquette_eq_zero`,
  `polyakovPlaneWith_path_indep_of_trivial_charge`, `exists_polyakovPlaneWith_path_dep`:
  characterization of path-choice independence and explicit charged non-flat counter-witness.
- `polyakovPlane_const_of_cubeObservable_eq_zero`: position independence of $p_{\mu\nu}(x)$ on
  $S_2$-minimizing configurations when $Q_\mu = Q_\nu = 1$ or $f = 0$.
- `electricTwoFormSym`, `TransversePlaneComplement`, `polyakovPlaneAvg`: electric $2$-form
  symmetry $\mathbb{Z}_2^{(2)}$ and transverse-averaged Polyakov plane $P_{\mu\nu}$.

## Source correspondence

- `main.tex:200-208`, `\label{eq:polyakov plane}`: `polyakovSurfaceSum`, `polyakovPlaneWith`,
  `polyakovPlane`, `two_mul_polyakovSurfaceSum_of_isFakeFlat`,
  `polyakovSurfaceSum_siteGaugeTransform`, `polyakovSurfaceSum_linkGaugeTransform`,
  `polyakovPlaneWith_path_indep_of_plaquette_eq_zero`,
  `polyakovPlaneWith_path_indep_of_trivial_charge`, `exists_polyakovPlaneWith_path_dep`.
- `main.tex:209-225`, `\label{eq:pmunu_avg}`: `electricTwoFormSym`,
  `polyakovPlane_electricTwoFormSym_self`, `polyakovPlane_electricTwoFormSym_ne`,
  `polyakovPlaneAvg`.
- `main.tex:345`: `polyakovPlane_const_of_cubeObservable_eq_zero`.

## Formalization Notes

None in Section 2.2.
-/

@[expose] public section

namespace Papers.arxiv_2105_05671

/-! ### 1. Coordinate Planes and Lattice Parallel Transport -/

/-- Site $x + a \widehat{\mu} + b \widehat{\nu}$ in the $(\mu, \nu)$-plane through $x$
(`main.tex:200`). -/
def planeSite {D : ℕ} {L : Fin D → ℕ} (x : TorusSite D L) (p : OrientedPair D)
    (a : ZMod (L p.1.1)) (b : ZMod (L p.1.2)) : TorusSite D L :=
  x + a.val • unitVec L p.1.1 + b.val • unitVec L p.1.2

theorem planeSite_def {D : ℕ} {L : Fin D → ℕ} (x : TorusSite D L) (p : OrientedPair D)
    (a : ZMod (L p.1.1)) (b : ZMod (L p.1.2)) :
    planeSite x p a b = x + a.val • unitVec L p.1.1 + b.val • unitVec L p.1.2 := rfl

@[simp]
theorem planeSite_zero_zero {D : ℕ} {L : Fin D → ℕ} (x : TorusSite D L) (p : OrientedPair D) :
    planeSite x p 0 0 = x := by
  simp [planeSite]

private lemma zmod_add_one_nsmul_unitVec {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (μ : Fin D) (a : ZMod (L μ)) :
    (a + 1).val • unitVec L μ = a.val • unitVec L μ + unitVec L μ := by
  funext ρ
  by_cases h : ρ = μ
  · subst h
    simp only [Pi.add_apply, Pi.smul_apply, unitVec_apply_self]
    simp only [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  · simp only [Pi.add_apply, Pi.smul_apply, unitVec_apply_ne L h, smul_zero, add_zero]

theorem planeSite_add_one_fst {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (x : TorusSite D L) (p : OrientedPair D) (a : ZMod (L p.1.1)) (b : ZMod (L p.1.2)) :
    planeSite x p (a + 1) b = planeSite x p a b + unitVec L p.1.1 := by
  unfold planeSite
  rw [zmod_add_one_nsmul_unitVec]
  abel

theorem planeSite_sub_one_fst {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (x : TorusSite D L) (p : OrientedPair D) (a : ZMod (L p.1.1)) (b : ZMod (L p.1.2)) :
    planeSite x p (a - 1) b = planeSite x p a b - unitVec L p.1.1 := by
  have h := planeSite_add_one_fst x p (a - 1) b
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem planeSite_add_one_snd {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (x : TorusSite D L) (p : OrientedPair D) (a : ZMod (L p.1.1)) (b : ZMod (L p.1.2)) :
    planeSite x p a (b + 1) = planeSite x p a b + unitVec L p.1.2 := by
  unfold planeSite
  rw [zmod_add_one_nsmul_unitVec]
  abel

theorem planeSite_sub_one_snd {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (x : TorusSite D L) (p : OrientedPair D) (a : ZMod (L p.1.1)) (b : ZMod (L p.1.2)) :
    planeSite x p a (b - 1) = planeSite x p a b - unitVec L p.1.2 := by
  have h := planeSite_add_one_snd x p a (b - 1)
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem planeSite_shift_base {D : ℕ} {L : Fin D → ℕ} (x : TorusSite D L) (ρ : Fin D)
    (p : OrientedPair D) (a : ZMod (L p.1.1)) (b : ZMod (L p.1.2)) :
    planeSite (x + unitVec L ρ) p a b = planeSite x p a b + unitVec L ρ := by
  unfold planeSite
  abel

theorem planeSite_eq_base_iff {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (x : TorusSite D L) (p : OrientedPair D) (a : ZMod (L p.1.1)) (b : ZMod (L p.1.2)) :
    planeSite x p a b = x ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h1 := congrFun h p.1.1
    have h2 := congrFun h p.1.2
    have hne12 : p.1.1 ≠ p.1.2 := ne_of_lt p.2
    simp only [planeSite, Pi.add_apply, Pi.smul_apply, unitVec_apply_self,
      unitVec_apply_ne L hne12, unitVec_apply_ne L hne12.symm, smul_zero, add_zero] at h1 h2
    have ha : (a.val : ZMod (L p.1.1)) = a := ZMod.natCast_zmod_val a
    have hb : (b.val : ZMod (L p.1.2)) = b := ZMod.natCast_zmod_val b
    simp only [nsmul_eq_mul, mul_one, ha, hb] at h1 h2
    exact ⟨add_left_cancel (h1.trans (add_zero _).symm),
      add_left_cancel (h2.trans (add_zero _).symm)⟩
  · rintro ⟨rfl, rfl⟩
    exact planeSite_zero_zero x p

/-- Single oriented lattice step from site $z$ along direction `s.1` (`true` for $+\widehat{\rho}$,
`false` for $-\widehat{\rho}$). -/
def stepSite {D : ℕ} {L : Fin D → ℕ} (z : TorusSite D L) (s : Fin D × Bool) : TorusSite D L :=
  if s.2 then z + unitVec L s.1 else z - unitVec L s.1

/-- Sign factor $(-1)^{m_\rho}$ along a single oriented lattice step (`main.tex:200`). -/
def stepFactor {D : ℕ} {L : Fin D → ℕ} (m : LinkField D L) (z : TorusSite D L)
    (s : Fin D × Bool) : ZMod 4 :=
  if s.2 then zmod4Sign (m s.1 z) else zmod4Sign (m s.1 (z - unitVec L s.1))

theorem stepSite_def {D : ℕ} {L : Fin D → ℕ} (z : TorusSite D L) (s : Fin D × Bool) :
    stepSite z s = if s.2 then z + unitVec L s.1 else z - unitVec L s.1 := rfl

theorem stepFactor_def {D : ℕ} {L : Fin D → ℕ} (m : LinkField D L) (z : TorusSite D L)
    (s : Fin D × Bool) :
    stepFactor m z s =
      if s.2 then zmod4Sign (m s.1 z) else zmod4Sign (m s.1 (z - unitVec L s.1)) := rfl

/-- Endpoint of a lattice path `steps` starting at site `z`. -/
def walkEnd {D : ℕ} {L : Fin D → ℕ} (z : TorusSite D L) :
    List (Fin D × Bool) → TorusSite D L
  | [] => z
  | s :: rest => walkEnd (stepSite z s) rest

/-- Parallel-transport weight $\prod (-1)^{m_\rho(z)}$ along a lattice path (`main.tex:200`). -/
def parallelTransport {D : ℕ} {L : Fin D → ℕ} (m : LinkField D L) (z : TorusSite D L) :
    List (Fin D × Bool) → ZMod 4
  | [] => 1
  | s :: rest => stepFactor m z s * parallelTransport m (stepSite z s) rest

@[simp]
theorem walkEnd_nil {D : ℕ} {L : Fin D → ℕ} (z : TorusSite D L) : walkEnd z [] = z := rfl

@[simp]
theorem walkEnd_cons {D : ℕ} {L : Fin D → ℕ} (z : TorusSite D L) (s : Fin D × Bool)
    (rest : List (Fin D × Bool)) :
    walkEnd z (s :: rest) = walkEnd (stepSite z s) rest := rfl

@[simp]
theorem walkEnd_append {D : ℕ} {L : Fin D → ℕ} (z : TorusSite D L)
    (l₁ l₂ : List (Fin D × Bool)) :
    walkEnd z (l₁ ++ l₂) = walkEnd (walkEnd z l₁) l₂ := by
  induction l₁ generalizing z with
  | nil => rfl
  | cons s rest ih => exact ih (stepSite z s)

@[simp]
theorem parallelTransport_nil {D : ℕ} {L : Fin D → ℕ} (m : LinkField D L) (z : TorusSite D L) :
    parallelTransport m z [] = 1 := rfl

@[simp]
theorem parallelTransport_cons {D : ℕ} {L : Fin D → ℕ} (m : LinkField D L) (z : TorusSite D L)
    (s : Fin D × Bool) (rest : List (Fin D × Bool)) :
    parallelTransport m z (s :: rest) =
      stepFactor m z s * parallelTransport m (stepSite z s) rest := rfl

@[simp]
theorem two_mul_parallelTransport_mul {D : ℕ} {L : Fin D → ℕ} (m : LinkField D L)
    (z : TorusSite D L) (steps : List (Fin D × Bool)) (w : ZMod 4) :
    2 * (parallelTransport m z steps * w) = 2 * w := by
  induction steps generalizing z with
  | nil => simp
  | cons s rest ih =>
    rw [parallelTransport_cons, mul_assoc]
    unfold stepFactor
    cases s.2
    · simp only [Bool.false_eq_true, ite_false, two_mul_zmod4Sign_mul]
      exact ih (stepSite z s)
    · simp only [ite_true, two_mul_zmod4Sign_mul]
      exact ih (stepSite z s)

theorem parallelTransport_mul_of_two_mul_eq_zero {D : ℕ} {L : Fin D → ℕ} (m : LinkField D L)
    (z : TorusSite D L) (steps : List (Fin D × Bool)) {w : ZMod 4} (hw : 2 * w = 0) :
    parallelTransport m z steps * w = w := by
  induction steps generalizing z with
  | nil => simp
  | cons s rest ih =>
    rw [parallelTransport_cons, mul_assoc, ih (stepSite z s)]
    unfold stepFactor
    cases s.2
    · exact zmod4Sign_mul_of_two_mul_eq_zero _ _ hw
    · exact zmod4Sign_mul_of_two_mul_eq_zero _ _ hw

/-- Site gauge transformation law for `parallelTransport`. -/
theorem parallelTransport_siteGaugeLink {D : ℕ} {L : Fin D → ℕ}
    (ξ : TorusSite D L → ZMod 4) (m : LinkField D L) (z : TorusSite D L)
    (steps : List (Fin D × Bool)) :
    parallelTransport (siteGaugeLink ξ m) z steps =
      zmod4Sign (ξ z) * zmod4Sign (ξ (walkEnd z steps)) * parallelTransport m z steps := by
  induction steps generalizing z with
  | nil =>
    simp only [parallelTransport_nil, walkEnd_nil, zmod4Sign_mul_self, one_mul]
  | cons s rest ih =>
    rw [parallelTransport_cons, walkEnd_cons, ih (stepSite z s)]
    have hstep : stepFactor (siteGaugeLink ξ m) z s =
        zmod4Sign (ξ z) * zmod4Sign (ξ (stepSite z s)) * stepFactor m z s := by
      rcases s with ⟨ρ, b⟩
      cases b
      · simp only [stepFactor, stepSite, Bool.false_eq_true, ite_false, siteGaugeLink_def,
          sub_add_cancel, zmod4Sign_sub, zmod4Sign_add]
        ring
      · simp only [stepFactor, stepSite, ite_true, siteGaugeLink_def, zmod4Sign_sub, zmod4Sign_add]
        ring
    rw [hstep]
    calc
      zmod4Sign (ξ z) * zmod4Sign (ξ (stepSite z s)) * stepFactor m z s *
          (zmod4Sign (ξ (stepSite z s)) * zmod4Sign (ξ (walkEnd (stepSite z s) rest)) *
            parallelTransport m (stepSite z s) rest) =
        zmod4Sign (ξ z) * zmod4Sign (ξ (walkEnd (stepSite z s) rest)) *
          (zmod4Sign (ξ (stepSite z s)) * zmod4Sign (ξ (stepSite z s))) *
          (stepFactor m z s * parallelTransport m (stepSite z s) rest) := by ring
      _ = zmod4Sign (ξ z) * zmod4Sign (ξ (walkEnd (stepSite z s) rest)) *
          parallelTransport m z (s :: rest) := by
        rw [zmod4Sign_mul_self, mul_one, parallelTransport_cons]

/-- Predicate requiring every step of a walk to lie in directions $\mu$ or $\nu$ of `p`. -/
def IsInPlaneWalk {D : ℕ} (p : OrientedPair D) (steps : List (Fin D × Bool)) : Prop :=
  ∀ s ∈ steps, s.1 = p.1.1 ∨ s.1 = p.1.2

/-- Family of paths inside the $(\mu, \nu)$-plane connecting every site `planeSite x p a b` to the
basepoint `x` (`main.tex:200`). -/
structure PlanePathSystem {D : ℕ} {L : Fin D → ℕ} (x : TorusSite D L) (p : OrientedPair D) where
  /-- Chosen lattice path from `planeSite x p a b` to `x`. -/
  steps : ZMod (L p.1.1) → ZMod (L p.1.2) → List (Fin D × Bool)
  /-- Every step stays within the $(\mu, \nu)$-plane. -/
  in_plane : ∀ a b, IsInPlaneWalk p (steps a b)
  /-- Every path terminates at `x`. -/
  endpoint : ∀ a b, walkEnd (planeSite x p a b) (steps a b) = x

private lemma walkEnd_replicate_false {D : ℕ} {L : Fin D → ℕ} (z : TorusSite D L) (ρ : Fin D)
    (k : ℕ) : walkEnd z (List.replicate k (ρ, false)) = z - k • unitVec L ρ := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, walkEnd_cons, ih]
    simp only [stepSite, Bool.false_eq_true, ite_false, succ_nsmul]
    abel

/-- Canonical rectangular path system in the $(\mu, \nu)$-plane stepping $-b\widehat{\nu}$ then
$-a\widehat{\mu}$ back to $x$. -/
def canonicalPlanePathSystem {D : ℕ} {L : Fin D → ℕ} (x : TorusSite D L)
    (p : OrientedPair D) : PlanePathSystem x p where
  steps a b := List.replicate b.val (p.1.2, false) ++ List.replicate a.val (p.1.1, false)
  in_plane a b s hs := by
    rcases List.mem_append.mp hs with h1 | h2
    · right
      rw [List.eq_of_mem_replicate h1]
    · left
      rw [List.eq_of_mem_replicate h2]
  endpoint a b := by
    rw [walkEnd_append, walkEnd_replicate_false, walkEnd_replicate_false]
    unfold planeSite
    abel

@[simp]
theorem canonicalPlanePathSystem_steps {D : ℕ} {L : Fin D → ℕ} (x : TorusSite D L)
    (p : OrientedPair D) (a : ZMod (L p.1.1)) (b : ZMod (L p.1.2)) :
    (canonicalPlanePathSystem x p).steps a b =
      List.replicate b.val (p.1.2, false) ++ List.replicate a.val (p.1.1, false) := rfl

/-! ### 2. Polyakov Surface Sum $\Sigma_{\mu\nu}(x)$ and Gauge Invariance -/

/-- Weighted surface sum $\Sigma_{\mu\nu}(x)$ over the $(\mu, \nu)$-plane through $x$
(`main.tex:200`). -/
def polyakovSurfaceSum {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (cfg : GaugeConfig D L) (x : TorusSite D L) (p : OrientedPair D)
    (sys : PlanePathSystem x p) : ZMod 4 :=
  ∑ ab : ZMod (L p.1.1) × ZMod (L p.1.2),
    parallelTransport cfg.m (planeSite x p ab.1 ab.2) (sys.steps ab.1 ab.2) *
      cfg.n p (planeSite x p ab.1 ab.2)

/-- Polyakov plane $p_{\mu\nu}(x) = \exp\bigl(\frac{\mathrm{i}\pi}{2} \Sigma_{\mu\nu}(x)\bigr)$
evaluated with path system `sys` (`main.tex:203`). -/
noncomputable def polyakovPlaneWith {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (cfg : GaugeConfig D L) (x : TorusSite D L) (p : OrientedPair D)
    (sys : PlanePathSystem x p) : ℂ :=
  Complex.exp ((Complex.I * Real.pi / 2) * ((polyakovSurfaceSum cfg x p sys).val : ℂ))

/-- Polyakov plane $p_{\mu\nu}(x)$ with canonical rectangular parallel-transport paths. -/
noncomputable def polyakovPlane {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (cfg : GaugeConfig D L) (p : OrientedPair D) (x : TorusSite D L) : ℂ :=
  polyakovPlaneWith cfg x p (canonicalPlanePathSystem x p)

theorem polyakovSurfaceSum_def {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (cfg : GaugeConfig D L) (x : TorusSite D L) (p : OrientedPair D)
    (sys : PlanePathSystem x p) :
    polyakovSurfaceSum cfg x p sys =
      ∑ ab : ZMod (L p.1.1) × ZMod (L p.1.2),
        parallelTransport cfg.m (planeSite x p ab.1 ab.2) (sys.steps ab.1 ab.2) *
          cfg.n p (planeSite x p ab.1 ab.2) := rfl

theorem polyakovPlaneWith_def {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (cfg : GaugeConfig D L) (x : TorusSite D L) (p : OrientedPair D)
    (sys : PlanePathSystem x p) :
    polyakovPlaneWith cfg x p sys =
      Complex.exp ((Complex.I * Real.pi / 2) * ((polyakovSurfaceSum cfg x p sys).val : ℂ)) := rfl

theorem polyakovPlane_def {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (cfg : GaugeConfig D L) (p : OrientedPair D) (x : TorusSite D L) :
    polyakovPlane cfg p x = polyakovPlaneWith cfg x p (canonicalPlanePathSystem x p) := rfl

theorem polyakovPlaneWith_eq_I_pow {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (cfg : GaugeConfig D L) (x : TorusSite D L) (p : OrientedPair D)
    (sys : PlanePathSystem x p) :
    polyakovPlaneWith cfg x p sys = Complex.I ^ (polyakovSurfaceSum cfg x p sys).val := by
  unfold polyakovPlaneWith
  set k : ℕ := (polyakovSurfaceSum cfg x p sys).val
  have hexp : (Complex.I * Real.pi / 2) * (k : ℂ) = (k : ℕ) * (((Real.pi / 2 : ℝ) : ℂ) *
      Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_nat_mul, Complex.exp_mul_I]
  norm_cast
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- The sum of plaquettes $f_{\mu\nu}$ over any closed periodic $(\mu, \nu)$-plane vanishes. -/
theorem sum_plaquette_planeSite_eq_zero {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (m : LinkField D L) (x : TorusSite D L) (p : OrientedPair D) :
    (∑ ab : ZMod (L p.1.1) × ZMod (L p.1.2), plaquette m p (planeSite x p ab.1 ab.2)) = 0 := by
  rw [Fintype.sum_prod_type]
  have hterm : ∀ (a : ZMod (L p.1.1)) (b : ZMod (L p.1.2)),
      plaquette m p (planeSite x p a b) =
        (m p.1.1 (planeSite x p a b) - m p.1.1 (planeSite x p a (b + 1))) +
          (m p.1.2 (planeSite x p (a + 1) b) - m p.1.2 (planeSite x p a b)) := by
    intro a b
    simp_rw [plaquette_def]
    rw [← planeSite_add_one_fst, ← planeSite_add_one_snd]
    ring
  simp only [hterm, Finset.sum_add_distrib]
  have h1 : (∑ a : ZMod (L p.1.1), ∑ b : ZMod (L p.1.2),
      (m p.1.1 (planeSite x p a b) - m p.1.1 (planeSite x p a (b + 1)))) = 0 := by
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [Finset.sum_sub_distrib]
    have hshift : (∑ b : ZMod (L p.1.2), m p.1.1 (planeSite x p a (b + 1))) =
        ∑ b : ZMod (L p.1.2), m p.1.1 (planeSite x p a b) :=
      Fintype.sum_equiv (Equiv.addRight 1) _ _ fun b ↦ rfl
    rw [hshift, sub_self]
  have h2 : (∑ a : ZMod (L p.1.1), ∑ b : ZMod (L p.1.2),
      (m p.1.2 (planeSite x p (a + 1) b) - m p.1.2 (planeSite x p a b))) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [Finset.sum_sub_distrib]
    have hshift : (∑ a : ZMod (L p.1.1), m p.1.2 (planeSite x p (a + 1) b)) =
        ∑ a : ZMod (L p.1.1), m p.1.2 (planeSite x p a b) :=
      Fintype.sum_equiv (Equiv.addRight 1) _ _ fun a ↦ rfl
    rw [hshift, sub_self]
  rw [h1, h2, add_zero]

/-- Under fake flatness, $\Sigma_{\mu\nu}(x)$ is always even (`main.tex:200`). -/
theorem two_mul_polyakovSurfaceSum_of_isFakeFlat {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    {cfg : GaugeConfig D L} (h : IsFakeFlat cfg) (x : TorusSite D L) (p : OrientedPair D)
    (sys : PlanePathSystem x p) :
    2 * polyakovSurfaceSum cfg x p sys = 0 := by
  unfold polyakovSurfaceSum
  rw [Finset.mul_sum]
  have hcongr :
      (∑ ab : ZMod (L p.1.1) × ZMod (L p.1.2),
        2 * (parallelTransport cfg.m (planeSite x p ab.1 ab.2) (sys.steps ab.1 ab.2) *
          cfg.n p (planeSite x p ab.1 ab.2))) =
      ∑ ab : ZMod (L p.1.1) × ZMod (L p.1.2), plaquette cfg.m p (planeSite x p ab.1 ab.2) := by
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [two_mul_parallelTransport_mul, h p _]
  rw [hcongr]
  exact sum_plaquette_planeSite_eq_zero cfg.m x p

/-- Under fake flatness, $p_{\mu\nu}(x) \in \{1, -1\}$. -/
theorem polyakovPlaneWith_eq_one_or_neg_one {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    {cfg : GaugeConfig D L} (h : IsFakeFlat cfg) (x : TorusSite D L) (p : OrientedPair D)
    (sys : PlanePathSystem x p) :
    polyakovPlaneWith cfg x p sys = 1 ∨ polyakovPlaneWith cfg x p sys = -1 := by
  rw [polyakovPlaneWith_eq_I_pow]
  rcases (two_mul_eq_zero_iff _).mp (two_mul_polyakovSurfaceSum_of_isFakeFlat h x p sys) with
    h0 | h2
  · left
    rw [h0]
    simp
  · right
    rw [h2]
    have hv : (2 : ZMod 4).val = 2 := rfl
    rw [hv, Complex.I_sq]

/-- Site gauge invariance of $\Sigma_{\mu\nu}(x)$ under fake flatness (`main.tex:200`). -/
theorem polyakovSurfaceSum_siteGaugeTransform {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (ξ : TorusSite D L → ZMod 4) {cfg : GaugeConfig D L} (h : IsFakeFlat cfg)
    (x : TorusSite D L) (p : OrientedPair D) (sys : PlanePathSystem x p) :
    polyakovSurfaceSum (siteGaugeTransform ξ cfg) x p sys = polyakovSurfaceSum cfg x p sys := by
  have heq : polyakovSurfaceSum (siteGaugeTransform ξ cfg) x p sys =
      zmod4Sign (ξ x) * polyakovSurfaceSum cfg x p sys := by
    unfold polyakovSurfaceSum
    simp_rw [siteGaugeTransform_def]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [parallelTransport_siteGaugeLink, sys.endpoint ab.1 ab.2]
    set y := planeSite x p ab.1 ab.2
    calc
      (zmod4Sign (ξ y) * zmod4Sign (ξ x) * parallelTransport cfg.m y (sys.steps ab.1 ab.2)) *
          (zmod4Sign (ξ y) * cfg.n p y) =
        zmod4Sign (ξ x) * (zmod4Sign (ξ y) * zmod4Sign (ξ y)) *
          (parallelTransport cfg.m y (sys.steps ab.1 ab.2) * cfg.n p y) := by ring
      _ = zmod4Sign (ξ x) * (parallelTransport cfg.m y (sys.steps ab.1 ab.2) * cfg.n p y) := by
        rw [zmod4Sign_mul_self, mul_one]
  rw [heq]
  exact zmod4Sign_mul_of_two_mul_eq_zero (ξ x) _
    (two_mul_polyakovSurfaceSum_of_isFakeFlat h x p sys)

/-- Link gauge invariance of $\Sigma_{\mu\nu}(x)$ (`main.tex:200`). -/
theorem polyakovSurfaceSum_linkGaugeTransform {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    {ψ : LinkField D L} (hψ : IsEvenLinkField ψ) (cfg : GaugeConfig D L)
    (x : TorusSite D L) (p : OrientedPair D) (sys : PlanePathSystem x p) :
    polyakovSurfaceSum (linkGaugeTransform ψ cfg) x p sys = polyakovSurfaceSum cfg x p sys := by
  unfold polyakovSurfaceSum
  simp_rw [linkGaugeTransform_def]
  have hsplit :
      (∑ ab : ZMod (L p.1.1) × ZMod (L p.1.2),
        parallelTransport cfg.m (planeSite x p ab.1 ab.2) (sys.steps ab.1 ab.2) *
          (cfg.n p (planeSite x p ab.1 ab.2) + plaquette ψ p (planeSite x p ab.1 ab.2))) =
      (∑ ab : ZMod (L p.1.1) × ZMod (L p.1.2),
        parallelTransport cfg.m (planeSite x p ab.1 ab.2) (sys.steps ab.1 ab.2) *
          cfg.n p (planeSite x p ab.1 ab.2)) +
      ∑ ab : ZMod (L p.1.1) × ZMod (L p.1.2), plaquette ψ p (planeSite x p ab.1 ab.2) := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    exact parallelTransport_mul_of_two_mul_eq_zero cfg.m _ _
      (two_mul_plaquette_of_isEvenLinkField hψ p _)
  rw [hsplit, sum_plaquette_planeSite_eq_zero, add_zero]

/-! ### 3. Path-Choice Independence Criteria and Charged Path-Dependence Witness -/

/-- When all plaquettes $f_{\mu\nu}(y)$ on the plane vanish, $\Sigma_{\mu\nu}(x)$ reduces to the
unweighted face sum and is independent of the path system (`main.tex:207`). -/
theorem polyakovSurfaceSum_eq_sum_face_of_plaquette_eq_zero {D : ℕ} {L : Fin D → ℕ}
    [∀ μ, NeZero (L μ)] {cfg : GaugeConfig D L} (h : IsFakeFlat cfg) (x : TorusSite D L)
    (p : OrientedPair D)
    (hflat : ∀ (a : ZMod (L p.1.1)) (b : ZMod (L p.1.2)),
      plaquette cfg.m p (planeSite x p a b) = 0)
    (sys : PlanePathSystem x p) :
    polyakovSurfaceSum cfg x p sys =
      ∑ ab : ZMod (L p.1.1) × ZMod (L p.1.2), cfg.n p (planeSite x p ab.1 ab.2) := by
  unfold polyakovSurfaceSum
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  apply parallelTransport_mul_of_two_mul_eq_zero
  rw [h p _, hflat ab.1 ab.2]

theorem polyakovPlaneWith_path_indep_of_plaquette_eq_zero {D : ℕ} {L : Fin D → ℕ}
    [∀ μ, NeZero (L μ)] {cfg : GaugeConfig D L} (h : IsFakeFlat cfg) (x : TorusSite D L)
    (p : OrientedPair D)
    (hflat : ∀ (a : ZMod (L p.1.1)) (b : ZMod (L p.1.2)),
      plaquette cfg.m p (planeSite x p a b) = 0)
    (sys₁ sys₂ : PlanePathSystem x p) :
    polyakovPlaneWith cfg x p sys₁ = polyakovPlaneWith cfg x p sys₂ := by
  unfold polyakovPlaneWith
  rw [polyakovSurfaceSum_eq_sum_face_of_plaquette_eq_zero h x p hflat sys₁,
    polyakovSurfaceSum_eq_sum_face_of_plaquette_eq_zero h x p hflat sys₂]

/-- Integrated mod-2 holonomy potential on the $(\mu, \nu)$-plane from $x$ to
`planeSite x p a b`. -/
def planePotential {D : ℕ} {L : Fin D → ℕ} (m : LinkField D L) (x : TorusSite D L)
    (p : OrientedPair D) (a : ZMod (L p.1.1)) (b : ZMod (L p.1.2)) : ZMod 4 :=
  (∑ i ∈ Finset.range a.val, m p.1.1 (planeSite x p (i : ZMod (L p.1.1)) 0)) +
    ∑ j ∈ Finset.range b.val, m p.1.2 (planeSite x p a (j : ZMod (L p.1.2)))

@[simp]
theorem planePotential_zero_zero {D : ℕ} {L : Fin D → ℕ}
    (m : LinkField D L) (x : TorusSite D L) (p : OrientedPair D) :
    planePotential m x p 0 0 = 0 := by
  simp [planePotential]

private lemma sum_range_planeSite_snd_eq_polyakovSum {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (m : LinkField D L) (x : TorusSite D L) (p : OrientedPair D) (a : ZMod (L p.1.1)) :
    (∑ j ∈ Finset.range (L p.1.2), m p.1.2 (planeSite x p a (j : ZMod (L p.1.2)))) =
      polyakovSum m p.1.2 (planeSite x p a 0) := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [polyakovSum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : ((j : ℕ) : ZMod (L p.1.2)).val = (j : ℕ) := ZMod.val_cast_of_lt j.isLt
  simp [planeSite, hj, add_assoc]

private lemma sum_range_planeSite_fst_eq_polyakovSum {D : ℕ} {L : Fin D → ℕ}
    (m : LinkField D L) (x : TorusSite D L) (p : OrientedPair D) :
    (∑ i ∈ Finset.range (L p.1.1), m p.1.1 (planeSite x p (i : ZMod (L p.1.1)) 0)) =
      polyakovSum m p.1.1 x := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [polyakovSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : ((i : ℕ) : ZMod (L p.1.1)).val = (i : ℕ) := ZMod.val_cast_of_lt i.isLt
  simp [planeSite, hi]

theorem zmod4Sign_planePotential_add_one_snd {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    {m : LinkField D L} (hm : IsFakeFlatLink m) (x : TorusSite D L) (p : OrientedPair D)
    (hQ₂ : topologicalCharge m p.1.2 = 1) (a : ZMod (L p.1.1)) (b : ZMod (L p.1.2)) :
    zmod4Sign (planePotential m x p a (b + 1) - planePotential m x p a b) =
      zmod4Sign (m p.1.2 (planeSite x p a b)) := by
  have hb_lt : b.val < L p.1.2 := ZMod.val_lt b
  by_cases hwrap : b.val + 1 < L p.1.2
  · have hval : (b + 1).val = b.val + 1 := by
      have h1 : (b + 1 : ZMod (L p.1.2)) = ((b.val + 1 : ℕ) : ZMod (L p.1.2)) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [h1, ZMod.val_cast_of_lt hwrap]
    have hdiff : planePotential m x p a (b + 1) - planePotential m x p a b =
        m p.1.2 (planeSite x p a b) := by
      unfold planePotential
      rw [hval, Finset.sum_range_succ, ZMod.natCast_zmod_val]
      ring
    rw [hdiff]
  · have htop : b.val + 1 = L p.1.2 := by omega
    have hb1 : b + 1 = 0 := by
      have h1 : (b + 1 : ZMod (L p.1.2)) = ((b.val + 1 : ℕ) : ZMod (L p.1.2)) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [h1, htop, ZMod.natCast_self]
    have hfull := sum_range_planeSite_snd_eq_polyakovSum m x p a
    have hrange : Finset.range (L p.1.2) = Finset.range (b.val + 1) :=
      congrArg Finset.range htop.symm
    rw [hrange, Finset.sum_range_succ, ZMod.natCast_zmod_val] at hfull
    have hdiff : planePotential m x p a (b + 1) - planePotential m x p a b =
        m p.1.2 (planeSite x p a b) - polyakovSum m p.1.2 (planeSite x p a 0) := by
      rw [hb1]
      unfold planePotential
      simp only [ZMod.val_zero, Finset.range_zero, Finset.sum_empty, add_zero]
      linear_combination -hfull
    rw [hdiff, zmod4Sign_sub,
      zmod4Sign_polyakovSum_eq_one_of_topologicalCharge_eq_one hm hQ₂, mul_one]

theorem zmod4Sign_planePotential_add_one_fst {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    {m : LinkField D L} (hm : IsFakeFlatLink m) (x : TorusSite D L) (p : OrientedPair D)
    (hQ₁ : topologicalCharge m p.1.1 = 1) (a : ZMod (L p.1.1)) (b : ZMod (L p.1.2)) :
    zmod4Sign (planePotential m x p (a + 1) b - planePotential m x p a b) =
      zmod4Sign (m p.1.1 (planeSite x p a b)) := by
  have hind : ∀ k : ℕ, k < L p.1.2 →
      zmod4Sign (planePotential m x p (a + 1) (k : ZMod (L p.1.2)) -
        planePotential m x p a (k : ZMod (L p.1.2))) =
        zmod4Sign (m p.1.1 (planeSite x p a (k : ZMod (L p.1.2)))) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.cast_zero]
      have ha_lt : a.val < L p.1.1 := ZMod.val_lt a
      by_cases hwrap : a.val + 1 < L p.1.1
      · have hval : (a + 1).val = a.val + 1 := by
          have h1 : (a + 1 : ZMod (L p.1.1)) = ((a.val + 1 : ℕ) : ZMod (L p.1.1)) := by
            push_cast
            rw [ZMod.natCast_zmod_val]
          rw [h1, ZMod.val_cast_of_lt hwrap]
        have hdiff : planePotential m x p (a + 1) 0 - planePotential m x p a 0 =
            m p.1.1 (planeSite x p a 0) := by
          unfold planePotential
          simp only [ZMod.val_zero, Finset.range_zero, Finset.sum_empty, add_zero]
          rw [hval, Finset.sum_range_succ, ZMod.natCast_zmod_val]
          ring
        rw [hdiff]
      · have htop : a.val + 1 = L p.1.1 := by omega
        have ha1 : a + 1 = 0 := by
          have h1 : (a + 1 : ZMod (L p.1.1)) = ((a.val + 1 : ℕ) : ZMod (L p.1.1)) := by
            push_cast
            rw [ZMod.natCast_zmod_val]
          rw [h1, htop, ZMod.natCast_self]
        have hfull := sum_range_planeSite_fst_eq_polyakovSum m x p
        have hrange : Finset.range (L p.1.1) = Finset.range (a.val + 1) :=
          congrArg Finset.range htop.symm
        rw [hrange, Finset.sum_range_succ, ZMod.natCast_zmod_val] at hfull
        have hdiff : planePotential m x p (a + 1) 0 - planePotential m x p a 0 =
            m p.1.1 (planeSite x p a 0) - polyakovSum m p.1.1 x := by
          rw [ha1]
          unfold planePotential
          simp only [ZMod.val_zero, Finset.range_zero, Finset.sum_empty, add_zero]
          linear_combination -hfull
        rw [hdiff, zmod4Sign_sub,
          zmod4Sign_polyakovSum_eq_one_of_topologicalCharge_eq_one hm hQ₁, mul_one]
    | succ k ih =>
      have hk_lt : k < L p.1.2 := Nat.lt_of_succ_lt hk
      have ihk := ih hk_lt
      have hvk : ((k : ZMod (L p.1.2))).val = k := ZMod.val_cast_of_lt hk_lt
      have hvk1 : (((k + 1 : ℕ) : ZMod (L p.1.2))).val = k + 1 := ZMod.val_cast_of_lt hk
      have hstep :
          planePotential m x p (a + 1) ((k + 1 : ℕ) : ZMod (L p.1.2)) -
            planePotential m x p a ((k + 1 : ℕ) : ZMod (L p.1.2)) =
          (planePotential m x p (a + 1) (k : ZMod (L p.1.2)) -
            planePotential m x p a (k : ZMod (L p.1.2))) +
          (m p.1.2 (planeSite x p (a + 1) (k : ZMod (L p.1.2))) -
            m p.1.2 (planeSite x p a (k : ZMod (L p.1.2)))) := by
        unfold planePotential
        rw [hvk1, hvk, Finset.sum_range_succ, Finset.sum_range_succ]
        ring
      rw [hstep, zmod4Sign_add, ihk, zmod4Sign_sub]
      have hplaq := hm p (planeSite x p a (k : ZMod (L p.1.2)))
      simp_rw [plaquette_def] at hplaq
      rw [← planeSite_add_one_fst, ← planeSite_add_one_snd] at hplaq
      have hcast1 : (k : ZMod (L p.1.2)) + 1 = ((k + 1 : ℕ) : ZMod (L p.1.2)) := by push_cast; rfl
      rw [hcast1] at hplaq
      have hsign := zmod4Sign_add_eq_of_sub_even hplaq
      rw [zmod4Sign_add, zmod4Sign_add] at hsign
      calc
        zmod4Sign (m p.1.1 (planeSite x p a (k : ZMod (L p.1.2)))) *
            (zmod4Sign (m p.1.2 (planeSite x p (a + 1) (k : ZMod (L p.1.2)))) *
              zmod4Sign (m p.1.2 (planeSite x p a (k : ZMod (L p.1.2))))) =
          (zmod4Sign (m p.1.1 (planeSite x p a (k : ZMod (L p.1.2)))) *
            zmod4Sign (m p.1.2 (planeSite x p (a + 1) (k : ZMod (L p.1.2))))) *
            zmod4Sign (m p.1.2 (planeSite x p a (k : ZMod (L p.1.2)))) := by ring
        _ = zmod4Sign (m p.1.1 (planeSite x p a ((k + 1 : ℕ) : ZMod (L p.1.2)))) *
            (zmod4Sign (m p.1.2 (planeSite x p a (k : ZMod (L p.1.2)))) *
              zmod4Sign (m p.1.2 (planeSite x p a (k : ZMod (L p.1.2))))) := by
          rw [hsign]
          ring
        _ = zmod4Sign (m p.1.1 (planeSite x p a ((k + 1 : ℕ) : ZMod (L p.1.2)))) := by
          rw [zmod4Sign_mul_self, mul_one]
  simpa [ZMod.natCast_zmod_val] using hind b.val (ZMod.val_lt b)

/-- When $Q_\mu = Q_\nu = 1$, every in-plane path from `planeSite x p a b` to `x` has the exact
same parallel-transport factor `zmod4Sign (planePotential m x p a b)`. -/
theorem parallelTransport_eq_zmod4Sign_planePotential {D : ℕ} {L : Fin D → ℕ}
    [∀ μ, NeZero (L μ)] {m : LinkField D L} (hm : IsFakeFlatLink m) (x : TorusSite D L)
    (p : OrientedPair D) (hQ₁ : topologicalCharge m p.1.1 = 1)
    (hQ₂ : topologicalCharge m p.1.2 = 1) (a : ZMod (L p.1.1)) (b : ZMod (L p.1.2))
    (steps : List (Fin D × Bool)) (hin : IsInPlaneWalk p steps)
    (hend : walkEnd (planeSite x p a b) steps = x) :
    parallelTransport m (planeSite x p a b) steps = zmod4Sign (planePotential m x p a b) := by
  have hgen : ∀ (steps : List (Fin D × Bool)) (a : ZMod (L p.1.1)) (b : ZMod (L p.1.2)),
      IsInPlaneWalk p steps →
      ∃ (a' : ZMod (L p.1.1)) (b' : ZMod (L p.1.2)),
        walkEnd (planeSite x p a b) steps = planeSite x p a' b' ∧
          parallelTransport m (planeSite x p a b) steps =
            zmod4Sign (planePotential m x p a b - planePotential m x p a' b') := by
    intro l
    induction l with
    | nil =>
      intro a b _
      refine ⟨a, b, rfl, ?_⟩
      simp
    | cons s rest ih =>
      intro a b hwalk
      have hs : s.1 = p.1.1 ∨ s.1 = p.1.2 := hwalk s List.mem_cons_self
      have hrest : IsInPlaneWalk p rest := fun t ht ↦ hwalk t (List.mem_cons_of_mem s ht)
      have hstep_ex : ∃ (a₁ : ZMod (L p.1.1)) (b₁ : ZMod (L p.1.2)),
          stepSite (planeSite x p a b) s = planeSite x p a₁ b₁ ∧
            stepFactor m (planeSite x p a b) s =
              zmod4Sign (planePotential m x p a b - planePotential m x p a₁ b₁) := by
        rcases s with ⟨ρ, dir⟩
        dsimp only at hs
        rcases hs with hρ1 | hρ2
        · subst hρ1
          cases dir
          · refine ⟨a - 1, b, (planeSite_sub_one_fst x p a b).symm, ?_⟩
            simp only [stepFactor, Bool.false_eq_true, ite_false, ← planeSite_sub_one_fst]
            have h1 := zmod4Sign_planePotential_add_one_fst hm x p hQ₁ (a - 1) b
            rw [sub_add_cancel] at h1
            exact h1.symm
          · refine ⟨a + 1, b, (planeSite_add_one_fst x p a b).symm, ?_⟩
            simp only [stepFactor, ite_true]
            have h1 := zmod4Sign_planePotential_add_one_fst hm x p hQ₁ a b
            rw [← h1, zmod4Sign_sub, zmod4Sign_sub, mul_comm]
        · subst hρ2
          cases dir
          · refine ⟨a, b - 1, (planeSite_sub_one_snd x p a b).symm, ?_⟩
            simp only [stepFactor, Bool.false_eq_true, ite_false, ← planeSite_sub_one_snd]
            have h1 := zmod4Sign_planePotential_add_one_snd hm x p hQ₂ a (b - 1)
            rw [sub_add_cancel] at h1
            exact h1.symm
          · refine ⟨a, b + 1, (planeSite_add_one_snd x p a b).symm, ?_⟩
            simp only [stepFactor, ite_true]
            have h1 := zmod4Sign_planePotential_add_one_snd hm x p hQ₂ a b
            rw [← h1, zmod4Sign_sub, zmod4Sign_sub, mul_comm]
      rcases hstep_ex with ⟨a₁, b₁, hsite, hfac⟩
      rcases ih a₁ b₁ hrest with ⟨a', b', hend', hpt'⟩
      refine ⟨a', b', ?_, ?_⟩
      · rw [walkEnd_cons, hsite, hend']
      · rw [parallelTransport_cons, hsite, hfac, hpt', zmod4Sign_sub, zmod4Sign_sub, zmod4Sign_sub]
        calc
          zmod4Sign (planePotential m x p a b) * zmod4Sign (planePotential m x p a₁ b₁) *
              (zmod4Sign (planePotential m x p a₁ b₁) * zmod4Sign (planePotential m x p a' b')) =
            zmod4Sign (planePotential m x p a b) *
              (zmod4Sign (planePotential m x p a₁ b₁) * zmod4Sign (planePotential m x p a₁ b₁)) *
              zmod4Sign (planePotential m x p a' b') := by ring
          _ = zmod4Sign (planePotential m x p a b) * zmod4Sign (planePotential m x p a' b') := by
            rw [zmod4Sign_mul_self, mul_one]
  rcases hgen steps a b hin with ⟨a', b', hend', hpt'⟩
  rw [hend] at hend'
  rcases (planeSite_eq_base_iff x p a' b').mp hend'.symm with ⟨rfl, rfl⟩
  rw [hpt', planePotential_zero_zero, sub_zero]

/-- When $Q_\mu = Q_\nu = 1$, $p_{\mu\nu}(x)$ is completely independent of the choice of in-plane
paths (`main.tex:207`). -/
theorem polyakovPlaneWith_path_indep_of_trivial_charge {D : ℕ} {L : Fin D → ℕ}
    [∀ μ, NeZero (L μ)] {cfg : GaugeConfig D L} (h : IsFakeFlat cfg) (x : TorusSite D L)
    (p : OrientedPair D) (hQ₁ : topologicalCharge cfg.m p.1.1 = 1)
    (hQ₂ : topologicalCharge cfg.m p.1.2 = 1)
    (sys₁ sys₂ : PlanePathSystem x p) :
    polyakovPlaneWith cfg x p sys₁ = polyakovPlaneWith cfg x p sys₂ := by
  unfold polyakovPlaneWith
  have hsum : polyakovSurfaceSum cfg x p sys₁ = polyakovSurfaceSum cfg x p sys₂ := by
    unfold polyakovSurfaceSum
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [parallelTransport_eq_zmod4Sign_planePotential h.isFakeFlatLink x p hQ₁ hQ₂ ab.1 ab.2
        (sys₁.steps ab.1 ab.2) (sys₁.in_plane ab.1 ab.2) (sys₁.endpoint ab.1 ab.2),
      parallelTransport_eq_zmod4Sign_planePotential h.isFakeFlatLink x p hQ₁ hQ₂ ab.1 ab.2
        (sys₂.steps ab.1 ab.2) (sys₂.in_plane ab.1 ab.2) (sys₂.endpoint ab.1 ab.2)]
  rw [hsum]

/-- Explicit 4D fake-flat witness in sector $Q_0 = -1$ with non-vanishing plaquettes where two
valid in-plane path choices yield opposite signs $+1 \neq -1$ for $p_{01}(0)$ (`main.tex:207`). -/
theorem exists_polyakovPlaneWith_path_dep :
    ∃ (cfg : GaugeConfig 4 (fun _ ↦ 2))
      (sys₁ sys₂ : PlanePathSystem (0 : TorusSite 4 (fun _ ↦ 2))
        (⟨(0, 1), by decide⟩ : OrientedPair 4)),
      IsFakeFlat cfg ∧
        topologicalCharge cfg.m 0 = -1 ∧
        polyakovPlaneWith cfg 0 (⟨(0, 1), by decide⟩ : OrientedPair 4) sys₁ ≠
          polyakovPlaneWith cfg 0 (⟨(0, 1), by decide⟩ : OrientedPair 4) sys₂ := by
  let L4 : Fin 4 → ℕ := fun _ ↦ 2
  let p01 : OrientedPair 4 := ⟨(0, 1), by decide⟩
  let ψ : LinkField 4 L4 := fun μ z ↦ if μ = 1 ∧ z 0 = 1 ∧ z 1 = 0 then 1 else 0
  let cfg_even : GaugeConfig 4 L4 := ⟨fun μ z ↦ 2 * ψ μ z, fun p z ↦ plaquette ψ p z⟩
  let cfg0 : GaugeConfig 4 L4 := chargeReversingMap 0 cfg_even
  have hff_even : IsFakeFlat cfg_even := by
    intro p z
    simp only [cfg_even, plaquette_def]
    ring
  have hff : IsFakeFlat cfg0 := isFakeFlat_chargeReversingMap 0 hff_even
  let sys1 : PlanePathSystem (0 : TorusSite 4 L4) p01 := canonicalPlanePathSystem 0 p01
  let sys2 : PlanePathSystem (0 : TorusSite 4 L4) p01 :=
    { steps := fun a b ↦
        List.replicate b.val (1, false) ++ List.replicate a.val (0, true)
      in_plane := fun a b s hs ↦ by
        rcases List.mem_append.mp hs with h1 | h2
        · right
          rw [List.eq_of_mem_replicate h1]
        · left
          rw [List.eq_of_mem_replicate h2]
      endpoint := fun a b ↦ by
        revert a b
        decide }
  refine ⟨cfg0, sys1, sys2, hff, ?_, ?_⟩
  · have hsum_even : polyakovSum cfg_even.m 0 0 = 0 := by
      simp_rw [polyakovSum_def]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [cfg_even, ψ]
    have hQeven : topologicalCharge cfg_even.m 0 = 1 := by
      simp_rw [topologicalCharge_def, topologicalChargeAt_def]
      rw [polyakovLoop_eq_I_pow, hsum_even]
      simp
    simp only [cfg0, chargeReversingMap_def, topologicalCharge_chargeReversingLink_self, hQeven]
  · change polyakovPlaneWith cfg0 0 p01 sys1 ≠ polyakovPlaneWith cfg0 0 p01 sys2
    rw [polyakovPlaneWith_eq_I_pow, polyakovPlaneWith_eq_I_pow]
    have hs1 : polyakovSurfaceSum cfg0 0 p01 sys1 = 2 := by decide
    have hs2 : polyakovSurfaceSum cfg0 0 p01 sys2 = 0 := by decide
    rw [hs1, hs2]
    have hv0 : (0 : ZMod 4).val = 0 := rfl
    have hv2 : (2 : ZMod 4).val = 2 := rfl
    rw [hv0, hv2, pow_zero, Complex.I_sq]
    norm_num

/-! ### 4. Electric 2-Form Symmetry and Averaged Polyakov Plane $P_{\mu\nu}$ -/

/-- Electric $2$-form symmetry transformation (`main.tex:211-215`):
$m \mapsto m$, $n_{\rho\sigma}(x) \mapsto n_{\rho\sigma}(x) + 2 \delta_{\mu,\rho}
\delta_{\nu,\sigma} \delta_{x_\mu, 0} \delta_{x_\nu, 0}$. -/
def electricTwoFormSym {D : ℕ} {L : Fin D → ℕ} (p : OrientedPair D)
    (cfg : GaugeConfig D L) : GaugeConfig D L where
  m := cfg.m
  n := fun q x ↦ cfg.n q x + if q = p ∧ x p.1.1 = 0 ∧ x p.1.2 = 0 then 2 else 0

@[simp]
theorem electricTwoFormSym_m {D : ℕ} {L : Fin D → ℕ} (p : OrientedPair D)
    (cfg : GaugeConfig D L) : (electricTwoFormSym p cfg).m = cfg.m := rfl

@[simp]
theorem electricTwoFormSym_involutive {D : ℕ} {L : Fin D → ℕ}
    (p : OrientedPair D) (cfg : GaugeConfig D L) :
    electricTwoFormSym p (electricTwoFormSym p cfg) = cfg := by
  apply GaugeConfig.ext
  · rfl
  · funext q x
    simp only [electricTwoFormSym]
    split_ifs with h
    · rw [add_assoc]
      have h22 : (2 : ZMod 4) + 2 = 0 := by decide
      rw [h22, add_zero]
    · rw [add_zero, add_zero]

theorem isFakeFlat_electricTwoFormSym {D : ℕ} {L : Fin D → ℕ}
    (p : OrientedPair D) {cfg : GaugeConfig D L} (h : IsFakeFlat cfg) :
    IsFakeFlat (electricTwoFormSym p cfg) := by
  intro q x
  simp only [electricTwoFormSym, mul_add]
  split_ifs with hcond
  · have h4 : (2 : ZMod 4) * 2 = 0 := by decide
    rw [h4, add_zero]
    exact h q x
  · rw [mul_zero, add_zero]
    exact h q x

@[simp]
theorem cubeObservable_electricTwoFormSym {D : ℕ} {L : Fin D → ℕ}
    (p : OrientedPair D) (cfg : GaugeConfig D L) (t : OrientedTriple D) (x : TorusSite D L) :
    cubeObservable (electricTwoFormSym p cfg) t x = cubeObservable cfg t x := by
  have h13 : t.1.1 < t.1.2.2 := lt_trans t.2.1 t.2.2
  simp_rw [cubeObservable_def]
  unfold electricTwoFormSym
  simp only [mul_add]
  have hshift : ∀ (q : OrientedPair D) (ρ : Fin D), ρ ≠ q.1.1 → ρ ≠ q.1.2 →
      zmod4Sign (cfg.m ρ x) * (if q = p ∧ (x + unitVec L ρ) p.1.1 = 0 ∧
        (x + unitVec L ρ) p.1.2 = 0 then (2 : ZMod 4) else 0) =
      if q = p ∧ x p.1.1 = 0 ∧ x p.1.2 = 0 then (2 : ZMod 4) else 0 := by
    intro q ρ hρ1 hρ2
    by_cases hqp : q = p
    · subst hqp
      have hx1 : (x + unitVec L ρ) q.1.1 = x q.1.1 := by simp [hρ1.symm]
      have hx2 : (x + unitVec L ρ) q.1.2 = x q.1.2 := by simp [hρ2.symm]
      rw [hx1, hx2]
      split_ifs with hx0
      · exact zmod4Sign_mul_of_two_mul_eq_zero _ 2 (by decide)
      · exact mul_zero _
    · simp [hqp]
  rw [hshift t.face12 t.1.2.2 (ne_of_gt h13) (ne_of_gt t.2.2)]
  rw [hshift t.face13 t.1.2.1 (ne_of_gt t.2.1) (ne_of_lt t.2.2)]
  rw [hshift t.face23 t.1.1 (ne_of_lt t.2.1) (ne_of_lt h13)]
  ring

@[simp]
theorem totalAction_electricTwoFormSym {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (J₁ J₂ : ℝ) (p : OrientedPair D) (cfg : GaugeConfig D L) :
    totalAction J₁ J₂ (electricTwoFormSym p cfg) = totalAction J₁ J₂ cfg := by
  simp [totalAction_def, plaquetteAction_def, cubeAction_def]

/-- Electric $2$-form symmetry shifts $\Sigma_{\mu\nu}(x)$ by $2$ and flips the sign of
$p_{\mu\nu}(x)$ (`main.tex:209-216`). -/
@[simp]
theorem polyakovSurfaceSum_electricTwoFormSym_self {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (p : OrientedPair D) (cfg : GaugeConfig D L) (x : TorusSite D L)
    (sys : PlanePathSystem x p) :
    polyakovSurfaceSum (electricTwoFormSym p cfg) x p sys =
      polyakovSurfaceSum cfg x p sys + 2 := by
  unfold polyakovSurfaceSum electricTwoFormSym
  simp only [true_and, mul_add, Finset.sum_add_distrib]
  congr 1
  have h2 : ∀ ab : ZMod (L p.1.1) × ZMod (L p.1.2),
      parallelTransport cfg.m (planeSite x p ab.1 ab.2) (sys.steps ab.1 ab.2) *
        (if (planeSite x p ab.1 ab.2) p.1.1 = 0 ∧ (planeSite x p ab.1 ab.2) p.1.2 = 0 then
          (2 : ZMod 4) else 0) =
      if ab = (-x p.1.1, -x p.1.2) then (2 : ZMod 4) else 0 := by
    intro ⟨a, b⟩
    have hne12 : p.1.1 ≠ p.1.2 := ne_of_lt p.2
    have hc1 : (planeSite x p a b) p.1.1 = x p.1.1 + a := by
      simp only [planeSite, Pi.add_apply, Pi.smul_apply, unitVec_apply_self,
        unitVec_apply_ne L hne12, smul_zero, add_zero]
      simp only [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    have hc2 : (planeSite x p a b) p.1.2 = x p.1.2 + b := by
      simp only [planeSite, Pi.add_apply, Pi.smul_apply, unitVec_apply_self,
        unitVec_apply_ne L hne12.symm, smul_zero, add_zero]
      simp only [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [hc1, hc2]
    have hiff : (x p.1.1 + a = 0 ∧ x p.1.2 + b = 0) ↔ (a, b) = (-x p.1.1, -x p.1.2) := by
      rw [Prod.mk.injEq]
      constructor
      · rintro ⟨ha, hb⟩
        exact ⟨eq_neg_of_add_eq_zero_right ha, eq_neg_of_add_eq_zero_right hb⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨add_neg_cancel (x p.1.1), add_neg_cancel (x p.1.2)⟩
    by_cases hab : (a, b) = (-x p.1.1, -x p.1.2)
    · have hcond : x p.1.1 + a = 0 ∧ x p.1.2 + b = 0 := hiff.mpr hab
      simp only [hcond, hab, and_self, ite_true]
      exact parallelTransport_mul_of_two_mul_eq_zero cfg.m _ _ (by decide)
    · have hcond : ¬(x p.1.1 + a = 0 ∧ x p.1.2 + b = 0) := fun h ↦ hab (hiff.mp h)
      simp [hcond, hab]
  simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

@[simp]
theorem polyakovPlaneWith_electricTwoFormSym_self {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (p : OrientedPair D) (cfg : GaugeConfig D L) (x : TorusSite D L)
    (sys : PlanePathSystem x p) :
    polyakovPlaneWith (electricTwoFormSym p cfg) x p sys = -polyakovPlaneWith cfg x p sys := by
  rw [polyakovPlaneWith_eq_I_pow, polyakovPlaneWith_eq_I_pow,
    polyakovSurfaceSum_electricTwoFormSym_self, I_pow_zmod4_add]
  have hv2 : (2 : ZMod 4).val = 2 := rfl
  rw [hv2, Complex.I_sq]
  ring

@[simp]
theorem polyakovPlane_electricTwoFormSym_self {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (p : OrientedPair D) (cfg : GaugeConfig D L) (x : TorusSite D L) :
    polyakovPlane (electricTwoFormSym p cfg) p x = -polyakovPlane cfg p x :=
  polyakovPlaneWith_electricTwoFormSym_self p cfg x (canonicalPlanePathSystem x p)

@[simp]
theorem polyakovPlane_electricTwoFormSym_ne {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    {p q : OrientedPair D} (h : q ≠ p) (cfg : GaugeConfig D L) (x : TorusSite D L) :
    polyakovPlane (electricTwoFormSym p cfg) q x = polyakovPlane cfg q x := by
  unfold polyakovPlane polyakovPlaneWith
  have hsum : polyakovSurfaceSum (electricTwoFormSym p cfg) x q (canonicalPlanePathSystem x q) =
      polyakovSurfaceSum cfg x q (canonicalPlanePathSystem x q) := by
    unfold polyakovSurfaceSum
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    simp [electricTwoFormSym, h]
  rw [hsum]

/-- Transverse subspace $\{x \mid x_\mu = 0 \wedge x_\nu = 0\}$ perpendicular to $\widehat{\mu}$
and $\widehat{\nu}$ (`main.tex:224`). -/
def TransversePlaneComplement (D : ℕ) (L : Fin D → ℕ) (p : OrientedPair D) : Type :=
  { x : TorusSite D L // x p.1.1 = 0 ∧ x p.1.2 = 0 }

instance instDecidableEqTransversePlaneComplement (D : ℕ) (L : Fin D → ℕ)
    (p : OrientedPair D) : DecidableEq (TransversePlaneComplement D L p) :=
  inferInstanceAs (DecidableEq { x : TorusSite D L // x p.1.1 = 0 ∧ x p.1.2 = 0 })

instance instFintypeTransversePlaneComplement (D : ℕ) (L : Fin D → ℕ) [∀ ν, NeZero (L ν)]
    (p : OrientedPair D) : Fintype (TransversePlaneComplement D L p) :=
  inferInstanceAs (Fintype { x : TorusSite D L // x p.1.1 = 0 ∧ x p.1.2 = 0 })

/-- Equivalence between `TransversePlaneComplement D L p` and coordinates outside `{μ, ν}`. -/
def transversePlaneComplementEquiv {D : ℕ} {L : Fin D → ℕ}
    (p : OrientedPair D) :
    TransversePlaneComplement D L p ≃
      ∀ ρ : { ρ : Fin D // ρ ≠ p.1.1 ∧ ρ ≠ p.1.2 }, ZMod (L ρ.1) where
  toFun x ρ := x.1 ρ.1
  invFun g := ⟨fun ρ ↦
    if h1 : ρ = p.1.1 then 0 else if h2 : ρ = p.1.2 then 0 else g ⟨ρ, ⟨h1, h2⟩⟩,
    by simp [ne_of_gt p.2]⟩
  left_inv x := by
    apply Subtype.ext
    funext ρ
    by_cases h1 : ρ = p.1.1
    · subst h1; simp [x.2.1]
    · by_cases h2 : ρ = p.1.2
      · subst h2; simp [h1, x.2.2]
      · simp [h1, h2]
  right_inv g := by
    funext ⟨ρ, h1, h2⟩
    simp [h1, h2]

/-- The cardinality of `TransversePlaneComplement D L p` equals
$V_\perp = \prod_{\rho \neq \mu, \nu} L_\rho$ (`main.tex:224`). -/
theorem card_transversePlaneComplement {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (p : OrientedPair D) :
    Fintype.card (TransversePlaneComplement D L p) =
      ∏ ρ ∈ (Finset.univ.erase p.1.1).erase p.1.2, L ρ := by
  rw [Fintype.card_congr (transversePlaneComplementEquiv p), Fintype.card_pi]
  simp only [ZMod.card]
  have hsub : (∏ ρ : { ρ : Fin D // ρ ≠ p.1.1 ∧ ρ ≠ p.1.2 }, L ρ.1) =
      ∏ ρ ∈ Finset.univ.filter (fun ρ : Fin D ↦ ρ ≠ p.1.1 ∧ ρ ≠ p.1.2), L ρ :=
    (Finset.prod_subtype (Finset.univ.filter (fun ρ : Fin D ↦ ρ ≠ p.1.1 ∧ ρ ≠ p.1.2))
      (fun _ ↦ by simp) (fun ρ ↦ L ρ)).symm
  rw [hsub]
  congr 1
  ext ρ
  simp [and_comm]

/-- Volume-averaged Polyakov plane $P_{\mu\nu} = \bigl| V_\perp^{-1} \sum_x p_{\mu\nu}(x) \bigr|$
(`main.tex:221`). -/
noncomputable def polyakovPlaneAvg {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (cfg : GaugeConfig D L) (p : OrientedPair D) : ℝ :=
  ‖((Fintype.card (TransversePlaneComplement D L p) : ℕ) : ℂ)⁻¹ *
    ∑ x : TransversePlaneComplement D L p, polyakovPlane cfg p x.1‖

theorem polyakovPlaneAvg_def {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (cfg : GaugeConfig D L) (p : OrientedPair D) :
    polyakovPlaneAvg cfg p =
      ‖((Fintype.card (TransversePlaneComplement D L p) : ℕ) : ℂ)⁻¹ *
        ∑ x : TransversePlaneComplement D L p, polyakovPlane cfg p x.1‖ := rfl

/-! ### 5. Position Constancy of $p_{\mu\nu}(x)$ on Flat Cubes (`main.tex:345`) -/

private lemma zmod4Sign_planePotential_shift_transverse {D : ℕ} {L : Fin D → ℕ}
    [∀ μ, NeZero (L μ)] {m : LinkField D L} (hm : IsFakeFlatLink m) (x : TorusSite D L)
    (p : OrientedPair D) (ρ : Fin D) (hρ1 : ρ ≠ p.1.1) (hρ2 : ρ ≠ p.1.2)
    (a : ZMod (L p.1.1)) (b : ZMod (L p.1.2)) :
    zmod4Sign (m ρ x) * zmod4Sign (planePotential m (x + unitVec L ρ) p a b) =
      zmod4Sign (planePotential m x p a b) * zmod4Sign (m ρ (planeSite x p a b)) := by
  have hp1 : ∀ (y : TorusSite D L) (μ : Fin D), ρ ≠ μ →
      zmod4Sign (m ρ y) * zmod4Sign (m μ (y + unitVec L ρ)) =
        zmod4Sign (m μ y) * zmod4Sign (m ρ (y + unitVec L μ)) := by
    intro y μ hne
    rcases lt_trichotomy ρ μ with hlt | rfl | hgt
    · let q : OrientedPair D := ⟨(ρ, μ), hlt⟩
      have hp := hm q y
      rw [plaquette_def] at hp
      dsimp only [q] at hp
      have hs := zmod4Sign_add_eq_of_sub_even hp
      rw [zmod4Sign_add, zmod4Sign_add] at hs
      rw [hs, mul_comm]
    · exact absurd rfl hne
    · let q : OrientedPair D := ⟨(μ, ρ), hgt⟩
      have hp := hm q y
      rw [plaquette_def] at hp
      dsimp only [q] at hp
      have hs := zmod4Sign_add_eq_of_sub_even hp
      rw [zmod4Sign_add, zmod4Sign_add] at hs
      rw [hs, mul_comm]
  have ha_ind : ∀ k : ℕ, k < L p.1.1 →
      zmod4Sign (m ρ x) *
        zmod4Sign (∑ i ∈ Finset.range k,
          m p.1.1 (planeSite (x + unitVec L ρ) p (i : ZMod (L p.1.1)) 0)) =
      zmod4Sign (∑ i ∈ Finset.range k, m p.1.1 (planeSite x p (i : ZMod (L p.1.1)) 0)) *
        zmod4Sign (m ρ (planeSite x p (k : ZMod (L p.1.1)) 0)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < L p.1.1 := Nat.lt_of_succ_lt hk
      rw [Finset.sum_range_succ, Finset.sum_range_succ, zmod4Sign_add, zmod4Sign_add, ← mul_assoc,
        ih hk_lt, mul_assoc, planeSite_shift_base, hp1 _ p.1.1 hρ1, ← planeSite_add_one_fst]
      have hcast : (k : ZMod (L p.1.1)) + 1 = ((k + 1 : ℕ) : ZMod (L p.1.1)) := by push_cast; rfl
      rw [hcast, mul_assoc]
  have hb_ind : ∀ k : ℕ, k < L p.1.2 →
      zmod4Sign (m ρ (planeSite x p a 0)) *
        zmod4Sign (∑ j ∈ Finset.range k,
          m p.1.2 (planeSite (x + unitVec L ρ) p a (j : ZMod (L p.1.2)))) =
      zmod4Sign (∑ j ∈ Finset.range k, m p.1.2 (planeSite x p a (j : ZMod (L p.1.2)))) *
        zmod4Sign (m ρ (planeSite x p a (k : ZMod (L p.1.2)))) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < L p.1.2 := Nat.lt_of_succ_lt hk
      rw [Finset.sum_range_succ, Finset.sum_range_succ, zmod4Sign_add, zmod4Sign_add, ← mul_assoc,
        ih hk_lt, mul_assoc, planeSite_shift_base, hp1 _ p.1.2 hρ2, ← planeSite_add_one_snd]
      have hcast : (k : ZMod (L p.1.2)) + 1 = ((k + 1 : ℕ) : ZMod (L p.1.2)) := by push_cast; rfl
      rw [hcast, mul_assoc]
  have ha := ha_ind a.val (ZMod.val_lt a)
  have hb := hb_ind b.val (ZMod.val_lt b)
  rw [ZMod.natCast_zmod_val] at ha hb
  unfold planePotential
  rw [zmod4Sign_add, zmod4Sign_add, ← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]

private lemma cube_plane_relation {D : ℕ} {L : Fin D → ℕ}
    {cfg : GaugeConfig D L} (hcubes : ∀ t z, cubeObservable cfg t z = 0)
    (p : OrientedPair D) (ρ : Fin D) (hρ1 : ρ ≠ p.1.1) (hρ2 : ρ ≠ p.1.2) :
    ∃ (q₁ q₂ : OrientedPair D) (s₁ s₂ : ZMod 4),
      (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
      ∀ y : TorusSite D L,
        zmod4Sign (cfg.m ρ y) * cfg.n p (y + unitVec L ρ) - cfg.n p y =
          s₁ * (zmod4Sign (cfg.m p.1.2 y) * cfg.n q₁ (y + unitVec L p.1.2) - cfg.n q₁ y) +
          s₂ * (zmod4Sign (cfg.m p.1.1 y) * cfg.n q₂ (y + unitVec L p.1.1) - cfg.n q₂ y) := by
  let μ := p.1.1
  let ν := p.1.2
  have hμν : μ < ν := p.2
  have hp_eq : (⟨(μ, ν), hμν⟩ : OrientedPair D) = p := Subtype.ext (Prod.ext rfl rfl)
  rcases lt_trichotomy ρ μ with hρμ | rfl | hμρ
  · let t : OrientedTriple D := ⟨(ρ, μ, ν), ⟨hρμ, hμν⟩⟩
    let q₁ : OrientedPair D := t.face12
    let q₂ : OrientedPair D := t.face13
    refine ⟨q₁, q₂, -1, 1, Or.inr rfl, Or.inl rfl, fun y ↦ ?_⟩
    have hc := hcubes t y
    simp_rw [cubeObservable_def] at hc
    have hf23 : t.face23 = p := hp_eq
    rw [hf23] at hc
    change -cfg.n q₁ y + cfg.n q₂ y - cfg.n p y +
        zmod4Sign (cfg.m p.1.2 y) * cfg.n q₁ (y + unitVec L p.1.2) -
        zmod4Sign (cfg.m p.1.1 y) * cfg.n q₂ (y + unitVec L p.1.1) +
        zmod4Sign (cfg.m ρ y) * cfg.n p (y + unitVec L ρ) = 0 at hc
    linear_combination hc
  · exact absurd rfl hρ1
  · rcases lt_trichotomy ρ ν with hρν | rfl | hνρ
    · let t : OrientedTriple D := ⟨(μ, ρ, ν), ⟨hμρ, hρν⟩⟩
      let q₁ : OrientedPair D := t.face12
      let q₂ : OrientedPair D := t.face23
      refine ⟨q₁, q₂, 1, 1, Or.inl rfl, Or.inl rfl, fun y ↦ ?_⟩
      have hc := hcubes t y
      simp_rw [cubeObservable_def] at hc
      have hf13 : t.face13 = p := hp_eq
      rw [hf13] at hc
      change -cfg.n q₁ y + cfg.n p y - cfg.n q₂ y +
          zmod4Sign (cfg.m p.1.2 y) * cfg.n q₁ (y + unitVec L p.1.2) -
          zmod4Sign (cfg.m ρ y) * cfg.n p (y + unitVec L ρ) +
          zmod4Sign (cfg.m p.1.1 y) * cfg.n q₂ (y + unitVec L p.1.1) = 0 at hc
      linear_combination -hc
    · exact absurd rfl hρ2
    · let t : OrientedTriple D := ⟨(μ, ν, ρ), ⟨hμν, hνρ⟩⟩
      let q₁ : OrientedPair D := t.face13
      let q₂ : OrientedPair D := t.face23
      refine ⟨q₁, q₂, 1, -1, Or.inl rfl, Or.inr rfl, fun y ↦ ?_⟩
      have hc := hcubes t y
      simp_rw [cubeObservable_def] at hc
      have hf12 : t.face12 = p := hp_eq
      rw [hf12] at hc
      change -cfg.n p y + cfg.n q₁ y - cfg.n q₂ y +
          zmod4Sign (cfg.m ρ y) * cfg.n p (y + unitVec L ρ) -
          zmod4Sign (cfg.m p.1.2 y) * cfg.n q₁ (y + unitVec L p.1.2) +
          zmod4Sign (cfg.m p.1.1 y) * cfg.n q₂ (y + unitVec L p.1.1) = 0 at hc
      linear_combination hc

/-- On configurations minimizing $S_2$ (`cubeObservable = 0`), the Polyakov surface $p_{\mu\nu}(x)$
is independent of $x$ whenever either all plaquettes vanish ($J_1 = \infty$) or the topological
charges in directions $\mu, \nu$ are trivial ($Q_\mu = Q_\nu = 1$) (`main.tex:345`). -/
theorem polyakovPlane_const_of_cubeObservable_eq_zero {D : ℕ} {L : Fin D → ℕ}
    [∀ μ, NeZero (L μ)] {cfg : GaugeConfig D L} (hff : IsFakeFlat cfg)
    (hcubes : ∀ (t : OrientedTriple D) (z : TorusSite D L), cubeObservable cfg t z = 0)
    (p : OrientedPair D)
    (hcond : (∀ (q : OrientedPair D) (z : TorusSite D L), plaquette cfg.m q z = 0) ∨
      (topologicalCharge cfg.m p.1.1 = 1 ∧ topologicalCharge cfg.m p.1.2 = 1))
    (x y : TorusSite D L) :
    polyakovPlane cfg p x = polyakovPlane cfg p y := by
  unfold polyakovPlane
  rw [polyakovPlaneWith_eq_I_pow, polyakovPlaneWith_eq_I_pow]
  congr 2
  refine torusSite_eq_of_unitVec_invariant
    (fun z ↦ polyakovSurfaceSum cfg z p (canonicalPlanePathSystem z p)) (fun ρ z ↦ ?_) x y
  rcases hcond with hflat | ⟨hQ₁, hQ₂⟩
  · rw [polyakovSurfaceSum_eq_sum_face_of_plaquette_eq_zero hff (z + unitVec L ρ) p
      (fun a b ↦ hflat p _),
      polyakovSurfaceSum_eq_sum_face_of_plaquette_eq_zero hff z p (fun a b ↦ hflat p _)]
    have heven_n : ∀ (q : OrientedPair D) (w : TorusSite D L), 2 * cfg.n q w = 0 := by
      intro q w
      rw [hff q w, hflat q w]
    by_cases hρ1 : ρ = p.1.1
    · subst hρ1
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hshift : ∀ a : ZMod (L p.1.1),
          (∑ b : ZMod (L p.1.2), cfg.n p (planeSite (z + unitVec L p.1.1) p a b)) =
          ∑ b : ZMod (L p.1.2), cfg.n p (planeSite z p (a + 1) b) := by
        intro a
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [planeSite_shift_base, ← planeSite_add_one_fst]
      simp only [hshift]
      exact Fintype.sum_equiv (Equiv.addRight 1) _ _ fun a ↦ rfl
    · by_cases hρ2 : ρ = p.1.2
      · subst hρ2
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hshift : ∀ b : ZMod (L p.1.2),
            cfg.n p (planeSite (z + unitVec L p.1.2) p a b) =
              cfg.n p (planeSite z p a (b + 1)) := by
          intro b
          rw [planeSite_shift_base, ← planeSite_add_one_snd]
        simp only [hshift]
        exact Fintype.sum_equiv (Equiv.addRight 1) _ _ fun b ↦ rfl
      · rcases cube_plane_relation hcubes p ρ hρ1 hρ2 with ⟨q₁, q₂, s₁, s₂, _, _, hrel⟩
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
        have hstep : ∀ ab : ZMod (L p.1.1) × ZMod (L p.1.2),
            cfg.n p (planeSite (z + unitVec L ρ) p ab.1 ab.2) -
              cfg.n p (planeSite z p ab.1 ab.2) =
            s₁ * (cfg.n q₁ (planeSite z p ab.1 (ab.2 + 1)) -
              cfg.n q₁ (planeSite z p ab.1 ab.2)) +
            s₂ * (cfg.n q₂ (planeSite z p (ab.1 + 1) ab.2) -
              cfg.n q₂ (planeSite z p ab.1 ab.2)) := by
          intro ⟨a, b⟩
          have hr := hrel (planeSite z p a b)
          rw [zmod4Sign_mul_of_two_mul_eq_zero _ _ (heven_n p _),
            zmod4Sign_mul_of_two_mul_eq_zero _ _ (heven_n q₁ _),
            zmod4Sign_mul_of_two_mul_eq_zero _ _ (heven_n q₂ _),
            ← planeSite_shift_base, ← planeSite_add_one_snd, ← planeSite_add_one_fst] at hr
          exact hr
        simp only [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
        have ht1 : (∑ ab : ZMod (L p.1.1) × ZMod (L p.1.2),
            (cfg.n q₁ (planeSite z p ab.1 (ab.2 + 1)) -
              cfg.n q₁ (planeSite z p ab.1 ab.2))) = 0 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          rw [Finset.sum_sub_distrib]
          have hs : (∑ b : ZMod (L p.1.2), cfg.n q₁ (planeSite z p a (b + 1))) =
              ∑ b : ZMod (L p.1.2), cfg.n q₁ (planeSite z p a b) :=
            Fintype.sum_equiv (Equiv.addRight 1) _ _ fun b ↦ rfl
          rw [hs, sub_self]
        have ht2 : (∑ ab : ZMod (L p.1.1) × ZMod (L p.1.2),
            (cfg.n q₂ (planeSite z p (ab.1 + 1) ab.2) -
              cfg.n q₂ (planeSite z p ab.1 ab.2))) = 0 := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          rw [Finset.sum_sub_distrib]
          have hs : (∑ a : ZMod (L p.1.1), cfg.n q₂ (planeSite z p (a + 1) b)) =
              ∑ a : ZMod (L p.1.1), cfg.n q₂ (planeSite z p a b) :=
            Fintype.sum_equiv (Equiv.addRight 1) _ _ fun a ↦ rfl
          rw [hs, sub_self]
        rw [ht1, ht2, mul_zero, mul_zero, add_zero]
  · have hsum_pot : ∀ w : TorusSite D L,
        polyakovSurfaceSum cfg w p (canonicalPlanePathSystem w p) =
          ∑ ab : ZMod (L p.1.1) × ZMod (L p.1.2),
            zmod4Sign (planePotential cfg.m w p ab.1 ab.2) * cfg.n p (planeSite w p ab.1 ab.2) := by
      intro w
      unfold polyakovSurfaceSum
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      rw [parallelTransport_eq_zmod4Sign_planePotential hff.isFakeFlatLink w p hQ₁ hQ₂ ab.1 ab.2
        ((canonicalPlanePathSystem w p).steps ab.1 ab.2)
        ((canonicalPlanePathSystem w p).in_plane ab.1 ab.2)
        ((canonicalPlanePathSystem w p).endpoint ab.1 ab.2)]
    have heven_w : ∀ w : TorusSite D L,
        2 * polyakovSurfaceSum cfg w p (canonicalPlanePathSystem w p) = 0 :=
      fun w ↦ two_mul_polyakovSurfaceSum_of_isFakeFlat hff w p (canonicalPlanePathSystem w p)
    by_cases hρ1 : ρ = p.1.1
    · subst hρ1
      have hmul : zmod4Sign (cfg.m p.1.1 z) *
          polyakovSurfaceSum cfg (z + unitVec L p.1.1) p
            (canonicalPlanePathSystem (z + unitVec L p.1.1) p) =
          polyakovSurfaceSum cfg z p (canonicalPlanePathSystem z p) := by
        rw [hsum_pot (z + unitVec L p.1.1), hsum_pot z, Finset.mul_sum,
          Fintype.sum_prod_type, Fintype.sum_prod_type]
        have hterm : ∀ (a : ZMod (L p.1.1)) (b : ZMod (L p.1.2)),
            zmod4Sign (cfg.m p.1.1 z) *
              (zmod4Sign (planePotential cfg.m (z + unitVec L p.1.1) p a b) *
                cfg.n p (planeSite (z + unitVec L p.1.1) p a b)) =
            zmod4Sign (planePotential cfg.m z p (a + 1) b) *
              cfg.n p (planeSite z p (a + 1) b) := by
          intro a b
          have hsh : planeSite (z + unitVec L p.1.1) p a b = planeSite z p (a + 1) b := by
            rw [planeSite_shift_base, ← planeSite_add_one_fst]
          rw [hsh]
          let l_shift :=
            (canonicalPlanePathSystem (z + unitVec L p.1.1) p).steps a b ++ [(p.1.1, false)]
          have hin_s : IsInPlaneWalk p l_shift := by
            intro s hs
            rcases List.mem_append.mp hs with h1 | h2
            · exact (canonicalPlanePathSystem (z + unitVec L p.1.1) p).in_plane a b s h1
            · left
              simp only [List.mem_singleton] at h2
              rw [h2]
          have hend_s : walkEnd (planeSite z p (a + 1) b) l_shift = z := by
            rw [← hsh]
            simp only [l_shift, walkEnd_append,
              (canonicalPlanePathSystem (z + unitVec L p.1.1) p).endpoint a b,
              walkEnd_cons, walkEnd_nil, stepSite, Bool.false_eq_true, ite_false,
              add_sub_cancel_right]
          have hpt_s := parallelTransport_eq_zmod4Sign_planePotential hff.isFakeFlatLink z p
            hQ₁ hQ₂ (a + 1) b l_shift hin_s hend_s
          have hpt_app : parallelTransport cfg.m (planeSite z p (a + 1) b) l_shift =
              zmod4Sign (planePotential cfg.m (z + unitVec L p.1.1) p a b) *
                zmod4Sign (cfg.m p.1.1 z) := by
            rw [← hsh]
            have h1 : ∀ (w : TorusSite D L) (l : List (Fin D × Bool)),
                parallelTransport cfg.m w (l ++ [(p.1.1, false)]) =
                  parallelTransport cfg.m w l * stepFactor cfg.m (walkEnd w l) (p.1.1, false) := by
              intro w l
              induction l generalizing w with
              | nil => simp
              | cons s rest ih =>
                rw [List.cons_append, parallelTransport_cons, walkEnd_cons, ih,
                  parallelTransport_cons, mul_assoc]
            rw [h1, (canonicalPlanePathSystem (z + unitVec L p.1.1) p).endpoint a b,
              parallelTransport_eq_zmod4Sign_planePotential hff.isFakeFlatLink
                (z + unitVec L p.1.1) p hQ₁ hQ₂ a b _
                ((canonicalPlanePathSystem (z + unitVec L p.1.1) p).in_plane a b)
                ((canonicalPlanePathSystem (z + unitVec L p.1.1) p).endpoint a b)]
            simp [stepFactor]
          rw [← hpt_s, hpt_app]
          ring
        simp only [hterm]
        exact Fintype.sum_equiv (Equiv.addRight 1) _ _ fun a ↦ rfl
      rw [← hmul, zmod4Sign_mul_of_two_mul_eq_zero _ _ (heven_w _)]
    · by_cases hρ2 : ρ = p.1.2
      · subst hρ2
        have hmul : zmod4Sign (cfg.m p.1.2 z) *
            polyakovSurfaceSum cfg (z + unitVec L p.1.2) p
              (canonicalPlanePathSystem (z + unitVec L p.1.2) p) =
            polyakovSurfaceSum cfg z p (canonicalPlanePathSystem z p) := by
          rw [hsum_pot (z + unitVec L p.1.2), hsum_pot z, Finset.mul_sum,
            Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hterm : ∀ b : ZMod (L p.1.2),
              zmod4Sign (cfg.m p.1.2 z) *
                (zmod4Sign (planePotential cfg.m (z + unitVec L p.1.2) p a b) *
                  cfg.n p (planeSite (z + unitVec L p.1.2) p a b)) =
              zmod4Sign (planePotential cfg.m z p a (b + 1)) *
                cfg.n p (planeSite z p a (b + 1)) := by
            intro b
            have hsh : planeSite (z + unitVec L p.1.2) p a b = planeSite z p a (b + 1) := by
              rw [planeSite_shift_base, ← planeSite_add_one_snd]
            rw [hsh]
            let l_shift :=
              (canonicalPlanePathSystem (z + unitVec L p.1.2) p).steps a b ++ [(p.1.2, false)]
            have hin_s : IsInPlaneWalk p l_shift := by
              intro s hs
              rcases List.mem_append.mp hs with h1 | h2
              · exact (canonicalPlanePathSystem (z + unitVec L p.1.2) p).in_plane a b s h1
              · right
                simp only [List.mem_singleton] at h2
                rw [h2]
            have hend_s : walkEnd (planeSite z p a (b + 1)) l_shift = z := by
              rw [← hsh]
              simp only [l_shift, walkEnd_append,
                (canonicalPlanePathSystem (z + unitVec L p.1.2) p).endpoint a b,
                walkEnd_cons, walkEnd_nil, stepSite, Bool.false_eq_true, ite_false,
                add_sub_cancel_right]
            have hpt_s := parallelTransport_eq_zmod4Sign_planePotential hff.isFakeFlatLink z p
              hQ₁ hQ₂ a (b + 1) l_shift hin_s hend_s
            have hpt_app : parallelTransport cfg.m (planeSite z p a (b + 1)) l_shift =
                zmod4Sign (planePotential cfg.m (z + unitVec L p.1.2) p a b) *
                  zmod4Sign (cfg.m p.1.2 z) := by
              rw [← hsh]
              have h1 : ∀ (w : TorusSite D L) (l : List (Fin D × Bool)),
                  parallelTransport cfg.m w (l ++ [(p.1.2, false)]) =
                    parallelTransport cfg.m w l *
                      stepFactor cfg.m (walkEnd w l) (p.1.2, false) := by
                intro w l
                induction l generalizing w with
                | nil => simp
                | cons s rest ih =>
                  rw [List.cons_append, parallelTransport_cons, walkEnd_cons, ih,
                    parallelTransport_cons, mul_assoc]
              rw [h1, (canonicalPlanePathSystem (z + unitVec L p.1.2) p).endpoint a b,
                parallelTransport_eq_zmod4Sign_planePotential hff.isFakeFlatLink
                  (z + unitVec L p.1.2) p hQ₁ hQ₂ a b _
                  ((canonicalPlanePathSystem (z + unitVec L p.1.2) p).in_plane a b)
                  ((canonicalPlanePathSystem (z + unitVec L p.1.2) p).endpoint a b)]
              simp [stepFactor]
            rw [← hpt_s, hpt_app]
            ring
          simp only [hterm]
          exact Fintype.sum_equiv (Equiv.addRight 1) _ _ fun b ↦ rfl
        rw [← hmul, zmod4Sign_mul_of_two_mul_eq_zero _ _ (heven_w _)]
      · rcases cube_plane_relation hcubes p ρ hρ1 hρ2 with ⟨q₁, q₂, s₁, s₂, _, _, hrel⟩
        have hdiff : zmod4Sign (cfg.m ρ z) *
            polyakovSurfaceSum cfg (z + unitVec L ρ) p
              (canonicalPlanePathSystem (z + unitVec L ρ) p) -
            polyakovSurfaceSum cfg z p (canonicalPlanePathSystem z p) = 0 := by
          rw [hsum_pot (z + unitVec L ρ), hsum_pot z, Finset.mul_sum, ← Finset.sum_sub_distrib]
          have hterm : ∀ ab : ZMod (L p.1.1) × ZMod (L p.1.2),
              zmod4Sign (cfg.m ρ z) *
                (zmod4Sign (planePotential cfg.m (z + unitVec L ρ) p ab.1 ab.2) *
                  cfg.n p (planeSite (z + unitVec L ρ) p ab.1 ab.2)) -
                zmod4Sign (planePotential cfg.m z p ab.1 ab.2) *
                  cfg.n p (planeSite z p ab.1 ab.2) =
              s₁ * (zmod4Sign (planePotential cfg.m z p ab.1 (ab.2 + 1)) *
                  cfg.n q₁ (planeSite z p ab.1 (ab.2 + 1)) -
                zmod4Sign (planePotential cfg.m z p ab.1 ab.2) *
                  cfg.n q₁ (planeSite z p ab.1 ab.2)) +
              s₂ * (zmod4Sign (planePotential cfg.m z p (ab.1 + 1) ab.2) *
                  cfg.n q₂ (planeSite z p (ab.1 + 1) ab.2) -
                zmod4Sign (planePotential cfg.m z p ab.1 ab.2) *
                  cfg.n q₂ (planeSite z p ab.1 ab.2)) := by
            intro ⟨a, b⟩
            have htr := zmod4Sign_planePotential_shift_transverse hff.isFakeFlatLink z p ρ
              hρ1 hρ2 a b
            have hp1_step : zmod4Sign (planePotential cfg.m z p (a + 1) b) =
                zmod4Sign (planePotential cfg.m z p a b) *
                  zmod4Sign (cfg.m p.1.1 (planeSite z p a b)) := by
              have h1 := zmod4Sign_planePotential_add_one_fst hff.isFakeFlatLink z p hQ₁ a b
              rw [zmod4Sign_sub] at h1
              calc
                zmod4Sign (planePotential cfg.m z p (a + 1) b) =
                  zmod4Sign (planePotential cfg.m z p (a + 1) b) *
                    (zmod4Sign (planePotential cfg.m z p a b) *
                      zmod4Sign (planePotential cfg.m z p a b)) := by
                  rw [zmod4Sign_mul_self, mul_one]
                _ = zmod4Sign (planePotential cfg.m z p a b) *
                    (zmod4Sign (planePotential cfg.m z p (a + 1) b) *
                      zmod4Sign (planePotential cfg.m z p a b)) := by ring
                _ = zmod4Sign (planePotential cfg.m z p a b) *
                    zmod4Sign (cfg.m p.1.1 (planeSite z p a b)) := by rw [h1]
            have hp2_step : zmod4Sign (planePotential cfg.m z p a (b + 1)) =
                zmod4Sign (planePotential cfg.m z p a b) *
                  zmod4Sign (cfg.m p.1.2 (planeSite z p a b)) := by
              have h1 := zmod4Sign_planePotential_add_one_snd hff.isFakeFlatLink z p hQ₂ a b
              rw [zmod4Sign_sub] at h1
              calc
                zmod4Sign (planePotential cfg.m z p a (b + 1)) =
                  zmod4Sign (planePotential cfg.m z p a (b + 1)) *
                    (zmod4Sign (planePotential cfg.m z p a b) *
                      zmod4Sign (planePotential cfg.m z p a b)) := by
                  rw [zmod4Sign_mul_self, mul_one]
                _ = zmod4Sign (planePotential cfg.m z p a b) *
                    (zmod4Sign (planePotential cfg.m z p a (b + 1)) *
                      zmod4Sign (planePotential cfg.m z p a b)) := by ring
                _ = zmod4Sign (planePotential cfg.m z p a b) *
                    zmod4Sign (cfg.m p.1.2 (planeSite z p a b)) := by rw [h1]
            have hr := congrArg (zmod4Sign (planePotential cfg.m z p a b) * ·)
              (hrel (planeSite z p a b))
            rw [← mul_assoc, htr, planeSite_shift_base]
            rw [hp1_step, hp2_step, planeSite_add_one_fst, planeSite_add_one_snd]
            linear_combination hr
          simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
          have ht1 : (∑ ab : ZMod (L p.1.1) × ZMod (L p.1.2),
              (zmod4Sign (planePotential cfg.m z p ab.1 (ab.2 + 1)) *
                  cfg.n q₁ (planeSite z p ab.1 (ab.2 + 1)) -
                zmod4Sign (planePotential cfg.m z p ab.1 ab.2) *
                  cfg.n q₁ (planeSite z p ab.1 ab.2))) = 0 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_eq_zero fun a _ ↦ ?_
            rw [Finset.sum_sub_distrib]
            have hs : (∑ b : ZMod (L p.1.2),
                zmod4Sign (planePotential cfg.m z p a (b + 1)) *
                  cfg.n q₁ (planeSite z p a (b + 1))) =
                ∑ b : ZMod (L p.1.2),
                  zmod4Sign (planePotential cfg.m z p a b) * cfg.n q₁ (planeSite z p a b) :=
              Fintype.sum_equiv (Equiv.addRight 1) _ _ fun b ↦ rfl
            rw [hs, sub_self]
          have ht2 : (∑ ab : ZMod (L p.1.1) × ZMod (L p.1.2),
              (zmod4Sign (planePotential cfg.m z p (ab.1 + 1) ab.2) *
                  cfg.n q₂ (planeSite z p (ab.1 + 1) ab.2) -
                zmod4Sign (planePotential cfg.m z p ab.1 ab.2) *
                  cfg.n q₂ (planeSite z p ab.1 ab.2))) = 0 := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            rw [Finset.sum_sub_distrib]
            have hs : (∑ a : ZMod (L p.1.1),
                zmod4Sign (planePotential cfg.m z p (a + 1) b) *
                  cfg.n q₂ (planeSite z p (a + 1) b)) =
                ∑ a : ZMod (L p.1.1),
                  zmod4Sign (planePotential cfg.m z p a b) * cfg.n q₂ (planeSite z p a b) :=
              Fintype.sum_equiv (Equiv.addRight 1) _ _ fun a ↦ rfl
            rw [hs, sub_self]
          rw [ht1, ht2, mul_zero, mul_zero, add_zero]
        rw [zmod4Sign_mul_of_two_mul_eq_zero _ _ (heven_w _)] at hdiff
        exact sub_eq_zero.mp hdiff

end Papers.arxiv_2105_05671
