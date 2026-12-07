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

public import Papers.arxiv_2105_05671.PolyakovSurface

/-!
# Constraint-Preserving Local Moves and Topological Sector Transitivity

This module formalizes the first half of Section 2.3 (`\label{reduction}`, `main.tex:229-250`) of
`arXiv:2105.05671v2`:
constraint-preserving link moves and face moves,
preservation of fake flatness and topological charge sectors, invariance of all elementary cube
observables $g_{\mu\nu\rho}(x)$ under link moves, group laws and commutativity of link and face
moves, decomposition into single-cell local moves (`singleLinkMove` and `singleFaceMove`), exact
mod-$2$ coboundary integration on the $D$-torus (`torusPotential`), transitivity of local moves on
each fixed-link-parity slice, and transitivity of local moves together with site gauge
transformations on every topological charge sector (`main.tex:249`).

## Main declarations

- `linkMove`, `faceMove`, `singleLinkMove`, `singleFaceMove`: constraint-preserving moves and
  their group / single-cell decomposition laws.
- `isFakeFlat_linkMove`, `cubeObservable_linkMove`, `sectorOfLink_linkMove`: fake-flatness
  preservation, cube-observable invariance, and topological-sector preservation.
- `torusPotential`, `two_mul_sub_torusPotential_coboundary`: discrete mod-$2$ Poincaré lemma for
  flat $\mathbb{Z}_2$ $1$-cocycles with trivial holonomies on the $D$-torus.
- `exists_moves_of_eq_link_mod_two`, `exists_gauge_and_moves_of_eq_sector`: transitivity of
  `linkMove` + `faceMove` on fixed-link-parity slices, and transitivity with `siteGaugeTransform`
  on full topological charge sectors.

## Source correspondence

- `main.tex:229-250`, `\label{eq:n_chi_move}`: `linkMove`, `faceMove`,
  `isFakeFlat_linkMove`, `linkMove_eq_linkGaugeTransform_of_even`, `cubeObservable_linkMove`,
  `linkMove_add`, `faceMove_add`, `linkMove_faceMove_comm`, `linkMove_eq_foldl_singleLinkMove`,
  `faceMove_eq_foldl_singleFaceMove`, `exists_gauge_and_moves_of_eq_sector`.

## Formalization Notes

None in `main.tex:229-250`. (See `MonteCarlo.lean` and `Counterexamples.lean` for the link-parity
invariant when site gauge transformations are omitted in `main.tex:382`.)
-/

@[expose] public section

namespace Papers.arxiv_2105_05671

/-! ### 1. Decidability Instances and Constraint-Preserving Link and Face Moves -/

/-- Predicate characterizing face-move parameters $\chi_{\mu\nu}(x) \in \{0, 2\}$
(`main.tex:245`). -/
def IsEvenFaceField {D : ℕ} {L : Fin D → ℕ} (χ : FaceField D L) : Prop :=
  ∀ (p : OrientedPair D) (x : TorusSite D L), 2 * χ p x = 0

instance instDecidablePredIsFakeFlat {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)] :
    DecidablePred (IsFakeFlat (D := D) (L := L)) :=
  fun cfg ↦ decidable_of_iff' _ (isFakeFlat_iff cfg)

instance instDecidablePredIsFakeFlatLink {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)] :
    DecidablePred (IsFakeFlatLink (D := D) (L := L)) :=
  fun m ↦ decidable_of_iff' _ (isFakeFlatLink_iff m)

instance instDecidablePredIsEvenLinkField {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)] :
    DecidablePred (IsEvenLinkField (D := D) (L := L)) :=
  fun ψ ↦ decidable_of_iff' _ (isEvenLinkField_iff ψ)

instance instDecidablePredIsEvenFaceField {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)] :
    DecidablePred (IsEvenFaceField (D := D) (L := L)) := by
  intro χ
  unfold IsEvenFaceField
  infer_instance

/-- Face shift of `linkMove` (`main.tex:233-234`). -/
def linkMoveFaceShift {D : ℕ} {L : Fin D → ℕ} (m ψ : LinkField D L) (p : OrientedPair D)
    (x : TorusSite D L) : ZMod 4 :=
  zmod4Sign (m p.1.1 x) * ψ p.1.1 x +
    zmod4Sign (m p.1.1 (x + unitVec L p.1.2) + m p.1.2 x) * ψ p.1.2 (x + unitVec L p.1.1) -
    zmod4Sign (m p.1.1 (x + unitVec L p.1.2) + m p.1.2 x) * ψ p.1.1 (x + unitVec L p.1.2) -
    zmod4Sign (m p.1.2 x) * ψ p.1.2 x

/-- Constraint-preserving link move (`main.tex:231-235`). -/
def linkMove {D : ℕ} {L : Fin D → ℕ} (ψ : LinkField D L) (cfg : GaugeConfig D L) :
    GaugeConfig D L where
  m := fun μ x ↦ cfg.m μ x + 2 * ψ μ x
  n := fun p x ↦ cfg.n p x + linkMoveFaceShift cfg.m ψ p x

theorem linkMoveFaceShift_def {D : ℕ} {L : Fin D → ℕ} (m ψ : LinkField D L) (p : OrientedPair D)
    (x : TorusSite D L) :
    linkMoveFaceShift m ψ p x =
      zmod4Sign (m p.1.1 x) * ψ p.1.1 x +
        zmod4Sign (m p.1.1 (x + unitVec L p.1.2) + m p.1.2 x) * ψ p.1.2 (x + unitVec L p.1.1) -
        zmod4Sign (m p.1.1 (x + unitVec L p.1.2) + m p.1.2 x) * ψ p.1.1 (x + unitVec L p.1.2) -
        zmod4Sign (m p.1.2 x) * ψ p.1.2 x := rfl

theorem linkMove_def {D : ℕ} {L : Fin D → ℕ} (ψ : LinkField D L) (cfg : GaugeConfig D L) :
    linkMove ψ cfg =
      ⟨fun μ x ↦ cfg.m μ x + 2 * ψ μ x, fun p x ↦ cfg.n p x + linkMoveFaceShift cfg.m ψ p x⟩ :=
  rfl

@[simp]
theorem linkMove_m {D : ℕ} {L : Fin D → ℕ} (ψ : LinkField D L) (cfg : GaugeConfig D L) :
    (linkMove ψ cfg).m = fun μ x ↦ cfg.m μ x + 2 * ψ μ x := rfl

@[simp]
theorem linkMove_zero {D : ℕ} {L : Fin D → ℕ} (cfg : GaugeConfig D L) :
    linkMove 0 cfg = cfg := by
  apply GaugeConfig.ext
  · funext μ x
    simp [linkMove]
  · funext p x
    simp [linkMove, linkMoveFaceShift]

/-- Group composition law for `linkMove` (`main.tex:247`). -/
theorem linkMove_add {D : ℕ} {L : Fin D → ℕ} (ψ₁ ψ₂ : LinkField D L) (cfg : GaugeConfig D L) :
    linkMove (ψ₁ + ψ₂) cfg = linkMove ψ₂ (linkMove ψ₁ cfg) := by
  apply GaugeConfig.ext
  · funext μ x
    simp only [linkMove, Pi.add_apply]
    ring
  · funext p x
    have hsign : ∀ (ν : Fin D) (z : TorusSite D L),
        zmod4Sign ((linkMove ψ₁ cfg).m ν z) = zmod4Sign (cfg.m ν z) :=
      fun ν z ↦ zmod4Sign_add_two_mul (cfg.m ν z) (ψ₁ ν z)
    have hsign2 : ∀ (α β : Fin D) (z₁ z₂ : TorusSite D L),
        zmod4Sign ((linkMove ψ₁ cfg).m α z₁ + (linkMove ψ₁ cfg).m β z₂) =
          zmod4Sign (cfg.m α z₁ + cfg.m β z₂) := by
      intro α β z₁ z₂
      rw [zmod4Sign_add, hsign, hsign, ← zmod4Sign_add]
    change cfg.n p x + linkMoveFaceShift cfg.m (ψ₁ + ψ₂) p x =
      (cfg.n p x + linkMoveFaceShift cfg.m ψ₁ p x) +
        linkMoveFaceShift (linkMove ψ₁ cfg).m ψ₂ p x
    simp only [linkMoveFaceShift, Pi.add_apply, hsign, hsign2]
    ring

@[simp]
theorem linkMove_neg_cancel {D : ℕ} {L : Fin D → ℕ} (ψ : LinkField D L) (cfg : GaugeConfig D L) :
    linkMove (-ψ) (linkMove ψ cfg) = cfg := by
  rw [← linkMove_add, add_neg_cancel, linkMove_zero]

/-- Link moves preserve the fake-flatness constraint (`main.tex:229`). -/
theorem isFakeFlat_linkMove {D : ℕ} {L : Fin D → ℕ} (ψ : LinkField D L) {cfg : GaugeConfig D L}
    (h : IsFakeFlat cfg) :
    IsFakeFlat (linkMove ψ cfg) := by
  intro p x
  simp only [linkMove, linkMoveFaceShift, plaquette_def]
  have h2 : 2 * (cfg.n p x + (zmod4Sign (cfg.m p.1.1 x) * ψ p.1.1 x +
      zmod4Sign (cfg.m p.1.1 (x + unitVec L p.1.2) + cfg.m p.1.2 x) *
        ψ p.1.2 (x + unitVec L p.1.1) -
      zmod4Sign (cfg.m p.1.1 (x + unitVec L p.1.2) + cfg.m p.1.2 x) *
        ψ p.1.1 (x + unitVec L p.1.2) -
      zmod4Sign (cfg.m p.1.2 x) * ψ p.1.2 x)) =
    2 * cfg.n p x + 2 * (zmod4Sign (cfg.m p.1.1 x) * ψ p.1.1 x) +
      2 * (zmod4Sign (cfg.m p.1.1 (x + unitVec L p.1.2) + cfg.m p.1.2 x) *
        ψ p.1.2 (x + unitVec L p.1.1)) -
      2 * (zmod4Sign (cfg.m p.1.1 (x + unitVec L p.1.2) + cfg.m p.1.2 x) *
        ψ p.1.1 (x + unitVec L p.1.2)) -
      2 * (zmod4Sign (cfg.m p.1.2 x) * ψ p.1.2 x) := by ring
  rw [h2, two_mul_zmod4Sign_mul, two_mul_zmod4Sign_mul, two_mul_zmod4Sign_mul,
    two_mul_zmod4Sign_mul, h p x]
  simp_rw [plaquette_def]
  ring

/-- When $\psi$ is even, `linkMove` reduces to `linkGaugeTransform` (`main.tex:236`). -/
theorem linkMove_eq_linkGaugeTransform_of_even {D : ℕ} {L : Fin D → ℕ} {ψ : LinkField D L}
    (hψ : IsEvenLinkField ψ) (cfg : GaugeConfig D L) :
    linkMove ψ cfg = linkGaugeTransform ψ cfg := by
  apply GaugeConfig.ext
  · funext μ x
    simp only [linkMove, linkGaugeTransform_def, hψ μ x, add_zero]
  · funext p x
    simp only [linkMove, linkMoveFaceShift, linkGaugeTransform_def, plaquette_def]
    rw [zmod4Sign_mul_of_two_mul_eq_zero _ _ (hψ p.1.1 x),
      zmod4Sign_mul_of_two_mul_eq_zero _ _ (hψ p.1.2 (x + unitVec L p.1.1)),
      zmod4Sign_mul_of_two_mul_eq_zero _ _ (hψ p.1.1 (x + unitVec L p.1.2)),
      zmod4Sign_mul_of_two_mul_eq_zero _ _ (hψ p.1.2 x)]

private lemma linkMoveFaceShift_eq_covariant {D : ℕ} {L : Fin D → ℕ} {m : LinkField D L}
    (hm : IsFakeFlatLink m) (ψ : LinkField D L) (p : OrientedPair D) (y : TorusSite D L) :
    linkMoveFaceShift m ψ p y =
      (zmod4Sign (m p.1.1 y) * ψ p.1.1 y) +
        zmod4Sign (m p.1.1 y) * (zmod4Sign (m p.1.2 (y + unitVec L p.1.1)) *
          ψ p.1.2 (y + unitVec L p.1.1)) -
        zmod4Sign (m p.1.2 y) * (zmod4Sign (m p.1.1 (y + unitVec L p.1.2)) *
          ψ p.1.1 (y + unitVec L p.1.2)) -
        (zmod4Sign (m p.1.2 y) * ψ p.1.2 y) := by
  unfold linkMoveFaceShift
  have hplaq := zmod4Sign_add_eq_of_sub_even (hm p y)
  have ht2 :
      zmod4Sign (m p.1.1 (y + unitVec L p.1.2) + m p.1.2 y) * ψ p.1.2 (y + unitVec L p.1.1) =
        zmod4Sign (m p.1.1 y) * (zmod4Sign (m p.1.2 (y + unitVec L p.1.1)) *
          ψ p.1.2 (y + unitVec L p.1.1)) := by
    rw [← hplaq, zmod4Sign_add, mul_assoc]
  have ht3 :
      zmod4Sign (m p.1.1 (y + unitVec L p.1.2) + m p.1.2 y) * ψ p.1.1 (y + unitVec L p.1.2) =
        zmod4Sign (m p.1.2 y) * (zmod4Sign (m p.1.1 (y + unitVec L p.1.2)) *
          ψ p.1.1 (y + unitVec L p.1.2)) := by
    rw [zmod4Sign_add]
    ring
  rw [ht2, ht3]

/-- Link moves leave all cube observables $g_{\mu\nu\rho}(x)$ unchanged on fake-flat
configurations (`main.tex:237`). -/
theorem cubeObservable_linkMove {D : ℕ} {L : Fin D → ℕ} (ψ : LinkField D L)
    {cfg : GaugeConfig D L} (h : IsFakeFlat cfg) (t : OrientedTriple D) (x : TorusSite D L) :
    cubeObservable (linkMove ψ cfg) t x = cubeObservable cfg t x := by
  have hm := h.isFakeFlatLink
  let μ := t.1.1
  let ν := t.1.2.1
  let ρ := t.1.2.2
  let ψt : LinkField D L := fun α z ↦ zmod4Sign (cfg.m α z) * ψ α z
  have hsh : ∀ (q : OrientedPair D) (y : TorusSite D L),
      linkMoveFaceShift cfg.m ψ q y =
        ψt q.1.1 y + zmod4Sign (cfg.m q.1.1 y) * ψt q.1.2 (y + unitVec L q.1.1) -
          zmod4Sign (cfg.m q.1.2 y) * ψt q.1.1 (y + unitVec L q.1.2) - ψt q.1.2 y :=
    fun q y ↦ linkMoveFaceShift_eq_covariant hm ψ q y
  have h12 : x + unitVec L μ + unitVec L ν = x + unitVec L ν + unitVec L μ := by abel
  have h13 : x + unitVec L μ + unitVec L ρ = x + unitVec L ρ + unitVec L μ := by abel
  have h23 : x + unitVec L ν + unitVec L ρ = x + unitVec L ρ + unitVec L ν := by abel
  have hf12_1 : t.face12.1.1 = μ := rfl
  have hf12_2 : t.face12.1.2 = ν := rfl
  have hf13_1 : t.face13.1.1 = μ := rfl
  have hf13_2 : t.face13.1.2 = ρ := rfl
  have hf23_1 : t.face23.1.1 = ν := rfl
  have hf23_2 : t.face23.1.2 = ρ := rfl
  have hs12 : zmod4Sign (cfg.m μ x) * zmod4Sign (cfg.m ν (x + unitVec L μ)) =
      zmod4Sign (cfg.m ν x) * zmod4Sign (cfg.m μ (x + unitVec L ν)) := by
    have hp := hm t.face12 x
    rw [plaquette_def, hf12_1, hf12_2] at hp
    rw [← zmod4Sign_add, ← zmod4Sign_add, add_comm (cfg.m ν x)]
    exact zmod4Sign_add_eq_of_sub_even hp
  have hs13 : zmod4Sign (cfg.m μ x) * zmod4Sign (cfg.m ρ (x + unitVec L μ)) =
      zmod4Sign (cfg.m ρ x) * zmod4Sign (cfg.m μ (x + unitVec L ρ)) := by
    have hp := hm t.face13 x
    rw [plaquette_def, hf13_1, hf13_2] at hp
    rw [← zmod4Sign_add, ← zmod4Sign_add, add_comm (cfg.m ρ x)]
    exact zmod4Sign_add_eq_of_sub_even hp
  have hs23 : zmod4Sign (cfg.m ν x) * zmod4Sign (cfg.m ρ (x + unitVec L ν)) =
      zmod4Sign (cfg.m ρ x) * zmod4Sign (cfg.m ν (x + unitVec L ρ)) := by
    have hp := hm t.face23 x
    rw [plaquette_def, hf23_1, hf23_2] at hp
    rw [← zmod4Sign_add, ← zmod4Sign_add, add_comm (cfg.m ρ x)]
    exact zmod4Sign_add_eq_of_sub_even hp
  have ht1 : t.1.1 = μ := rfl
  have ht2 : t.1.2.1 = ν := rfl
  have ht3 : t.1.2.2 = ρ := rfl
  simp_rw [cubeObservable_def]
  simp only [linkMove, zmod4Sign_add_two_mul, hsh, hf12_1, hf12_2, hf13_1, hf13_2, hf23_1, hf23_2,
    ht1, ht2, ht3, h12, h13, h23]
  linear_combination
    (ψt ρ (x + unitVec L ν + unitVec L μ)) * hs12 -
    (ψt ν (x + unitVec L ρ + unitVec L μ)) * hs13 +
    (ψt μ (x + unitVec L ρ + unitVec L ν)) * hs23

theorem cubeAction_linkMove {D : ℕ} {L : Fin D → ℕ} [∀ μ, NeZero (L μ)]
    (ψ : LinkField D L) {cfg : GaugeConfig D L} (h : IsFakeFlat cfg) :
    cubeAction (linkMove ψ cfg) = cubeAction cfg := by
  simp_rw [cubeAction_def]
  apply congrArg Neg.neg
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [cubeObservable_linkMove ψ h t x]

/-- Link moves preserve every topological charge sector (`main.tex:247`). -/
theorem sectorOfLink_linkMove {D : ℕ} {L : Fin D → ℕ}
    (ψ : LinkField D L) (cfg : GaugeConfig D L) :
    sectorOfLink (linkMove ψ cfg).m = sectorOfLink cfg.m := by
  funext μ
  have hsum : polyakovSum (linkMove ψ cfg).m μ 0 =
      polyakovSum cfg.m μ 0 + 2 * polyakovSum ψ μ 0 := by
    simp_rw [polyakovSum_def]
    simp only [linkMove_m, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [sectorOfLink_def, hsum]
  have hgen : ∀ (a b : ZMod 4), decide ((a + 2 * b).val % 2 = 1) = decide (a.val % 2 = 1) := by
    decide
  exact hgen (polyakovSum cfg.m μ 0) (polyakovSum ψ μ 0)

theorem topologicalCharge_linkMove {D : ℕ} {L : Fin D → ℕ}
    (ψ : LinkField D L) (cfg : GaugeConfig D L) (μ : Fin D) :
    topologicalCharge (linkMove ψ cfg).m μ = topologicalCharge cfg.m μ := by
  rw [topologicalCharge_eq_sector_sign, topologicalCharge_eq_sector_sign, sectorOfLink_linkMove]

/-- Constraint-preserving face move $m \mapsto m$, $n \mapsto n + \chi$ (`main.tex:240-244`). -/
def faceMove {D : ℕ} {L : Fin D → ℕ} (χ : FaceField D L) (cfg : GaugeConfig D L) :
    GaugeConfig D L where
  m := cfg.m
  n := cfg.n + χ

theorem faceMove_def {D : ℕ} {L : Fin D → ℕ} (χ : FaceField D L) (cfg : GaugeConfig D L) :
    faceMove χ cfg = ⟨cfg.m, cfg.n + χ⟩ := rfl

@[simp]
theorem faceMove_m {D : ℕ} {L : Fin D → ℕ} (χ : FaceField D L) (cfg : GaugeConfig D L) :
    (faceMove χ cfg).m = cfg.m := rfl

@[simp]
theorem faceMove_zero {D : ℕ} {L : Fin D → ℕ} (cfg : GaugeConfig D L) :
    faceMove 0 cfg = cfg := by
  apply GaugeConfig.ext
  · rfl
  · simp [faceMove]

theorem faceMove_add {D : ℕ} {L : Fin D → ℕ} (χ₁ χ₂ : FaceField D L) (cfg : GaugeConfig D L) :
    faceMove (χ₁ + χ₂) cfg = faceMove χ₂ (faceMove χ₁ cfg) := by
  apply GaugeConfig.ext
  · rfl
  · funext p x
    simp only [faceMove, Pi.add_apply]
    ring

@[simp]
theorem faceMove_neg_cancel {D : ℕ} {L : Fin D → ℕ} (χ : FaceField D L) (cfg : GaugeConfig D L) :
    faceMove (-χ) (faceMove χ cfg) = cfg := by
  rw [← faceMove_add, add_neg_cancel, faceMove_zero]

theorem isFakeFlat_faceMove {D : ℕ} {L : Fin D → ℕ} {χ : FaceField D L}
    (hχ : IsEvenFaceField χ) {cfg : GaugeConfig D L} (h : IsFakeFlat cfg) :
    IsFakeFlat (faceMove χ cfg) := by
  intro p x
  simp only [faceMove, Pi.add_apply, mul_add, hχ p x, add_zero]
  exact h p x

/-- Commutativity of `linkMove` and `faceMove` (`main.tex:247`). -/
theorem linkMove_faceMove_comm {D : ℕ} {L : Fin D → ℕ} (ψ : LinkField D L) (χ : FaceField D L)
    (cfg : GaugeConfig D L) :
    linkMove ψ (faceMove χ cfg) = faceMove χ (linkMove ψ cfg) := by
  apply GaugeConfig.ext
  · rfl
  · funext p x
    simp only [linkMove, faceMove, Pi.add_apply]
    ring

/-- Elementary local link move supported on a single link $(\mu, x)$ (`main.tex:247`). -/
def singleLinkMove {D : ℕ} {L : Fin D → ℕ} (μ : Fin D)
    (x : TorusSite D L) (v : ZMod 4) : GaugeConfig D L → GaugeConfig D L :=
  linkMove (fun ν y ↦ if ν = μ ∧ y = x then v else 0)

/-- Elementary local face move supported on a single face $(p, x)$ (`main.tex:247`). -/
def singleFaceMove {D : ℕ} {L : Fin D → ℕ} (p : OrientedPair D)
    (x : TorusSite D L) (v : ZMod 4) : GaugeConfig D L → GaugeConfig D L :=
  faceMove (fun q y ↦ if q = p ∧ y = x then v else 0)

theorem singleLinkMove_def {D : ℕ} {L : Fin D → ℕ} (μ : Fin D)
    (x : TorusSite D L) (v : ZMod 4) :
    singleLinkMove μ x v = linkMove (fun ν y ↦ if ν = μ ∧ y = x then v else 0) := rfl

theorem singleFaceMove_def {D : ℕ} {L : Fin D → ℕ} (p : OrientedPair D)
    (x : TorusSite D L) (v : ZMod 4) :
    singleFaceMove p x v = faceMove (fun q y ↦ if q = p ∧ y = x then v else 0) := rfl

@[simp]
theorem singleLinkMove_neg_self {D : ℕ} {L : Fin D → ℕ} (μ : Fin D)
    (x : TorusSite D L) (v : ZMod 4) (cfg : GaugeConfig D L) :
    singleLinkMove μ x (-v) (singleLinkMove μ x v cfg) = cfg := by
  unfold singleLinkMove
  rw [← linkMove_add]
  have hz : ((fun ν z ↦ if ν = μ ∧ z = x then v else 0) +
      fun ν z ↦ if ν = μ ∧ z = x then -v else 0) = 0 := by
    funext ν z
    simp only [Pi.add_apply, Pi.zero_apply]
    split_ifs
    · exact add_neg_cancel v
    · rfl
  rw [hz, linkMove_zero]

@[simp]
theorem singleFaceMove_two_self {D : ℕ} {L : Fin D → ℕ} (p : OrientedPair D)
    (x : TorusSite D L) (cfg : GaugeConfig D L) :
    singleFaceMove p x 2 (singleFaceMove p x 2 cfg) = cfg := by
  unfold singleFaceMove
  rw [← faceMove_add]
  have hz : ((fun q z ↦ if q = p ∧ z = x then (2 : ZMod 4) else 0) +
      fun q z ↦ if q = p ∧ z = x then 2 else 0) = 0 := by
    funext q z
    simp only [Pi.add_apply, Pi.zero_apply]
    split_ifs
    · decide
    · rfl
  rw [hz, faceMove_zero]

/-- Every global `linkMove ψ` decomposes into a finite composition of `singleLinkMove`s
(`main.tex:247`). -/
theorem linkMove_eq_foldl_singleLinkMove {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (ψ : LinkField D L) (cfg : GaugeConfig D L) :
    ∃ l : List (Fin D × TorusSite D L × ZMod 4),
      l.foldl (fun c item ↦ singleLinkMove item.1 item.2.1 item.2.2 c) cfg = linkMove ψ cfg := by
  have hsum : ψ = ∑ e : Fin D × TorusSite D L,
      (fun ν y ↦ if ν = e.1 ∧ y = e.2 then ψ e.1 e.2 else 0) := by
    funext ν y
    simp only [Finset.sum_apply]
    have hite : (∑ e : Fin D × TorusSite D L, if ν = e.1 ∧ y = e.2 then ψ e.1 e.2 else 0) =
        ∑ e : Fin D × TorusSite D L, if e = (ν, y) then ψ e.1 e.2 else 0 := by
      refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
      by_cases h : ν = a ∧ y = b
      · rcases h with ⟨rfl, rfl⟩
        simp
      · have h' : ¬((a, b) = (ν, y)) := fun hab ↦
          h ⟨(congrArg Prod.fst hab).symm, (congrArg Prod.snd hab).symm⟩
        simp [h, h']
    rw [hite, Finset.sum_ite_eq']
    simp
  have hfin : ∀ (s : Finset (Fin D × TorusSite D L)) (c : GaugeConfig D L),
      ∃ l : List (Fin D × TorusSite D L × ZMod 4),
        l.foldl (fun c' item ↦ singleLinkMove item.1 item.2.1 item.2.2 c') c =
          linkMove (∑ e ∈ s, fun ν y ↦ if ν = e.1 ∧ y = e.2 then ψ e.1 e.2 else 0) c := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      intro c
      exact ⟨[], by simp⟩
    | cons a s ha ih =>
      intro c
      rcases ih (singleLinkMove a.1 a.2 (ψ a.1 a.2) c) with ⟨l, hl⟩
      refine ⟨(a.1, a.2, ψ a.1 a.2) :: l, ?_⟩
      simp only [List.foldl_cons, hl, Finset.sum_cons, linkMove_add]
      rfl
  rcases hfin Finset.univ cfg with ⟨l, hl⟩
  exact ⟨l, by simpa [← hsum] using hl⟩

/-- Every global even `faceMove χ` decomposes into a finite composition of even `singleFaceMove`s
(`main.tex:247`). -/
theorem faceMove_eq_foldl_singleFaceMove {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    {χ : FaceField D L} (hχ : IsEvenFaceField χ) (cfg : GaugeConfig D L) :
    ∃ l : List (OrientedPair D × TorusSite D L × ZMod 4),
      (∀ item ∈ l, 2 * item.2.2 = 0) ∧
        l.foldl (fun c item ↦ singleFaceMove item.1 item.2.1 item.2.2 c) cfg =
          faceMove χ cfg := by
  have hsum : χ = ∑ e : OrientedPair D × TorusSite D L,
      (fun q y ↦ if q = e.1 ∧ y = e.2 then χ e.1 e.2 else 0) := by
    funext q y
    simp only [Finset.sum_apply]
    have hite :
        (∑ e : OrientedPair D × TorusSite D L, if q = e.1 ∧ y = e.2 then χ e.1 e.2 else 0) =
          ∑ e : OrientedPair D × TorusSite D L, if e = (q, y) then χ e.1 e.2 else 0 := by
      refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
      by_cases h : q = a ∧ y = b
      · rcases h with ⟨rfl, rfl⟩
        simp
      · have h' : ¬((a, b) = (q, y)) := fun hab ↦
          h ⟨(congrArg Prod.fst hab).symm, (congrArg Prod.snd hab).symm⟩
        simp [h, h']
    rw [hite, Finset.sum_ite_eq']
    simp
  have hfin : ∀ (s : Finset (OrientedPair D × TorusSite D L)) (c : GaugeConfig D L),
      ∃ l : List (OrientedPair D × TorusSite D L × ZMod 4),
        (∀ item ∈ l, 2 * item.2.2 = 0) ∧
          l.foldl (fun c' item ↦ singleFaceMove item.1 item.2.1 item.2.2 c') c =
            faceMove (∑ e ∈ s, fun q y ↦ if q = e.1 ∧ y = e.2 then χ e.1 e.2 else 0) c := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      intro c
      exact ⟨[], by simp, by simp⟩
    | cons a s ha ih =>
      intro c
      rcases ih (singleFaceMove a.1 a.2 (χ a.1 a.2) c) with ⟨l, hev, hl⟩
      refine ⟨(a.1, a.2, χ a.1 a.2) :: l, ?_, ?_⟩
      · intro item hmem
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact hχ a.1 a.2
        · exact hev item hrest
      · simp only [List.foldl_cons, hl, Finset.sum_cons, faceMove_add]
        rfl
  rcases hfin Finset.univ cfg with ⟨l, hev, hl⟩
  exact ⟨l, hev, by simpa [← hsum] using hl⟩

/-! ### 2. Mod-2 Torus Coboundary Integration and Sector Transitivity -/

/-- Prefix projection setting coordinates $\nu \ge k$ of $x$ to $0$. -/
def prefixSite {D : ℕ} {L : Fin D → ℕ} (x : TorusSite D L) (k : ℕ) :
    TorusSite D L :=
  fun ν ↦ if ν.val < k then x ν else 0

theorem prefixSite_def {D : ℕ} {L : Fin D → ℕ} (x : TorusSite D L) (k : ℕ) :
    prefixSite x k = fun ν ↦ if ν.val < k then x ν else 0 := rfl

@[simp]
theorem prefixSite_zero {D : ℕ} {L : Fin D → ℕ} (x : TorusSite D L) :
    prefixSite x 0 = 0 := by
  funext ν
  simp [prefixSite]

@[simp]
theorem prefixSite_dim {D : ℕ} {L : Fin D → ℕ} (x : TorusSite D L) :
    prefixSite x D = x := by
  funext ν
  simp [prefixSite, ν.isLt]

theorem prefixSite_succ {D : ℕ} {L : Fin D → ℕ} (x : TorusSite D L)
    (μ : Fin D) :
    prefixSite x (μ.val + 1) = withCoord (prefixSite x μ.val) μ (x μ) := by
  funext ν
  by_cases h : ν = μ
  · subst h
    simp [prefixSite]
  · have hne : ν.val ≠ μ.val := fun hv ↦ h (Fin.ext hv)
    have hiff : (ν.val < μ.val + 1) ↔ (ν.val < μ.val) := by omega
    simp [h, prefixSite, hiff]

/-- Axis contribution along coordinate $\nu$ in the integrated torus potential. -/
def axisSum {D : ℕ} {L : Fin D → ℕ} (δ : LinkField D L)
    (x : TorusSite D L) (ν : Fin D) : ZMod 4 :=
  ∑ j ∈ Finset.range (x ν).val, δ ν (withCoord (prefixSite x ν.val) ν (j : ZMod (L ν)))

/-- Integrated potential $\xi(x) \in \mathbb{Z}_4$ along coordinate axes from $0$ to $x$. -/
def torusPotential {D : ℕ} {L : Fin D → ℕ} (δ : LinkField D L)
    (x : TorusSite D L) : ZMod 4 :=
  ∑ ν : Fin D, axisSum δ x ν

theorem axisSum_def {D : ℕ} {L : Fin D → ℕ} (δ : LinkField D L)
    (x : TorusSite D L) (ν : Fin D) :
    axisSum δ x ν =
      ∑ j ∈ Finset.range (x ν).val, δ ν (withCoord (prefixSite x ν.val) ν (j : ZMod (L ν))) :=
  rfl

theorem torusPotential_def {D : ℕ} {L : Fin D → ℕ} (δ : LinkField D L)
    (x : TorusSite D L) :
    torusPotential δ x = ∑ ν : Fin D, axisSum δ x ν := rfl

private lemma zmod4Sign_eq_iff_two_mul_sub {a b : ZMod 4} :
    zmod4Sign a = zmod4Sign b ↔ 2 * (a - b) = 0 := by
  revert a b
  decide

private lemma sum_range_withCoord_eq_polyakovSum {D : ℕ} {L : Fin D → ℕ}
    (δ : LinkField D L) (z : TorusSite D L) (μ : Fin D) (hz : z μ = 0) :
    (∑ j ∈ Finset.range (L μ), δ μ (withCoord z μ (j : ZMod (L μ)))) = polyakovSum δ μ z := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [polyakovSum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [shift_unitVec_eq_withCoord, hz, zero_add]

/-- For any link field $\delta$ in the trivial topological sector (`IsFakeFlatLink δ` and
`sectorOfLink δ = fun _ ↦ false`), the coboundary of `torusPotential δ` matches $\delta$ modulo
$2$ on every link. -/
theorem two_mul_sub_torusPotential_coboundary {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    {δ : LinkField D L} (hδ : IsFakeFlatLink δ) (hsec : sectorOfLink δ = fun _ ↦ false)
    (μ : Fin D) (x : TorusSite D L) :
    2 * (δ μ x - (torusPotential δ (x + unitVec L μ) - torusPotential δ x)) = 0 := by
  rw [← zmod4Sign_eq_iff_two_mul_sub]
  symm
  have hQ : ∀ ν : Fin D, topologicalCharge δ ν = 1 := by
    intro ν
    rw [topologicalCharge_eq_sector_sign, hsec]
    simp
  have hlt_zero : ∀ ν : Fin D, ν.val < μ.val →
      axisSum δ (x + unitVec L μ) ν - axisSum δ x ν = 0 := by
    intro ν hν
    have hne : ν ≠ μ := fun h ↦ Nat.ne_of_lt hν (congrArg Fin.val h)
    have hxν : (x + unitVec L μ) ν = x ν := by simp [hne]
    have hpref : prefixSite (x + unitVec L μ) ν.val = prefixSite x ν.val := by
      funext ρ
      by_cases hρ : ρ.val < ν.val
      · have hρμ : ρ ≠ μ := fun h ↦ Nat.ne_of_lt (lt_trans hρ hν) (congrArg Fin.val h)
        simp [prefixSite, hρ, hρμ]
      · simp [prefixSite, hρ]
    simp [axisSum, hxν, hpref]
  have heq_diag : zmod4Sign (axisSum δ (x + unitVec L μ) μ - axisSum δ x μ) =
      zmod4Sign (δ μ (prefixSite x (μ.val + 1))) := by
    have hpref : prefixSite (x + unitVec L μ) μ.val = prefixSite x μ.val := by
      funext ρ
      by_cases hρ : ρ.val < μ.val
      · have hρμ : ρ ≠ μ := fun h ↦ Nat.ne_of_lt hρ (congrArg Fin.val h)
        simp [prefixSite, hρ, hρμ]
      · simp [prefixSite, hρ]
    have hxμ : (x + unitVec L μ) μ = x μ + 1 := by simp
    have hp0 : prefixSite x μ.val μ = 0 := by simp [prefixSite]
    by_cases hwrap : (x μ).val + 1 < L μ
    · have hval : (x μ + 1).val = (x μ).val + 1 := by
        have h1 : (x μ + 1 : ZMod (L μ)) = (((x μ).val + 1 : ℕ) : ZMod (L μ)) := by
          push_cast
          rw [ZMod.natCast_zmod_val]
        rw [h1, ZMod.val_cast_of_lt hwrap]
      have hdiff : axisSum δ (x + unitVec L μ) μ - axisSum δ x μ =
          δ μ (prefixSite x (μ.val + 1)) := by
        unfold axisSum
        rw [hxμ, hpref, hval, Finset.sum_range_succ, ZMod.natCast_zmod_val, ← prefixSite_succ]
        ring
      rw [hdiff]
    · have htop : (x μ).val + 1 = L μ := by
        have hlt := ZMod.val_lt (x μ)
        omega
      have hx1 : x μ + 1 = 0 := by
        have h1 : (x μ + 1 : ZMod (L μ)) = (((x μ).val + 1 : ℕ) : ZMod (L μ)) := by
          push_cast
          rw [ZMod.natCast_zmod_val]
        rw [h1, htop, ZMod.natCast_self]
      have hfull := sum_range_withCoord_eq_polyakovSum δ (prefixSite x μ.val) μ hp0
      have hrange : Finset.range (L μ) = Finset.range ((x μ).val + 1) :=
        congrArg Finset.range htop.symm
      rw [hrange, Finset.sum_range_succ, ZMod.natCast_zmod_val, ← prefixSite_succ] at hfull
      have hdiff : axisSum δ (x + unitVec L μ) μ - axisSum δ x μ =
          δ μ (prefixSite x (μ.val + 1)) - polyakovSum δ μ (prefixSite x μ.val) := by
        unfold axisSum
        rw [hxμ, hpref, hx1]
        simp only [ZMod.val_zero, Finset.range_zero, Finset.sum_empty]
        linear_combination -hfull
      rw [hdiff, zmod4Sign_sub,
        zmod4Sign_polyakovSum_eq_one_of_topologicalCharge_eq_one hδ (hQ μ), mul_one]
  have hgt_step : ∀ ν : Fin D, μ < ν →
      zmod4Sign (axisSum δ (x + unitVec L μ) ν - axisSum δ x ν) =
        zmod4Sign (δ μ (prefixSite x ν.val)) * zmod4Sign (δ μ (prefixSite x (ν.val + 1))) := by
    intro ν hμν
    have hxν : (x + unitVec L μ) ν = x ν := by simp [ne_of_gt hμν]
    have hpref : prefixSite (x + unitVec L μ) ν.val = prefixSite x ν.val + unitVec L μ := by
      funext ρ
      by_cases hρ : ρ = μ
      · subst hρ
        have hlt : ρ.val < ν.val := hμν
        simp [prefixSite, hlt]
      · simp [prefixSite, hρ]
    unfold axisSum
    rw [hxν, hpref]
    have hind : ∀ r : ℕ, r < L ν →
        zmod4Sign ((∑ j ∈ Finset.range r,
            δ ν (withCoord (prefixSite x ν.val + unitVec L μ) ν (j : ZMod (L ν)))) -
          ∑ j ∈ Finset.range r, δ ν (withCoord (prefixSite x ν.val) ν (j : ZMod (L ν)))) =
        zmod4Sign (δ μ (prefixSite x ν.val)) *
          zmod4Sign (δ μ (withCoord (prefixSite x ν.val) ν (r : ZMod (L ν)))) := by
      intro r hr
      induction r with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, sub_self, zmod4Sign_zero, Nat.cast_zero]
        have hp0 : prefixSite x ν.val ν = 0 := by simp [prefixSite]
        conv_rhs => rw [← hp0, withCoord_self, zmod4Sign_mul_self]
      | succ r ihr =>
        have hr_lt : r < L ν := Nat.lt_of_succ_lt hr
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hsplit :
            (∑ j ∈ Finset.range r,
                δ ν (withCoord (prefixSite x ν.val + unitVec L μ) ν (j : ZMod (L ν))) +
              δ ν (withCoord (prefixSite x ν.val + unitVec L μ) ν (r : ZMod (L ν)))) -
            (∑ j ∈ Finset.range r, δ ν (withCoord (prefixSite x ν.val) ν (j : ZMod (L ν))) +
              δ ν (withCoord (prefixSite x ν.val) ν (r : ZMod (L ν)))) =
            ((∑ j ∈ Finset.range r,
                δ ν (withCoord (prefixSite x ν.val + unitVec L μ) ν (j : ZMod (L ν)))) -
              ∑ j ∈ Finset.range r, δ ν (withCoord (prefixSite x ν.val) ν (j : ZMod (L ν)))) +
            (δ ν (withCoord (prefixSite x ν.val + unitVec L μ) ν (r : ZMod (L ν))) -
              δ ν (withCoord (prefixSite x ν.val) ν (r : ZMod (L ν)))) := by ring
        rw [hsplit, zmod4Sign_add, ihr hr_lt, zmod4Sign_sub]
        set y := withCoord (prefixSite x ν.val) ν (r : ZMod (L ν))
        have hy1 : withCoord (prefixSite x ν.val + unitVec L μ) ν (r : ZMod (L ν)) =
            y + unitVec L μ := (withCoord_add_unitVec_ne _ (ne_of_gt hμν) _).symm
        have hy2 : withCoord (prefixSite x ν.val) ν (((r + 1 : ℕ) : ZMod (L ν))) =
            y + unitVec L ν := by
          simp only [y, withCoord_add_unitVec_same]
          push_cast
          rfl
        rw [hy1, hy2]
        let q : OrientedPair D := ⟨(μ, ν), hμν⟩
        have hplaq := hδ q y
        rw [plaquette_def] at hplaq
        dsimp only [q] at hplaq
        have hp := zmod4Sign_add_eq_of_sub_even hplaq
        rw [zmod4Sign_add, zmod4Sign_add] at hp
        calc
          zmod4Sign (δ μ (prefixSite x ν.val)) * zmod4Sign (δ μ y) *
              (zmod4Sign (δ ν (y + unitVec L μ)) * zmod4Sign (δ ν y)) =
            zmod4Sign (δ μ (prefixSite x ν.val)) *
              (zmod4Sign (δ μ y) * zmod4Sign (δ ν (y + unitVec L μ))) *
              zmod4Sign (δ ν y) := by ring
          _ = zmod4Sign (δ μ (prefixSite x ν.val)) *
              zmod4Sign (δ μ (y + unitVec L ν)) *
              (zmod4Sign (δ ν y) * zmod4Sign (δ ν y)) := by
            rw [hp]
            ring
          _ = zmod4Sign (δ μ (prefixSite x ν.val)) * zmod4Sign (δ μ (y + unitVec L ν)) := by
            rw [zmod4Sign_mul_self, mul_one]
    have hres := hind (x ν).val (ZMod.val_lt (x ν))
    rw [ZMod.natCast_zmod_val, ← prefixSite_succ] at hres
    exact hres
  have hprod : ∀ k : ℕ, k ≤ D → μ.val < k →
      zmod4Sign (∑ ν ∈ Finset.univ.filter (fun ν : Fin D ↦ ν.val < k),
        (axisSum δ (x + unitVec L μ) ν - axisSum δ x ν)) =
      zmod4Sign (δ μ (prefixSite x k)) := by
    intro k hkD hμk
    induction k with
    | zero => omega
    | succ k ih =>
      let νk : Fin D := ⟨k, hkD⟩
      have hsplit_set :
          Finset.univ.filter (fun ν : Fin D ↦ ν.val < k + 1) =
            insert νk (Finset.univ.filter (fun ν : Fin D ↦ ν.val < k)) := by
        ext ν
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hlt
          by_cases heq : ν.val = k
          · left
            exact Fin.ext heq
          · right
            omega
        · rintro (rfl | hlt)
          · exact Nat.lt_succ_self k
          · exact Nat.lt_succ_of_lt hlt
      have hnotmem : νk ∉ Finset.univ.filter (fun ν : Fin D ↦ ν.val < k) := by
        simp [νk]
      rw [hsplit_set, Finset.sum_insert hnotmem, zmod4Sign_add]
      by_cases hmk : μ.val = k
      · have hνk : νk = μ := Fin.ext hmk.symm
        have hzero_sum : (∑ ν ∈ Finset.univ.filter (fun ν : Fin D ↦ ν.val < k),
            (axisSum δ (x + unitVec L μ) ν - axisSum δ x ν)) = 0 := by
          refine Finset.sum_eq_zero fun ν hν ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hν
          exact hlt_zero ν (hmk ▸ hν)
        rw [hzero_sum, zmod4Sign_zero, mul_one, hνk, ← hmk]
        exact heq_diag
      · have hμ_lt_k : μ.val < k := by omega
        have hμ_lt_νk : μ < νk := hμ_lt_k
        rw [ih (Nat.le_of_succ_le hkD) hμ_lt_k, hgt_step νk hμ_lt_νk]
        have hval : νk.val = k := rfl
        rw [hval]
        calc
          (zmod4Sign (δ μ (prefixSite x k)) * zmod4Sign (δ μ (prefixSite x (k + 1)))) *
              zmod4Sign (δ μ (prefixSite x k)) =
            zmod4Sign (δ μ (prefixSite x (k + 1))) *
              (zmod4Sign (δ μ (prefixSite x k)) * zmod4Sign (δ μ (prefixSite x k))) := by ring
          _ = zmod4Sign (δ μ (prefixSite x (k + 1))) := by rw [zmod4Sign_mul_self, mul_one]
  have huniv : Finset.univ.filter (fun ν : Fin D ↦ ν.val < D) = Finset.univ := by
    ext ν
    simp
  have hfinal := hprod D le_rfl μ.isLt
  rw [huniv, prefixSite_dim, Finset.sum_sub_distrib] at hfinal
  exact hfinal

/-- Any two fake-flat configurations sharing the same link parity (`2 * (cfg₂.m - cfg₁.m) = 0`)
are connected directly by a `linkMove` followed by an even `faceMove`, with no site gauge
transformation needed. -/
theorem exists_moves_of_eq_link_mod_two {D : ℕ} {L : Fin D → ℕ}
    {cfg₁ cfg₂ : GaugeConfig D L} (h₁ : IsFakeFlat cfg₁) (h₂ : IsFakeFlat cfg₂)
    (hpar : ∀ (μ : Fin D) (x : TorusSite D L), 2 * (cfg₂.m μ x - cfg₁.m μ x) = 0) :
    ∃ (ψ : LinkField D L) (χ : FaceField D L),
      IsEvenFaceField χ ∧ faceMove χ (linkMove ψ cfg₁) = cfg₂ := by
  let ψ : LinkField D L := fun μ x ↦ (((cfg₂.m μ x - cfg₁.m μ x).val / 2 : ℕ) : ZMod 4)
  have hψ : ∀ (μ : Fin D) (x : TorusSite D L), cfg₁.m μ x + 2 * ψ μ x = cfg₂.m μ x := by
    intro μ x
    have hdiv : ∀ z : ZMod 4, 2 * z = 0 → 2 * (((z.val / 2 : ℕ) : ZMod 4)) = z := by decide
    have h1 := hdiv (cfg₂.m μ x - cfg₁.m μ x) (hpar μ x)
    dsimp only [ψ]
    linear_combination h1
  let cfg₁' := linkMove ψ cfg₁
  have hff₁' : IsFakeFlat cfg₁' := isFakeFlat_linkMove ψ h₁
  have hm_eq : cfg₁'.m = cfg₂.m := by
    funext μ x
    exact hψ μ x
  let χ : FaceField D L := cfg₂.n - cfg₁'.n
  have hχ : IsEvenFaceField χ := by
    intro p x
    have hff_eq : IsFakeFlat ⟨cfg₂.m, cfg₁'.n⟩ := hm_eq ▸ hff₁'
    exact two_mul_sub_face_of_isFakeFlat h₂ hff_eq p x
  refine ⟨ψ, χ, hχ, ?_⟩
  apply GaugeConfig.ext
  · exact hm_eq
  · funext p x
    simp only [faceMove, χ, cfg₁', Pi.add_apply, Pi.sub_apply]
    ring

/-- Any two fake-flat configurations in the same topological sector are related by a site gauge
transformation followed by a `linkMove` and an even `faceMove` (`main.tex:249`). -/
theorem exists_gauge_and_moves_of_eq_sector {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    {cfg₁ cfg₂ : GaugeConfig D L} (h₁ : IsFakeFlat cfg₁) (h₂ : IsFakeFlat cfg₂)
    (hsec : sectorOfLink cfg₁.m = sectorOfLink cfg₂.m) :
    ∃ (ξ : TorusSite D L → ZMod 4) (ψ : LinkField D L) (χ : FaceField D L),
      IsEvenFaceField χ ∧
        faceMove χ (linkMove ψ (siteGaugeTransform ξ cfg₁)) = cfg₂ := by
  let δ : LinkField D L := cfg₂.m - cfg₁.m
  have hδ : IsFakeFlatLink δ := by
    intro p x
    rw [plaquette_sub, mul_sub, h₂.isFakeFlatLink p x, h₁.isFakeFlatLink p x, sub_self]
  have hsec_δ : sectorOfLink δ = fun _ ↦ false := by
    funext μ
    have hsum : polyakovSum δ μ 0 = polyakovSum cfg₂.m μ 0 - polyakovSum cfg₁.m μ 0 := by
      unfold δ
      simp_rw [polyakovSum_def]
      simp [Finset.sum_sub_distrib]
    have hpar : decide ((polyakovSum cfg₁.m μ 0).val % 2 = 1) =
        decide ((polyakovSum cfg₂.m μ 0).val % 2 = 1) := congrFun hsec μ
    simp only [sectorOfLink_def, hsum]
    have hgen : ∀ a b : ZMod 4,
        decide (a.val % 2 = 1) = decide (b.val % 2 = 1) →
        decide ((b - a).val % 2 = 1) = false := by decide
    exact hgen (polyakovSum cfg₁.m μ 0) (polyakovSum cfg₂.m μ 0) hpar
  let ξ : TorusSite D L → ZMod 4 := torusPotential δ
  let cfg₁' := siteGaugeTransform ξ cfg₁
  have hff₁' : IsFakeFlat cfg₁' := isFakeFlat_siteGaugeTransform ξ h₁
  have heven_diff : ∀ (μ : Fin D) (x : TorusSite D L), 2 * (cfg₂.m μ x - cfg₁'.m μ x) = 0 := by
    intro μ x
    have hrew : cfg₂.m μ x - cfg₁'.m μ x = δ μ x - (ξ (x + unitVec L μ) - ξ x) := by
      simp only [cfg₁', siteGaugeTransform_def, siteGaugeLink_def, δ, Pi.sub_apply]
      ring
    rw [hrew]
    exact two_mul_sub_torusPotential_coboundary hδ hsec_δ μ x
  rcases exists_moves_of_eq_link_mod_two hff₁' h₂ heven_diff with ⟨ψ, χ, hχ, hmv⟩
  exact ⟨ξ, ψ, χ, hχ, hmv⟩

end Papers.arxiv_2105_05671
