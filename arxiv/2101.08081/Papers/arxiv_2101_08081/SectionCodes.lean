module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Trifonov, "Recursive Trellis
   Processing of Large Polarization Kernels", arXiv:2101.08081 (v2),
   https://arxiv.org/abs/2101.08081. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08081.Defs

/-!
# Section Codes, Block-Partitioned Generator Matrices, and Recursive CBT Maximization

This module formalizes Section II-B ("Recursive maximum likelihood decoding algorithm") of
Peter Trifonov, *Recursive Trellis Processing of Large Polarization Kernels*
(`arXiv:2101.08081v2`):
support subcodes $C_{x,y}$, punctured and shortened section codes $p_{x,y}(C)$ and $s_{x,y}(C)$
(connected to `TauCeti.puncture` and `TauCeti.shorten`), section coset quotients
$p_{x,y}(C) / s_{x,y}(C)$, composite branch tables (CBTs), genuine block-partitioned generator
decompositions in minimum-span form (Equation (4), `\label{mMSF}`) with proof of existence for
every linear code $C$, constructed unique transition matrices $\widehat{G}_{x,y}$ and
$\widetilde{G}_{x,y}$, and the recursive CBT maximization theorem (Equation (5), `\label{mCBTMax}`).

## Main declarations

- `Papers.«arxiv-2101.08081».sectionSet`, `Papers.«arxiv-2101.08081».supportSubcode`,
  `Papers.«arxiv-2101.08081».puncturedSectionCode`,
  `Papers.«arxiv-2101.08081».shortenedSectionCode`,
  `Papers.«arxiv-2101.08081».SectionQuotient`,
  `Papers.«arxiv-2101.08081».instSubsingletonSectionQuotientZeroSelf`:
  section codes and the section coset quotient.
- `Papers.«arxiv-2101.08081».sectionCosetOfRep`, `Papers.«arxiv-2101.08081».sectionCorrelation`,
  `Papers.«arxiv-2101.08081».cosetMaxCorrelation`, `Papers.«arxiv-2101.08081».CBTEntry`,
  `Papers.«arxiv-2101.08081».mkCBTEntry`:
  section cosets, section correlation, and CBT entries.
- `Papers.«arxiv-2101.08081».SectionBasis`, `Papers.«arxiv-2101.08081».exists_sectionBasis`,
  `Papers.«arxiv-2101.08081».SectionBasis.cosetEquiv`:
  full-rank section generator bases and 1-to-1 coset correspondence $v G'_{x,y} \leftrightarrow D$.
- `Papers.«arxiv-2101.08081».SplitSectionBasis`,
  `Papers.«arxiv-2101.08081».exists_splitSectionBasis`,
  `Papers.«arxiv-2101.08081».SplitSectionBasis.Ghat`,
  `Papers.«arxiv-2101.08081».SplitSectionBasis.Gtilde`,
  `Papers.«arxiv-2101.08081».SplitSectionBasis.left_transition_eq`,
  `Papers.«arxiv-2101.08081».SplitSectionBasis.right_transition_eq`,
  `Papers.«arxiv-2101.08081».cbtMaxCorrelation_eq_max_add`,
  `Papers.«arxiv-2101.08081».exists_concat_rep_eq_cbtQ`:
  Equation (4) (`\label{mMSF}`), existence and uniqueness of transition matrices, and Equation (5)
  (`\label{mCBTMax}`).

## Source correspondence

- Section II-B (lines 112–114): `supportSubcode`, `puncturedSectionCode`, `shortenedSectionCode`,
  `SectionQuotient`, `instSubsingletonSectionQuotientZeroSelf`, `CBTEntry`
- Section II-B, Equation (4) (`\label{mMSF}`, lines 115–129): `SectionBasis`, `SplitSectionBasis`,
  `exists_splitSectionBasis`, `SectionBasis.cosetEquiv`
- Section II-B, Equation (5) (`\label{mCBTMax}`, lines 131–152):
  `SplitSectionBasis.left_transition_eq`, `SplitSectionBasis.right_transition_eq`,
  `cbtMaxCorrelation_eq_max_add`, `exists_concat_rep_eq_cbtQ`

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_08081

open Matrix BigOperators Finset
open TauCeti (LinearCode)

/-! ### Section codes $C_{x,y}$, $p_{x,y}(C)$, $s_{x,y}(C)$, and section cosets -/

/-- The coordinate interval $[x, y) = \{j \in [n] \mid x \le j < y\}$ inside `Fin n`. -/
def sectionSet (n x y : ℕ) : Set (Fin n) :=
  {j : Fin n | x ≤ j.val ∧ j.val < y}

/-- Unfolding lemma for `sectionSet`. -/
theorem sectionSet_def (n x y : ℕ) :
    sectionSet n x y = {j : Fin n | x ≤ j.val ∧ j.val < y} := by rfl

@[simp]
theorem mem_sectionSet_iff {n x y : ℕ} {j : Fin n} :
    j ∈ sectionSet n x y ↔ x ≤ j.val ∧ j.val < y := Iff.rfl

@[simp]
theorem sectionSet_zero_self (n : ℕ) : sectionSet n 0 n = Set.univ := by
  ext j
  simp [sectionSet]

/-- The support subcode $C_{h,h'}$ of a linear code $C \le \mathbb{F}_2^n$, consisting of all
codewords whose nonzero symbols lie exclusively in positions $h \le i < h'$. -/
def supportSubcode {n : ℕ} (C : LinearCode (ZMod 2) (Fin n)) (h h' : ℕ) :
    LinearCode (ZMod 2) (Fin n) :=
  C ⊓ Submodule.pi (sectionSet n h h')ᶜ fun _ ↦ (⊥ : Submodule (ZMod 2) (ZMod 2))

@[simp]
theorem mem_supportSubcode_iff {n : ℕ} {C : LinearCode (ZMod 2) (Fin n)} {h h' : ℕ}
    {c : Fin n → ZMod 2} :
    c ∈ supportSubcode C h h' ↔ c ∈ C ∧ ∀ i ∉ sectionSet n h h', c i = 0 := by
  simp [supportSubcode, Submodule.mem_pi]

/-- Coordinate restriction from $\mathbb{F}_2^n$ to a section $[x, y)$ (with $y \le n$). -/
def sectionRestrictLinear {n x y : ℕ} (hy : y ≤ n) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (y - x) → ZMod 2) where
  toFun c j := c ⟨x + j.val, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem sectionRestrictLinear_apply {n x y : ℕ} (hy : y ≤ n)
    (c : Fin n → ZMod 2) (j : Fin (y - x)) :
    sectionRestrictLinear hy c j = c ⟨x + j.val, by omega⟩ := by rfl

/-- The punctured section code $p_{x,y}(C) \le \mathbb{F}_2^{y-x}$. -/
def puncturedSectionCode {n : ℕ} (C : LinearCode (ZMod 2) (Fin n))
    (x y : ℕ) (hy : y ≤ n) : LinearCode (ZMod 2) (Fin (y - x)) :=
  C.map (sectionRestrictLinear hy)

theorem puncturedSectionCode_def {n : ℕ} (C : LinearCode (ZMod 2) (Fin n))
    (x y : ℕ) (hy : y ≤ n) :
    puncturedSectionCode C x y hy = C.map (sectionRestrictLinear hy) := by rfl

@[simp]
theorem mem_puncturedSectionCode_iff {n : ℕ} {C : LinearCode (ZMod 2) (Fin n)}
    {x y : ℕ} {hy : y ≤ n} {w : Fin (y - x) → ZMod 2} :
    w ∈ puncturedSectionCode C x y hy ↔
      ∃ c ∈ C, ∀ j : Fin (y - x), c ⟨x + j.val, by omega⟩ = w j := by
  simp [puncturedSectionCode_def, funext_iff]

/-- The shortened section code $s_{x,y}(C) = p_{x,y}(C_{x,y}) \le \mathbb{F}_2^{y-x}$. -/
def shortenedSectionCode {n : ℕ} (C : LinearCode (ZMod 2) (Fin n))
    (x y : ℕ) (hy : y ≤ n) : LinearCode (ZMod 2) (Fin (y - x)) :=
  puncturedSectionCode (supportSubcode C x y) x y hy

theorem shortenedSectionCode_def {n : ℕ} (C : LinearCode (ZMod 2) (Fin n))
    (x y : ℕ) (hy : y ≤ n) :
    shortenedSectionCode C x y hy = puncturedSectionCode (supportSubcode C x y) x y hy := by rfl

@[simp]
theorem mem_shortenedSectionCode_iff {n : ℕ} {C : LinearCode (ZMod 2) (Fin n)}
    {x y : ℕ} {hy : y ≤ n} {w : Fin (y - x) → ZMod 2} :
    w ∈ shortenedSectionCode C x y hy ↔
      ∃ c ∈ C, (∀ i ∉ sectionSet n x y, c i = 0) ∧
        ∀ j : Fin (y - x), c ⟨x + j.val, by omega⟩ = w j := by
  simp only [shortenedSectionCode_def, mem_puncturedSectionCode_iff, mem_supportSubcode_iff]
  tauto

/-- Equivalence between the subtype `sectionSet n x y` and `Fin (y - x)` when $y \le n$. -/
def sectionSetEquivFin {n x y : ℕ} (hy : y ≤ n) :
    sectionSet n x y ≃ Fin (y - x) where
  toFun i := ⟨i.1.val - x, by have := i.2.1; have := i.2.2; omega⟩
  invFun j := ⟨⟨x + j.val, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩⟩
  left_inv i := by ext; have := i.2.1; dsimp; omega
  right_inv j := by ext; dsimp; omega

/-- `puncturedSectionCode` corresponds to `TauCeti.puncture C (sectionSet n x y)`. -/
theorem puncturedSectionCode_eq_map_tauCetiPuncture {n : ℕ}
    (C : LinearCode (ZMod 2) (Fin n)) (x y : ℕ) (hy : y ≤ n) :
    puncturedSectionCode C x y hy =
      (TauCeti.puncture (F := ZMod 2) C (sectionSet n x y)).map
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (sectionSetEquivFin hy).symm).toLinearMap := by
  ext w
  simp only [mem_puncturedSectionCode_iff, Submodule.mem_map, TauCeti.mem_puncture,
    LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply]
  constructor
  · rintro ⟨c, hc, hcw⟩
    refine ⟨fun i : sectionSet n x y ↦ c i.1, ⟨c, hc, fun _ ↦ rfl⟩, ?_⟩
    ext j
    exact hcw j
  · rintro ⟨y', ⟨c, hc, hcy⟩, rfl⟩
    refine ⟨c, hc, fun j ↦ ?_⟩
    exact hcy ((sectionSetEquivFin hy).symm j)

/-- `shortenedSectionCode` corresponds to `TauCeti.shorten C (sectionSet n x y)`. -/
theorem shortenedSectionCode_eq_map_tauCetiShorten {n : ℕ}
    (C : LinearCode (ZMod 2) (Fin n)) (x y : ℕ) (hy : y ≤ n) :
    shortenedSectionCode C x y hy =
      (TauCeti.shorten (F := ZMod 2) C (sectionSet n x y)).map
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (sectionSetEquivFin hy).symm).toLinearMap := by
  ext w
  simp only [mem_shortenedSectionCode_iff, Submodule.mem_map, TauCeti.mem_shorten,
    LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply]
  constructor
  · rintro ⟨c, hc, h0, hcw⟩
    refine ⟨fun i : sectionSet n x y ↦ c i.1, ⟨c, hc, h0, fun _ ↦ rfl⟩, ?_⟩
    ext j
    exact hcw j
  · rintro ⟨y', ⟨c, hc, h0, hcy⟩, rfl⟩
    refine ⟨c, hc, h0, fun j ↦ ?_⟩
    exact hcy ((sectionSetEquivFin hy).symm j)

theorem shortenedSectionCode_le_puncturedSectionCode {n : ℕ}
    (C : LinearCode (ZMod 2) (Fin n)) (x y : ℕ) (hy : y ≤ n) :
    shortenedSectionCode C x y hy ≤ puncturedSectionCode C x y hy := by
  intro w hw
  rcases mem_shortenedSectionCode_iff.mp hw with ⟨c, hc, _, hcw⟩
  exact mem_puncturedSectionCode_iff.mpr ⟨c, hc, hcw⟩

theorem puncturedSectionCode_mono {n : ℕ}
    {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} (h : C₁ ≤ C₂) (x y : ℕ) (hy : y ≤ n) :
    puncturedSectionCode C₁ x y hy ≤ puncturedSectionCode C₂ x y hy :=
  Submodule.map_mono h

theorem shortenedSectionCode_mono {n : ℕ}
    {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} (h : C₁ ≤ C₂) (x y : ℕ) (hy : y ≤ n) :
    shortenedSectionCode C₁ x y hy ≤ shortenedSectionCode C₂ x y hy := by
  apply Submodule.map_mono
  exact inf_le_inf_right _ h

theorem shortenedSectionCode_zero_self_eq_puncturedSectionCode {n : ℕ}
    (C : LinearCode (ZMod 2) (Fin n)) :
    shortenedSectionCode C 0 n le_rfl = puncturedSectionCode C 0 n le_rfl := by
  ext w
  rw [mem_shortenedSectionCode_iff, mem_puncturedSectionCode_iff]
  simp [sectionSet_zero_self]

/-- The quotient module $p_{x,y}(C) / s_{x,y}(C)$ of section cosets. -/
abbrev SectionQuotient {n : ℕ} (C : LinearCode (ZMod 2) (Fin n)) (x y : ℕ) (hy : y ≤ n) :=
  (puncturedSectionCode C x y hy) ⧸
    (shortenedSectionCode C x y hy).comap (puncturedSectionCode C x y hy).subtype

/-- For the full code block $[0, n)$, the quotient $p_{0,n}(C) / s_{0,n}(C)$ contains a single
element (`Subsingleton`), as stated in Section II-B. -/
scoped instance instSubsingletonSectionQuotientZeroSelf {n : ℕ}
    (C : LinearCode (ZMod 2) (Fin n)) :
    Subsingleton (SectionQuotient C 0 n le_rfl) := by
  rw [Submodule.Quotient.subsingleton_iff]
  ext ⟨w, hw⟩
  simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_top, iff_true]
  rwa [shortenedSectionCode_zero_self_eq_puncturedSectionCode]

/-- The affine coset $D = c + s_{x,y}(C) \subseteq \mathbb{F}_2^{y-x}$ represented by $c$. -/
def sectionCosetOfRep {n : ℕ} (C : LinearCode (ZMod 2) (Fin n))
    {x y : ℕ} (hy : y ≤ n) (c : Fin (y - x) → ZMod 2) : Finset (Fin (y - x) → ZMod 2) :=
  @Finset.filter _ (fun w ↦ w - c ∈ shortenedSectionCode C x y hy)
    (Classical.decPred _) univ

@[simp]
theorem mem_sectionCosetOfRep_iff {n : ℕ} {C : LinearCode (ZMod 2) (Fin n)}
    {x y : ℕ} {hy : y ≤ n} {c w : Fin (y - x) → ZMod 2} :
    w ∈ sectionCosetOfRep C hy c ↔ w - c ∈ shortenedSectionCode C x y hy := by
  rw [sectionCosetOfRep, @Finset.mem_filter]
  simp

theorem self_mem_sectionCosetOfRep {n : ℕ} (C : LinearCode (ZMod 2) (Fin n))
    {x y : ℕ} (hy : y ≤ n) (c : Fin (y - x) → ZMod 2) :
    c ∈ sectionCosetOfRep C hy c := by
  rw [mem_sectionCosetOfRep_iff, sub_self]
  exact Submodule.zero_mem _

theorem sectionCosetOfRep_nonempty {n : ℕ} (C : LinearCode (ZMod 2) (Fin n))
    {x y : ℕ} (hy : y ≤ n) (c : Fin (y - x) → ZMod 2) :
    (sectionCosetOfRep C hy c).Nonempty :=
  ⟨c, self_mem_sectionCosetOfRep C hy c⟩

theorem sectionCosetOfRep_eq_iff {n : ℕ} (C : LinearCode (ZMod 2) (Fin n))
    {x y : ℕ} (hy : y ≤ n) (c₁ c₂ : Fin (y - x) → ZMod 2) :
    sectionCosetOfRep C hy c₁ = sectionCosetOfRep C hy c₂ ↔
      c₁ - c₂ ∈ shortenedSectionCode C x y hy := by
  constructor
  · intro h
    have hc₁ := self_mem_sectionCosetOfRep C hy c₁
    rw [h, mem_sectionCosetOfRep_iff] at hc₁
    exact hc₁
  · intro h
    ext w
    simp only [mem_sectionCosetOfRep_iff]
    constructor
    · intro hw
      simpa using Submodule.add_mem _ hw h
    · intro hw
      simpa using Submodule.sub_mem _ hw h

/-! ### Section correlation, CBT entries, and section word concatenation -/

/-- The correlation function $Q(c_x^{y-1}, r_x^{y-1})$ on a section $[x, y)$ ($y \le n$). -/
def sectionCorrelation {n x y : ℕ} (hy : y ≤ n)
    (c : Fin (y - x) → ZMod 2) (s : Fin n → ℝ) : ℝ :=
  ∑ j : Fin (y - x), bitSign (c j) * s ⟨x + j.val, by omega⟩

theorem sectionCorrelation_def {n x y : ℕ} (hy : y ≤ n)
    (c : Fin (y - x) → ZMod 2) (s : Fin n → ℝ) :
    sectionCorrelation hy c s =
      ∑ j : Fin (y - x), bitSign (c j) * s ⟨x + j.val, by omega⟩ := by rfl

/-- Adding the all-ones vector on $[x, y)$ negates `sectionCorrelation`. -/
@[simp]
theorem sectionCorrelation_add_ones {n x y : ℕ} (hy : y ≤ n)
    (c : Fin (y - x) → ZMod 2) (s : Fin n → ℝ) :
    sectionCorrelation hy (c + fun _ ↦ 1) s = -sectionCorrelation hy c s := by
  simp only [sectionCorrelation_def, Pi.add_apply, bitSign_add_one, neg_mul, sum_neg_distrib]

/-- The maximum correlation $Q(D) = \max_{c \in D} Q(c, r_x^{y-1})$ over a nonempty set $D$. -/
def cosetMaxCorrelation {n x y : ℕ} (hy : y ≤ n)
    (D : Finset (Fin (y - x) → ZMod 2)) (hD : D.Nonempty) (s : Fin n → ℝ) : ℝ :=
  (D.image fun c ↦ sectionCorrelation hy c s).max' (hD.image _)

theorem cosetMaxCorrelation_def {n x y : ℕ} (hy : y ≤ n)
    (D : Finset (Fin (y - x) → ZMod 2)) (hD : D.Nonempty) (s : Fin n → ℝ) :
    cosetMaxCorrelation hy D hD s =
      (D.image fun c ↦ sectionCorrelation hy c s).max' (hD.image _) := by rfl

theorem cosetMaxCorrelation_congr_set {n x y : ℕ} (hy : y ≤ n)
    {D₁ D₂ : Finset (Fin (y - x) → ZMod 2)} (hEq : D₁ = D₂)
    (hD₁ : D₁.Nonempty) (hD₂ : D₂.Nonempty) (s : Fin n → ℝ) :
    cosetMaxCorrelation hy D₁ hD₁ s = cosetMaxCorrelation hy D₂ hD₂ s := by
  subst hEq; rfl

theorem sectionCorrelation_le_cosetMaxCorrelation {n x y : ℕ} (hy : y ≤ n)
    (D : Finset (Fin (y - x) → ZMod 2)) (hD : D.Nonempty) (s : Fin n → ℝ)
    {c : Fin (y - x) → ZMod 2} (hc : c ∈ D) :
    sectionCorrelation hy c s ≤ cosetMaxCorrelation hy D hD s :=
  le_max' (D.image fun c' ↦ sectionCorrelation hy c' s)
    (sectionCorrelation hy c s)
    (mem_image_of_mem (fun c' ↦ sectionCorrelation hy c' s) hc)

theorem cosetMaxCorrelation_le_iff {n x y : ℕ} (hy : y ≤ n)
    (D : Finset (Fin (y - x) → ZMod 2)) (hD : D.Nonempty) (s : Fin n → ℝ) (q : ℝ) :
    cosetMaxCorrelation hy D hD s ≤ q ↔ ∀ c ∈ D, sectionCorrelation hy c s ≤ q := by
  rw [cosetMaxCorrelation_def, Finset.max'_le_iff]
  constructor
  · intro h c hc
    exact h (sectionCorrelation hy c s)
      (mem_image_of_mem (fun c' ↦ sectionCorrelation hy c' s) hc)
  · intro h y hy'
    rcases mem_image.mp hy' with ⟨c, hc, rfl⟩
    exact h c hc

theorem exists_mem_eq_cosetMaxCorrelation {n x y : ℕ} (hy : y ≤ n)
    (D : Finset (Fin (y - x) → ZMod 2)) (hD : D.Nonempty) (s : Fin n → ℝ) :
    ∃ l ∈ D, sectionCorrelation hy l s = cosetMaxCorrelation hy D hD s := by
  have hmem : cosetMaxCorrelation hy D hD s ∈ D.image (fun c ↦ sectionCorrelation hy c s) :=
    max'_mem (D.image fun c ↦ sectionCorrelation hy c s) (hD.image _)
  rcases mem_image.mp hmem with ⟨l, hl, hq⟩
  exact ⟨l, hl, hq⟩

/-- An entry of the Composite Branch Table (CBT) $T_{x,y}[v]$. -/
@[ext]
structure CBTEntry (m : ℕ) where
  /-- Most probable coset representative $l(D) \in \mathbb{F}_2^m$. -/
  l : Fin m → ZMod 2
  /-- Maximum correlation $Q(D) = Q(l(D), r_x^{y-1}) \in \mathbb{R}$. -/
  q : ℝ

/-- Canonical CBT entry $T_{x,y}[v]$ for a nonempty coset $D$. -/
def mkCBTEntry {n x y : ℕ} (hy : y ≤ n)
    (D : Finset (Fin (y - x) → ZMod 2)) (hD : D.Nonempty) (s : Fin n → ℝ) :
    CBTEntry (y - x) where
  l := (exists_mem_eq_cosetMaxCorrelation hy D hD s).choose
  q := cosetMaxCorrelation hy D hD s

@[simp]
theorem mkCBTEntry_q {n x y : ℕ} (hy : y ≤ n)
    (D : Finset (Fin (y - x) → ZMod 2)) (hD : D.Nonempty) (s : Fin n → ℝ) :
    (mkCBTEntry hy D hD s).q = cosetMaxCorrelation hy D hD s := by rfl

theorem mkCBTEntry_l_spec {n x y : ℕ} (hy : y ≤ n)
    (D : Finset (Fin (y - x) → ZMod 2)) (hD : D.Nonempty) (s : Fin n → ℝ) :
    (mkCBTEntry hy D hD s).l ∈ D ∧
      sectionCorrelation hy (mkCBTEntry hy D hD s).l s = (mkCBTEntry hy D hD s).q :=
  (exists_mem_eq_cosetMaxCorrelation hy D hD s).choose_spec

/-- Concatenates a left word on $[x, z)$ and a right word on $[z, y)$ into a word on $[x, y)$. -/
def concatSectionWords {x z y : ℕ} (hxz : x ≤ z) (hzy : z ≤ y)
    (cL : Fin (z - x) → ZMod 2) (cR : Fin (y - z) → ZMod 2)
    (j : Fin (y - x)) : ZMod 2 :=
  if hlt : j.val < z - x then
    cL ⟨j.val, hlt⟩
  else
    cR ⟨j.val - (z - x), by omega⟩

/-- Left projection of a section word on $[x, y)$ onto $[x, z)$. -/
def leftSectionProj {x z y : ℕ} (hzy : z ≤ y)
    (c : Fin (y - x) → ZMod 2) (j : Fin (z - x)) : ZMod 2 :=
  c ⟨j.val, by omega⟩

/-- Right projection of a section word on $[x, y)$ onto $[z, y)$. -/
def rightSectionProj {x z y : ℕ} (hxz : x ≤ z)
    (c : Fin (y - x) → ZMod 2) (j : Fin (y - z)) : ZMod 2 :=
  c ⟨(z - x) + j.val, by omega⟩

@[simp]
theorem leftSectionProj_concatSectionWords {x z y : ℕ} (hxz : x ≤ z) (hzy : z ≤ y)
    (cL : Fin (z - x) → ZMod 2) (cR : Fin (y - z) → ZMod 2) :
    leftSectionProj hzy (concatSectionWords hxz hzy cL cR) = cL := by
  ext j; simp [leftSectionProj, concatSectionWords, j.isLt]

@[simp]
theorem rightSectionProj_concatSectionWords {x z y : ℕ} (hxz : x ≤ z) (hzy : z ≤ y)
    (cL : Fin (z - x) → ZMod 2) (cR : Fin (y - z) → ZMod 2) :
    rightSectionProj hxz (concatSectionWords hxz hzy cL cR) = cR := by
  ext j
  have hnotlt : ¬ ((z - x) + j.val < z - x) := by omega
  simp [rightSectionProj, concatSectionWords, hnotlt]

@[simp]
theorem concatSectionWords_left_right {x z y : ℕ} (hxz : x ≤ z) (hzy : z ≤ y)
    (c : Fin (y - x) → ZMod 2) :
    concatSectionWords hxz hzy (leftSectionProj hzy c) (rightSectionProj hxz c) = c := by
  ext j
  by_cases hlt : j.val < z - x
  · simp [concatSectionWords, leftSectionProj, hlt]
  · have heq : (z - x) + (j.val - (z - x)) = j.val := by omega
    simp [concatSectionWords, rightSectionProj, hlt, heq]

theorem concatSectionWords_apply_lt {x z y : ℕ} (hxz : x ≤ z) (hzy : z ≤ y)
    (cL : Fin (z - x) → ZMod 2) (cR : Fin (y - z) → ZMod 2)
    (j : Fin (y - x)) (hlt : j.val < z - x) :
    concatSectionWords hxz hzy cL cR j = cL ⟨j.val, hlt⟩ := by
  simp [concatSectionWords, hlt]

theorem concatSectionWords_apply_ge {x z y : ℕ} (hxz : x ≤ z) (hzy : z ≤ y)
    (cL : Fin (z - x) → ZMod 2) (cR : Fin (y - z) → ZMod 2)
    (j : Fin (y - x)) (hge : ¬ (j.val < z - x)) :
    concatSectionWords hxz hzy cL cR j = cR ⟨j.val - (z - x), by omega⟩ := by
  simp [concatSectionWords, hge]

theorem leftSectionProj_apply {x z y : ℕ} (hzy : z ≤ y)
    (c : Fin (y - x) → ZMod 2) (j : Fin (z - x)) :
    leftSectionProj hzy c j = c ⟨j.val, by omega⟩ := by rfl

theorem rightSectionProj_apply {x z y : ℕ} (hxz : x ≤ z)
    (c : Fin (y - x) → ZMod 2) (j : Fin (y - z)) :
    rightSectionProj hxz c j = c ⟨(z - x) + j.val, by omega⟩ := by rfl

theorem leftSectionProj_add {x z y : ℕ} (hzy : z ≤ y)
    (c₁ c₂ : Fin (y - x) → ZMod 2) :
    leftSectionProj hzy (c₁ + c₂) = leftSectionProj hzy c₁ + leftSectionProj hzy c₂ := by
  ext j; rfl

theorem rightSectionProj_add {x z y : ℕ} (hxz : x ≤ z)
    (c₁ c₂ : Fin (y - x) → ZMod 2) :
    rightSectionProj hxz (c₁ + c₂) = rightSectionProj hxz c₁ + rightSectionProj hxz c₂ := by
  ext j; rfl

theorem concatSectionWords_add {x z y : ℕ} (hxz : x ≤ z) (hzy : z ≤ y)
    (cL₁ cL₂ : Fin (z - x) → ZMod 2) (cR₁ cR₂ : Fin (y - z) → ZMod 2) :
    concatSectionWords hxz hzy (cL₁ + cL₂) (cR₁ + cR₂) =
      concatSectionWords hxz hzy cL₁ cR₁ + concatSectionWords hxz hzy cL₂ cR₂ := by
  ext j
  by_cases hlt : j.val < z - x <;> simp [concatSectionWords, hlt]

theorem concatSectionWords_zero {x z y : ℕ} (hxz : x ≤ z) (hzy : z ≤ y) :
    concatSectionWords hxz hzy 0 0 = 0 := by
  ext j; by_cases hlt : j.val < z - x <;> simp [concatSectionWords, hlt]

theorem sectionCorrelation_concatSectionWords {n x z y : ℕ}
    (hxz : x ≤ z) (hzy : z ≤ y) (hy : y ≤ n)
    (cL : Fin (z - x) → ZMod 2) (cR : Fin (y - z) → ZMod 2) (s : Fin n → ℝ) :
    sectionCorrelation hy (concatSectionWords hxz hzy cL cR) s =
      sectionCorrelation (hzy.trans hy) cL s + sectionCorrelation hy cR s := by
  unfold sectionCorrelation
  let e : Fin (z - x) ⊕ Fin (y - z) ≃ Fin (y - x) :=
    { toFun := fun
        | Sum.inl j => ⟨j.val, by omega⟩
        | Sum.inr j => ⟨(z - x) + j.val, by omega⟩
      invFun := fun k =>
        if hlt : k.val < z - x then Sum.inl ⟨k.val, hlt⟩
        else Sum.inr ⟨k.val - (z - x), by omega⟩
      left_inv := fun
        | Sum.inl j => by dsimp; simp [j.isLt]
        | Sum.inr j => by
          dsimp
          have hnotlt : ¬ ((z - x) + j.val < z - x) := by omega
          simp [hnotlt]
      right_inv := fun k => by
        dsimp
        by_cases hlt : k.val < z - x
        · simp [hlt]
        · simp only [hlt, ↓reduceDIte]; ext; dsimp; omega }
  rw [← e.sum_comp, Fintype.sum_sum_type]
  congr 1
  · refine Fintype.sum_congr _ _ fun j ↦ ?_
    simp [e, concatSectionWords, j.isLt]
  · refine Fintype.sum_congr _ _ fun j ↦ ?_
    have hnotlt : ¬ ((z - x) + j.val < z - x) := by omega
    have hidx : x + ((z - x) + j.val) = z + j.val := by omega
    simp only [e, Equiv.coe_fn_mk, concatSectionWords, hnotlt, ↓reduceDIte,
      Nat.add_sub_cancel_left, Fin.eta]
    congr 2; ext; exact hidx

/-- Concatenating $c_L \in s_{x,z}(C)$ and $c_R \in s_{z,y}(C)$ lies in $s_{x,y}(C)$. -/
theorem concatSectionWords_mem_shortenedSectionCode {n x z y : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} (hxz : x ≤ z) (hzy : z ≤ y) (hy : y ≤ n)
    {cL : Fin (z - x) → ZMod 2} {cR : Fin (y - z) → ZMod 2}
    (hcL : cL ∈ shortenedSectionCode C x z (hzy.trans hy))
    (hcR : cR ∈ shortenedSectionCode C z y hy) :
    concatSectionWords hxz hzy cL cR ∈ shortenedSectionCode C x y hy := by
  rcases mem_shortenedSectionCode_iff.mp hcL with ⟨u, huC, hu0, hucL⟩
  rcases mem_shortenedSectionCode_iff.mp hcR with ⟨v, hvC, hv0, hvcR⟩
  refine mem_shortenedSectionCode_iff.mpr ⟨u + v, C.add_mem huC hvC, ?_, ?_⟩
  · intro i hi
    have hiu : i ∉ sectionSet n x z := by
      simp only [mem_sectionSet_iff, not_and, not_lt] at hi ⊢; intro h; omega
    have hiv : i ∉ sectionSet n z y := by
      simp only [mem_sectionSet_iff, not_and, not_lt] at hi ⊢; intro h; omega
    simp [hu0 i hiu, hv0 i hiv]
  · intro j
    by_cases hlt : j.val < z - x
    · have hjv : (⟨x + j.val, by omega⟩ : Fin n) ∉ sectionSet n z y := by
        simp only [mem_sectionSet_iff, not_and]; omega
      simp [concatSectionWords, hlt, hv0 _ hjv, hucL ⟨j.val, hlt⟩]
    · have hju : (⟨x + j.val, by omega⟩ : Fin n) ∉ sectionSet n x z := by
        simp only [mem_sectionSet_iff, not_and, not_lt]; intro _; omega
      have hidx : (⟨x + j.val, by omega⟩ : Fin n) = ⟨z + (j.val - (z - x)), by omega⟩ := by
        ext; dsimp; omega
      simp only [Pi.add_apply, hu0 _ hju, zero_add, concatSectionWords, hlt, ↓reduceDIte]
      rw [hidx, hvcR ⟨j.val - (z - x), by omega⟩]

/-- Left projection maps $p_{x,y}(C)$ into $p_{x,z}(C)$. -/
theorem leftSectionProj_mem_puncturedSectionCode {n x z y : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} (hzy : z ≤ y) (hy : y ≤ n)
    {w : Fin (y - x) → ZMod 2} (hw : w ∈ puncturedSectionCode C x y hy) :
    leftSectionProj hzy w ∈ puncturedSectionCode C x z (hzy.trans hy) := by
  rcases mem_puncturedSectionCode_iff.mp hw with ⟨c, hcC, hcw⟩
  refine mem_puncturedSectionCode_iff.mpr ⟨c, hcC, fun j ↦ ?_⟩
  exact hcw ⟨j.val, by omega⟩

/-- Right projection maps $p_{x,y}(C)$ into $p_{z,y}(C)$. -/
theorem rightSectionProj_mem_puncturedSectionCode {n x z y : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} (hxz : x ≤ z) (hy : y ≤ n)
    {w : Fin (y - x) → ZMod 2} (hw : w ∈ puncturedSectionCode C x y hy) :
    rightSectionProj hxz w ∈ puncturedSectionCode C z y hy := by
  rcases mem_puncturedSectionCode_iff.mp hw with ⟨c, hcC, hcw⟩
  refine mem_puncturedSectionCode_iff.mpr ⟨c, hcC, fun j ↦ ?_⟩
  have hidx : (⟨z + j.val, by omega⟩ : Fin n) = ⟨x + ((z - x) + j.val), by omega⟩ := by
    ext; dsimp; omega
  rw [hidx, hcw ⟨(z - x) + j.val, by omega⟩]
  rfl

/-- Horizontal concatenation of two matrices over $[x, z)$ and $[z, y)$ into a matrix over
$[x, y)$. -/
def concatCols {r x z y : ℕ} (hxz : x ≤ z) (hzy : z ≤ y)
    (A : Matrix (Fin r) (Fin (z - x)) (ZMod 2))
    (B : Matrix (Fin r) (Fin (y - z)) (ZMod 2)) :
    Matrix (Fin r) (Fin (y - x)) (ZMod 2) :=
  Matrix.of fun i j ↦ concatSectionWords hxz hzy (A.row i) (B.row i) j

theorem vecMul_concatCols {r x z y : ℕ} (hxz : x ≤ z) (hzy : z ≤ y)
    (A : Matrix (Fin r) (Fin (z - x)) (ZMod 2))
    (B : Matrix (Fin r) (Fin (y - z)) (ZMod 2)) (u : Fin r → ZMod 2) :
    u ᵥ* concatCols hxz hzy A B = concatSectionWords hxz hzy (u ᵥ* A) (u ᵥ* B) := by
  ext j
  by_cases hlt : j.val < z - x
  · simp [Matrix.vecMul, dotProduct, concatCols, concatSectionWords, Matrix.row, hlt]
  · simp [Matrix.vecMul, dotProduct, concatCols, concatSectionWords, Matrix.row, hlt]

theorem leftSectionProj_vecMul_concatCols {r x z y : ℕ} (hxz : x ≤ z) (hzy : z ≤ y)
    (A : Matrix (Fin r) (Fin (z - x)) (ZMod 2))
    (B : Matrix (Fin r) (Fin (y - z)) (ZMod 2)) (u : Fin r → ZMod 2) :
    leftSectionProj hzy (u ᵥ* concatCols hxz hzy A B) = u ᵥ* A := by
  rw [vecMul_concatCols, leftSectionProj_concatSectionWords]

theorem rightSectionProj_vecMul_concatCols {r x z y : ℕ} (hxz : x ≤ z) (hzy : z ≤ y)
    (A : Matrix (Fin r) (Fin (z - x)) (ZMod 2))
    (B : Matrix (Fin r) (Fin (y - z)) (ZMod 2)) (u : Fin r → ZMod 2) :
    rightSectionProj hxz (u ᵥ* concatCols hxz hzy A B) = u ᵥ* B := by
  rw [vecMul_concatCols, rightSectionProj_concatSectionWords]

/-! ### Section generator bases and Equation (4) (`\label{mMSF}`) -/

/-- A full-rank generator basis of a section $[a, b)$ of a linear code $C$:
$G^{(s)}$ generates $s_{a,b}(C)$, $\begin{pmatrix} G^{(s)} \\ G' \end{pmatrix}$ generates
$p_{a,b}(C)$, and all rows are linearly independent (giving a 1-to-1 correspondence between
$v \in \mathbb{F}_2^{k'}$ and cosets $D \in p_{a,b}(C)/s_{a,b}(C)$). -/
structure SectionBasis {n : ℕ} (C : LinearCode (ZMod 2) (Fin n))
    (a b : ℕ) (hb : b ≤ n) (kS k' : ℕ) where
  /-- Full-rank generator matrix $G_{a,b}^{(s)}$ of $s_{a,b}(C)$. -/
  Gs : Matrix (Fin kS) (Fin (b - a)) (ZMod 2)
  /-- Complementary coset generator matrix $G_{a,b}'$ for $p_{a,b}(C) / s_{a,b}(C)$. -/
  G' : Matrix (Fin k') (Fin (b - a)) (ZMod 2)
  /-- $G_{a,b}^{(s)}$ generates $s_{a,b}(C)$. -/
  Gs_gen : (shortenedSectionCode C a b hb).IsGeneratorMatrix Gs
  /-- $\begin{pmatrix} G_{a,b}^{(s)} \\ G_{a,b}' \end{pmatrix}$ generates $p_{a,b}(C)$. -/
  Gp_gen : (puncturedSectionCode C a b hb).IsGeneratorMatrix (Matrix.fromRows Gs G')
  /-- All rows of $\begin{pmatrix} G_{a,b}^{(s)} \\ G_{a,b}' \end{pmatrix}$ are linearly
  independent. -/
  rows_linIndep : LinearIndependent (ZMod 2) (Matrix.fromRows Gs G').row

namespace SectionBasis

variable {n a b kS k' : ℕ} {C : LinearCode (ZMod 2) (Fin n)} {hb : b ≤ n}
variable (B : SectionBasis C a b hb kS k')

/-- The combined full-rank generator matrix $G_{a,b}^{(p)} = \begin{pmatrix} G^{(s)} \\ G'
\end{pmatrix}$ of $p_{a,b}(C)$. -/
abbrev Gp : Matrix (Fin kS ⊕ Fin k') (Fin (b - a)) (ZMod 2) :=
  Matrix.fromRows B.Gs B.G'

/-- Encoding linear equivalence $(\mathbb{F}_2^{k_S} \oplus \mathbb{F}_2^{k'}) \simeq_{\mathbb{F}_2}
p_{a,b}(C)$. -/
def encodingEquiv : (Fin kS ⊕ Fin k' → ZMod 2) ≃ₗ[ZMod 2] puncturedSectionCode C a b hb :=
  B.Gp_gen.encodingEquiv B.rows_linIndep

theorem vecMul_fromRows_eq (uS : Fin kS → ZMod 2) (uC : Fin k' → ZMod 2) :
    Sum.elim uS uC ᵥ* B.Gp = (uS ᵥ* B.Gs) + (uC ᵥ* B.G') := by
  ext j
  simp [Gp, Matrix.vecMul, dotProduct, Fintype.sum_sum_type]

private lemma isGen_eq {ι ρ : Type*} [Fintype ρ] {C : LinearCode (ZMod 2) ι}
    {G : Matrix ρ ι (ZMod 2)} (h : C.IsGeneratorMatrix G) : G.generatedBy = C :=
  (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp h

/-- Every codeword $w \in p_{a,b}(C)$ admits a unique decomposition $w = u_S G^{(s)} + v G'$. -/
theorem existsUnique_decomp {w : Fin (b - a) → ZMod 2}
    (hw : w ∈ puncturedSectionCode C a b hb) :
    ∃! p : (Fin kS → ZMod 2) × (Fin k' → ZMod 2), (p.1 ᵥ* B.Gs) + (p.2 ᵥ* B.G') = w := by
  let coeff := B.encodingEquiv.symm ⟨w, hw⟩
  refine ⟨(coeff ∘ Sum.inl, coeff ∘ Sum.inr), ?_, ?_⟩
  · dsimp only
    have heq := B.Gp_gen.vecMul_encodingEquiv_symm_apply B.rows_linIndep ⟨w, hw⟩
    have helim : Sum.elim (coeff ∘ Sum.inl) (coeff ∘ Sum.inr) = coeff := by
      ext x; cases x <;> rfl
    rw [← B.vecMul_fromRows_eq, helim]
    exact heq
  · rintro ⟨uS, uC⟩ h
    have heq : B.encodingEquiv (Sum.elim uS uC) = ⟨w, hw⟩ := by
      apply Subtype.ext
      change ((B.Gp_gen.encodingEquiv B.rows_linIndep) (Sum.elim uS uC) : Fin (b - a) → ZMod 2) = w
      rw [B.Gp_gen.coe_encodingEquiv_apply B.rows_linIndep, B.vecMul_fromRows_eq]
      exact h
    have hcoeff : Sum.elim uS uC = coeff := by
      change Sum.elim uS uC = B.encodingEquiv.symm ⟨w, hw⟩
      rw [← heq]
      exact (B.encodingEquiv.symm_apply_apply _).symm
    exact Prod.ext (by ext r; exact congr_fun hcoeff (Sum.inl r))
      (by ext r; exact congr_fun hcoeff (Sum.inr r))

/-- Linear independence of the rows of $G^{(s)}$. -/
theorem Gs_linIndep : LinearIndependent (ZMod 2) B.Gs.row :=
  B.rows_linIndep.comp Sum.inl Sum.inl_injective

/-- Every vector $v G'$ belongs to $p_{a,b}(C)$. -/
theorem vecMul_G'_mem_punctured (v : Fin k' → ZMod 2) :
    v ᵥ* B.G' ∈ puncturedSectionCode C a b hb := by
  rw [← isGen_eq B.Gp_gen, Matrix.mem_generatedBy_iff]
  refine ⟨Sum.elim 0 v, ?_⟩
  rw [B.vecMul_fromRows_eq, Matrix.zero_vecMul, zero_add]

/-- A combination $v G'$ lies in $s_{a,b}(C)$ if and only if $v = 0$. -/
theorem vecMul_G'_mem_shortened_iff (v : Fin k' → ZMod 2) :
    v ᵥ* B.G' ∈ shortenedSectionCode C a b hb ↔ v = 0 := by
  constructor
  · intro hv
    rw [← isGen_eq B.Gs_gen, Matrix.mem_generatedBy_iff] at hv
    rcases hv with ⟨uS, huS⟩
    have hmem : v ᵥ* B.G' ∈ puncturedSectionCode C a b hb := B.vecMul_G'_mem_punctured v
    have huniq := (B.existsUnique_decomp hmem).unique
      (y₁ := (0, v)) (y₂ := (uS, 0))
      (by simp) (by simpa using huS)
    exact congrArg Prod.snd huniq
  · rintro rfl
    simp

/-- **Section II-B Coset Bijection**: There is a 1-to-1 linear correspondence between
$v \in \mathbb{F}_2^{k'_{a,b}}$ (representing $v G'_{a,b}$) and cosets
$D \in p_{a,b}(C) / s_{a,b}(C)$. -/
def cosetEquiv : (Fin k' → ZMod 2) ≃ₗ[ZMod 2] SectionQuotient C a b hb :=
  LinearEquiv.ofBijective
    { toFun := fun v ↦
        Submodule.Quotient.mk ⟨v ᵥ* B.G', B.vecMul_G'_mem_punctured v⟩
      map_add' := fun v₁ v₂ ↦ by
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext; simp [Matrix.add_vecMul]
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext; simp [Matrix.smul_vecMul] }
    ⟨fun v₁ v₂ h ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at h
      rw [Submodule.Quotient.eq] at h
      simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub] at h
      rw [← Matrix.sub_vecMul, B.vecMul_G'_mem_shortened_iff] at h
      exact sub_eq_zero.mp h,
     fun q ↦ by
      refine Quotient.inductionOn' q fun ⟨w, hw⟩ ↦ ?_
      obtain ⟨⟨uS, v⟩, huv, _⟩ := B.existsUnique_decomp hw
      refine ⟨v, ?_⟩
      change Submodule.Quotient.mk (⟨v ᵥ* B.G', B.vecMul_G'_mem_punctured v⟩ :
          puncturedSectionCode C a b hb) =
        Submodule.Quotient.mk (⟨w, hw⟩ : puncturedSectionCode C a b hb)
      rw [Submodule.Quotient.eq]
      simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub]
      have hdiff : v ᵥ* B.G' - w = -(uS ᵥ* B.Gs) := by rw [← huv]; abel
      rw [hdiff]
      apply Submodule.neg_mem
      rw [← isGen_eq B.Gs_gen, Matrix.mem_generatedBy_iff]
      exact ⟨uS, rfl⟩⟩

/-- The section coset $D_v = v G'_{a,b} + s_{a,b}(C)$ equals the image
$\{a' G^{(s)}_{a,b} + v G'_{a,b} \mid a' \in \mathbb{F}_2^{k_S}\}$. -/
theorem sectionCosetOfRep_eq_image (v : Fin k' → ZMod 2) :
    sectionCosetOfRep C hb (v ᵥ* B.G') =
      univ.image fun a' : Fin kS → ZMod 2 ↦ (a' ᵥ* B.Gs) + (v ᵥ* B.G') := by
  ext w
  rw [mem_sectionCosetOfRep_iff, ← isGen_eq B.Gs_gen, Matrix.mem_generatedBy_iff]
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨a', ha'⟩
    exact ⟨a', by rw [ha', sub_add_cancel]⟩
  · rintro ⟨a', rfl⟩
    exact ⟨a', by abel⟩

/-- The CBT maximum correlation entry $T_{a,b}[v].q = \max_{c \in D_v} Q(c, r_a^{b-1})$
directly on the genuine section coset $D_v = v G'_{a,b} + s_{a,b}(C)$. -/
def cbtQ (s : Fin n → ℝ) (v : Fin k' → ZMod 2) : ℝ :=
  cosetMaxCorrelation hb (sectionCosetOfRep C hb (v ᵥ* B.G'))
    (sectionCosetOfRep_nonempty C hb (v ᵥ* B.G')) s

theorem cbtQ_def (s : Fin n → ℝ) (v : Fin k' → ZMod 2) :
    B.cbtQ s v = cosetMaxCorrelation hb (sectionCosetOfRep C hb (v ᵥ* B.G'))
      (sectionCosetOfRep_nonempty C hb (v ᵥ* B.G')) s := by rfl

include B in
/-- Dimension identities for a `SectionBasis`: $k_S = \dim s_{a,b}(C)$ and
$k_S + k' = \dim p_{a,b}(C)$. -/
theorem dim_shortened :
    kS = Module.finrank (ZMod 2) (shortenedSectionCode C a b hb) := by
  simpa using TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    B.Gs_gen B.Gs_linIndep

include B in
theorem dim_punctured :
    kS + k' = Module.finrank (ZMod 2) (puncturedSectionCode C a b hb) := by
  simpa using TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    B.Gp_gen B.rows_linIndep

end SectionBasis

private lemma exists_fin_basis_extension {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] {S P : Submodule (ZMod 2) V} (hSP : S ≤ P)
    {k : ℕ} {g : Fin k → V} (hli : LinearIndependent (ZMod 2) g)
    (hspan : Submodule.span (ZMod 2) (Set.range g) = S) :
    ∃ (m : ℕ) (h : Fin m → V),
      LinearIndependent (ZMod 2) (Sum.elim g h) ∧
      Submodule.span (ZMod 2) (Set.range (Sum.elim g h)) = P := by
  have hsub : Set.range g ⊆ (P : Set V) := by
    intro v hv
    exact hSP (hspan ▸ Submodule.subset_span hv)
  let hli_id := hli.linearIndepOn_id
  let t := hli_id.extend hsub
  have hg_sub_t : Set.range g ⊆ t := hli_id.subset_extend hsub
  have ht_li : LinearIndepOn (ZMod 2) id t := hli_id.linearIndepOn_extend hsub
  have ht_span : Submodule.span (ZMod 2) t = P := by
    rw [hli_id.span_extend_eq_span hsub, Submodule.span_eq]
  let rem : Set V := t \ Set.range g
  let _ : Fintype rem := (Set.toFinite rem).fintype
  let e : Fin (Fintype.card rem) ≃ rem := (Fintype.equivFin rem).symm
  let h : Fin (Fintype.card rem) → V := fun i ↦ (e i).1
  have hrange : Set.range (Sum.elim g h) = t := by
    ext v
    simp only [Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact hg_sub_t ⟨i, rfl⟩
      · exact (e j).2.1
    · intro hv
      by_cases hvg : v ∈ Set.range g
      · exact Or.inl hvg
      · exact Or.inr ⟨e.symm ⟨v, hv, hvg⟩, by simp [h]⟩
  have hinj : Function.Injective (Sum.elim g h) := by
    intro x y hxy
    cases x with
    | inl i =>
      cases y with
      | inl i' => exact congrArg Sum.inl (hli.injective hxy)
      | inr j' => exact absurd ⟨i, hxy⟩ (e j').2.2
    | inr j =>
      cases y with
      | inl i' => exact absurd ⟨i', hxy.symm⟩ (e j).2.2
      | inr j' => exact congrArg Sum.inr (e.injective (Subtype.ext hxy))
  refine ⟨Fintype.card rem, h, ?_, ?_⟩
  · have hcomp := ht_li.linearIndependent.comp
      (fun x : Fin k ⊕ Fin (Fintype.card rem) ↦ (⟨Sum.elim g h x, hrange ▸ ⟨x, rfl⟩⟩ : t))
      (fun x y hxy ↦ hinj (congrArg Subtype.val hxy))
    exact hcomp
  · rw [hrange, ht_span]

/-- Every linear code $C$ on any section $[a, b)$ ($b \le n$) admits a full-rank `SectionBasis`. -/
theorem exists_sectionBasis {n a b : ℕ} (C : LinearCode (ZMod 2) (Fin n)) (hb : b ≤ n) :
    ∃ (kS k' : ℕ), Nonempty (SectionBasis C a b hb kS k') := by
  obtain ⟨Gs, hGs_gen, hGs_li⟩ :=
    TauCeti.LinearCode.exists_isGeneratorMatrix (shortenedSectionCode C a b hb)
  have hspan : Submodule.span (ZMod 2) (Set.range Gs.row) = shortenedSectionCode C a b hb := by
    rw [← Matrix.generatedBy_eq_span_rows, SectionBasis.isGen_eq hGs_gen]
  obtain ⟨k', h, hli, hspanP⟩ := exists_fin_basis_extension
    (shortenedSectionCode_le_puncturedSectionCode C a b hb) hGs_li hspan
  let G' : Matrix (Fin k') (Fin (b - a)) (ZMod 2) := Matrix.of h
  have hrow : (Matrix.fromRows Gs G').row = Sum.elim Gs.row h := by
    ext x c; cases x <;> rfl
  refine ⟨Module.finrank (ZMod 2) (shortenedSectionCode C a b hb), k', ⟨{
    Gs := Gs
    G' := G'
    Gs_gen := hGs_gen
    Gp_gen := by
      rw [TauCeti.LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_eq_span_rows, hrow]
      exact hspanP
    rows_linIndep := by rw [hrow]; exact hli }⟩⟩

/-- **Equation (4) (`\label{mMSF}`, Section II-B)**: Block-partitioned generator decomposition of
a linear code $C$ on a split section $x \le z \le y \le n$, directly linking the four block rows
to $s_{x,z}(C)$, $s_{z,y}(C)$, $s_{x,y}(C)$, and $p_{x,y}(C)$ with zero assumed transition
matrices. -/
structure SplitSectionBasis {n x z y : ℕ} (C : LinearCode (ZMod 2) (Fin n))
    (hxz : x ≤ z) (hzy : z ≤ y) (hy : y ≤ n)
    (kSL kSR kCL kCR k'' k' : ℕ) where
  /-- Left subsection generator basis on $[x, z)$. -/
  BL : SectionBasis C x z (hzy.trans hy) kSL kCL
  /-- Right subsection generator basis on $[z, y)$. -/
  BR : SectionBasis C z y hy kSR kCR
  /-- Left block $G_{x,y}^{(00)}$ of $G_{x,y}''$. -/
  G00 : Matrix (Fin k'') (Fin (z - x)) (ZMod 2)
  /-- Right block $G_{x,y}^{(01)}$ of $G_{x,y}''$. -/
  G01 : Matrix (Fin k'') (Fin (y - z)) (ZMod 2)
  /-- Left block $G_{x,y}^{(10)}$ of $G_{x,y}'$. -/
  G10 : Matrix (Fin k') (Fin (z - x)) (ZMod 2)
  /-- Right block $G_{x,y}^{(11)}$ of $G_{x,y}'$. -/
  G11 : Matrix (Fin k') (Fin (y - z)) (ZMod 2)
  /-- The top three blocks generate $s_{x,y}(C)$. -/
  Gs_gen :
    (shortenedSectionCode C x y hy).IsGeneratorMatrix
      (Matrix.fromRows
        (Matrix.fromRows (concatCols hxz hzy BL.Gs 0) (concatCols hxz hzy 0 BR.Gs))
        (concatCols hxz hzy G00 G01))
  /-- All four blocks generate $p_{x,y}(C)$. -/
  Gp_gen :
    (puncturedSectionCode C x y hy).IsGeneratorMatrix
      (Matrix.fromRows
        (Matrix.fromRows
          (Matrix.fromRows (concatCols hxz hzy BL.Gs 0) (concatCols hxz hzy 0 BR.Gs))
          (concatCols hxz hzy G00 G01))
        (concatCols hxz hzy G10 G11))
  /-- All rows of $G_{x,y}^{(p)}$ are linearly independent. -/
  rows_linIndep :
    LinearIndependent (ZMod 2)
      (Matrix.fromRows
        (Matrix.fromRows
          (Matrix.fromRows (concatCols hxz hzy BL.Gs 0) (concatCols hxz hzy 0 BR.Gs))
          (concatCols hxz hzy G00 G01))
        (concatCols hxz hzy G10 G11)).row

namespace SplitSectionBasis

variable {n x z y kSL kSR kCL kCR k'' k' : ℕ}
variable {C : LinearCode (ZMod 2) (Fin n)} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
variable (B : SplitSectionBasis C hxz hzy hy kSL kSR kCL kCR k'' k')

/-- The block $G_{x,y}'' = \begin{pmatrix} G_{x,y}^{(00)} & G_{x,y}^{(01)} \end{pmatrix}$. -/
def G'' : Matrix (Fin k'') (Fin (y - x)) (ZMod 2) :=
  concatCols hxz hzy B.G00 B.G01

theorem G''_def : B.G'' = concatCols hxz hzy B.G00 B.G01 := by rfl

/-- The coset generator block $G_{x,y}' = \begin{pmatrix} G_{x,y}^{(10)} & G_{x,y}^{(11)}
\end{pmatrix}$. -/
def G' : Matrix (Fin k') (Fin (y - x)) (ZMod 2) :=
  concatCols hxz hzy B.G10 B.G11

theorem G'_def : B.G' = concatCols hxz hzy B.G10 B.G11 := by rfl

/-- The shortened generator matrix $G_{x,y}^{(s)}$ of $s_{x,y}(C)$ from Equation (4). -/
def Gs : Matrix ((Fin kSL ⊕ Fin kSR) ⊕ Fin k'') (Fin (y - x)) (ZMod 2) :=
  Matrix.fromRows
    (Matrix.fromRows (concatCols hxz hzy B.BL.Gs 0) (concatCols hxz hzy 0 B.BR.Gs))
    B.G''

theorem Gs_def : B.Gs =
    Matrix.fromRows
      (Matrix.fromRows (concatCols hxz hzy B.BL.Gs 0) (concatCols hxz hzy 0 B.BR.Gs))
      B.G'' := by rfl

/-- The punctured generator matrix $G_{x,y}^{(p)}$ of $p_{x,y}(C)$ from Equation (4). -/
def Gp : Matrix (((Fin kSL ⊕ Fin kSR) ⊕ Fin k'') ⊕ Fin k') (Fin (y - x)) (ZMod 2) :=
  Matrix.fromRows B.Gs B.G'

theorem Gp_def : B.Gp = Matrix.fromRows B.Gs B.G' := by rfl

theorem Gp_gen_eq : (puncturedSectionCode C x y hy).IsGeneratorMatrix B.Gp := B.Gp_gen

theorem rows_linIndep_Gp : LinearIndependent (ZMod 2) B.Gp.row := B.rows_linIndep

/-- Every row of $\begin{pmatrix} G_{x,y}^{(00)} \\ G_{x,y}^{(10)} \end{pmatrix}$ belongs to
$p_{x,z}(C)$. -/
theorem leftRow_mem_punctured (r : Fin k'' ⊕ Fin k') :
    (Matrix.fromRows B.G00 B.G10).row r ∈ puncturedSectionCode C x z (hzy.trans hy) := by
  have hmem_full : (Matrix.fromRows B.G'' B.G').row r ∈ puncturedSectionCode C x y hy := by
    rw [← SectionBasis.isGen_eq B.Gp_gen]
    cases r with
    | inl i => exact Matrix.row_mem_generatedBy B.Gp (Sum.inl (Sum.inr i))
    | inr j => exact Matrix.row_mem_generatedBy B.Gp (Sum.inr j)
  have hproj := leftSectionProj_mem_puncturedSectionCode hzy hy hmem_full
  have heq : leftSectionProj hzy ((Matrix.fromRows B.G'' B.G').row r) =
      (Matrix.fromRows B.G00 B.G10).row r := by
    ext c; cases r <;> simp [G'', G', concatCols, leftSectionProj, concatSectionWords, c.isLt]
  rwa [heq] at hproj

/-- Every row of $\begin{pmatrix} G_{x,y}^{(01)} \\ G_{x,y}^{(11)} \end{pmatrix}$ belongs to
$p_{z,y}(C)$. -/
theorem rightRow_mem_punctured (r : Fin k'' ⊕ Fin k') :
    (Matrix.fromRows B.G01 B.G11).row r ∈ puncturedSectionCode C z y hy := by
  have hmem_full : (Matrix.fromRows B.G'' B.G').row r ∈ puncturedSectionCode C x y hy := by
    rw [← SectionBasis.isGen_eq B.Gp_gen]
    cases r with
    | inl i => exact Matrix.row_mem_generatedBy B.Gp (Sum.inl (Sum.inr i))
    | inr j => exact Matrix.row_mem_generatedBy B.Gp (Sum.inr j)
  have hproj := rightSectionProj_mem_puncturedSectionCode hxz hy hmem_full
  have heq : rightSectionProj hxz ((Matrix.fromRows B.G'' B.G').row r) =
      (Matrix.fromRows B.G01 B.G11).row r := by
    ext c
    have hnotlt : ¬ ((z - x) + c.val < z - x) := by omega
    cases r <;> simp [G'', G', concatCols, rightSectionProj, concatSectionWords, hnotlt]
  rwa [heq] at hproj

/-- Constructed left shortened-residual transition matrix $A_{x,y}$ solving the left linear system
of Section II-B. -/
def Ahat : Matrix (Fin k'' ⊕ Fin k') (Fin kSL) (ZMod 2) :=
  Matrix.of fun r c ↦
    B.BL.encodingEquiv.symm ⟨(Matrix.fromRows B.G00 B.G10).row r, B.leftRow_mem_punctured r⟩
      (Sum.inl c)

/-- Constructed left coset-index transition matrix $\widehat{G}_{x,y}$ solving the left linear
system of Section II-B. -/
def Ghat : Matrix (Fin k'' ⊕ Fin k') (Fin kCL) (ZMod 2) :=
  Matrix.of fun r c ↦
    B.BL.encodingEquiv.symm ⟨(Matrix.fromRows B.G00 B.G10).row r, B.leftRow_mem_punctured r⟩
      (Sum.inr c)

/-- Constructed right shortened-residual transition matrix $B_{x,y}$ solving the right linear
system of Section II-B. -/
def Btilde : Matrix (Fin k'' ⊕ Fin k') (Fin kSR) (ZMod 2) :=
  Matrix.of fun r c ↦
    B.BR.encodingEquiv.symm ⟨(Matrix.fromRows B.G01 B.G11).row r, B.rightRow_mem_punctured r⟩
      (Sum.inl c)

/-- Constructed right coset-index transition matrix $\widetilde{G}_{x,y}$ solving the right linear
system of Section II-B. -/
def Gtilde : Matrix (Fin k'' ⊕ Fin k') (Fin kCR) (ZMod 2) :=
  Matrix.of fun r c ↦
    B.BR.encodingEquiv.symm ⟨(Matrix.fromRows B.G01 B.G11).row r, B.rightRow_mem_punctured r⟩
      (Sum.inr c)

/-- **Left transition system (Section II-B, lines 139–143)**, proved from `SplitSectionBasis`:
$(a', a) \begin{pmatrix} G_{x,z}^{(s)} \\ G_{x,z}' \end{pmatrix} =
 (w, v) \begin{pmatrix} G_{x,y}^{(00)} \\ G_{x,y}^{(10)} \end{pmatrix}$
with $a' = (w, v) A_{x,y}$ and $a = (w, v) \widehat{G}_{x,y}$. -/
theorem left_transition_eq (w : Fin k'' → ZMod 2) (v : Fin k' → ZMod 2) :
    ((Sum.elim w v ᵥ* B.Ahat) ᵥ* B.BL.Gs) + ((Sum.elim w v ᵥ* B.Ghat) ᵥ* B.BL.G') =
      (w ᵥ* B.G00) + (v ᵥ* B.G10) := by
  have hrow : ∀ r : Fin k'' ⊕ Fin k',
      (B.Ahat.row r ᵥ* B.BL.Gs) + (B.Ghat.row r ᵥ* B.BL.G') =
        (Matrix.fromRows B.G00 B.G10).row r := by
    intro r
    let coeff := B.BL.encodingEquiv.symm
      ⟨(Matrix.fromRows B.G00 B.G10).row r, B.leftRow_mem_punctured r⟩
    have helim : Sum.elim (B.Ahat.row r) (B.Ghat.row r) = coeff := by
      ext x; cases x <;> rfl
    rw [← B.BL.vecMul_fromRows_eq, helim]
    exact B.BL.Gp_gen.vecMul_encodingEquiv_symm_apply B.BL.rows_linIndep _
  ext c
  have hsum :
      ((Sum.elim w v ᵥ* B.Ahat) ᵥ* B.BL.Gs + (Sum.elim w v ᵥ* B.Ghat) ᵥ* B.BL.G') c =
        ∑ r : Fin k'' ⊕ Fin k', Sum.elim w v r *
          ((B.Ahat.row r ᵥ* B.BL.Gs) + (B.Ghat.row r ᵥ* B.BL.G')) c := by
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct, Matrix.row, Finset.sum_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> rw [Finset.sum_comm] <;> simp_rw [mul_assoc]
  rw [hsum]
  simp_rw [hrow, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  simp [Matrix.vecMul, dotProduct, Matrix.row]

/-- **Right transition system (Section II-B, lines 144–148)**, proved from `SplitSectionBasis`:
$(b', b) \begin{pmatrix} G_{z,y}^{(s)} \\ G_{z,y}' \end{pmatrix} =
 (w, v) \begin{pmatrix} G_{x,y}^{(01)} \\ G_{x,y}^{(11)} \end{pmatrix}$
with $b' = (w, v) B_{x,y}$ and $b = (w, v) \widetilde{G}_{x,y}$. -/
theorem right_transition_eq (w : Fin k'' → ZMod 2) (v : Fin k' → ZMod 2) :
    ((Sum.elim w v ᵥ* B.Btilde) ᵥ* B.BR.Gs) + ((Sum.elim w v ᵥ* B.Gtilde) ᵥ* B.BR.G') =
      (w ᵥ* B.G01) + (v ᵥ* B.G11) := by
  have hrow : ∀ r : Fin k'' ⊕ Fin k',
      (B.Btilde.row r ᵥ* B.BR.Gs) + (B.Gtilde.row r ᵥ* B.BR.G') =
        (Matrix.fromRows B.G01 B.G11).row r := by
    intro r
    let coeff := B.BR.encodingEquiv.symm
      ⟨(Matrix.fromRows B.G01 B.G11).row r, B.rightRow_mem_punctured r⟩
    have helim : Sum.elim (B.Btilde.row r) (B.Gtilde.row r) = coeff := by
      ext x; cases x <;> rfl
    rw [← B.BR.vecMul_fromRows_eq, helim]
    exact B.BR.Gp_gen.vecMul_encodingEquiv_symm_apply B.BR.rows_linIndep _
  ext c
  have hsum :
      ((Sum.elim w v ᵥ* B.Btilde) ᵥ* B.BR.Gs + (Sum.elim w v ᵥ* B.Gtilde) ᵥ* B.BR.G') c =
        ∑ r : Fin k'' ⊕ Fin k', Sum.elim w v r *
          ((B.Btilde.row r ᵥ* B.BR.Gs) + (B.Gtilde.row r ᵥ* B.BR.G')) c := by
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct, Matrix.row, Finset.sum_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> rw [Finset.sum_comm] <;> simp_rw [mul_assoc]
  rw [hsum]
  simp_rw [hrow, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  simp [Matrix.vecMul, dotProduct, Matrix.row]

/-- Uniqueness of the left transition matrices $(A_{x,y}, \widehat{G}_{x,y})$. -/
theorem left_transition_unique
    (A' : Matrix (Fin k'' ⊕ Fin k') (Fin kSL) (ZMod 2))
    (G' : Matrix (Fin k'' ⊕ Fin k') (Fin kCL) (ZMod 2))
    (h : ∀ w v, ((Sum.elim w v ᵥ* A') ᵥ* B.BL.Gs) + ((Sum.elim w v ᵥ* G') ᵥ* B.BL.G') =
      (w ᵥ* B.G00) + (v ᵥ* B.G10)) :
    A' = B.Ahat ∧ G' = B.Ghat := by
  have hrow : ∀ r : Fin k'' ⊕ Fin k',
      A'.row r = B.Ahat.row r ∧ G'.row r = B.Ghat.row r := by
    intro r
    have heq : (A'.row r ᵥ* B.BL.Gs) + (G'.row r ᵥ* B.BL.G') =
        (B.Ahat.row r ᵥ* B.BL.Gs) + (B.Ghat.row r ᵥ* B.BL.G') := by
      cases r with
      | inl i =>
        have h1 := h (Pi.single i 1) 0
        have h2 := B.left_transition_eq (Pi.single i 1) 0
        have hsel : Sum.elim (Pi.single i (1 : ZMod 2)) (0 : Fin k' → ZMod 2) =
            Pi.single (Sum.inl i) 1 := by
          ext x; cases x <;> simp [Pi.single_apply]
        rw [hsel] at h1 h2
        simpa [Matrix.single_vecMul, Matrix.row] using h1.trans h2.symm
      | inr j =>
        have h1 := h 0 (Pi.single j 1)
        have h2 := B.left_transition_eq 0 (Pi.single j 1)
        have hsel : Sum.elim (0 : Fin k'' → ZMod 2) (Pi.single j (1 : ZMod 2)) =
            Pi.single (Sum.inr j) 1 := by
          ext x; cases x <;> simp [Pi.single_apply]
        rw [hsel] at h1 h2
        simpa [Matrix.single_vecMul, Matrix.row] using h1.trans h2.symm
    generalize hw : (B.Ahat.row r ᵥ* B.BL.Gs) + (B.Ghat.row r ᵥ* B.BL.G') = w at heq ⊢
    have hmem : w ∈ puncturedSectionCode C x z (hzy.trans hy) := by
      rw [← hw, ← B.BL.vecMul_fromRows_eq, ← SectionBasis.isGen_eq B.BL.Gp_gen]
      exact Matrix.mem_generatedBy_iff.mpr ⟨_, rfl⟩
    have huniq := (B.BL.existsUnique_decomp hmem).unique
      (y₁ := (A'.row r, G'.row r)) (y₂ := (B.Ahat.row r, B.Ghat.row r)) heq hw
    exact ⟨congrArg Prod.fst huniq, congrArg Prod.snd huniq⟩
  exact ⟨Matrix.ext fun r c ↦ congr_fun (hrow r).1 c, Matrix.ext fun r c ↦ congr_fun (hrow r).2 c⟩

/-- Uniqueness of the right transition matrices $(B_{x,y}, \widetilde{G}_{x,y})$. -/
theorem right_transition_unique
    (B' : Matrix (Fin k'' ⊕ Fin k') (Fin kSR) (ZMod 2))
    (G' : Matrix (Fin k'' ⊕ Fin k') (Fin kCR) (ZMod 2))
    (h : ∀ w v, ((Sum.elim w v ᵥ* B') ᵥ* B.BR.Gs) + ((Sum.elim w v ᵥ* G') ᵥ* B.BR.G') =
      (w ᵥ* B.G01) + (v ᵥ* B.G11)) :
    B' = B.Btilde ∧ G' = B.Gtilde := by
  have hrow : ∀ r : Fin k'' ⊕ Fin k',
      B'.row r = B.Btilde.row r ∧ G'.row r = B.Gtilde.row r := by
    intro r
    have heq : (B'.row r ᵥ* B.BR.Gs) + (G'.row r ᵥ* B.BR.G') =
        (B.Btilde.row r ᵥ* B.BR.Gs) + (B.Gtilde.row r ᵥ* B.BR.G') := by
      cases r with
      | inl i =>
        have h1 := h (Pi.single i 1) 0
        have h2 := B.right_transition_eq (Pi.single i 1) 0
        have hsel : Sum.elim (Pi.single i (1 : ZMod 2)) (0 : Fin k' → ZMod 2) =
            Pi.single (Sum.inl i) 1 := by
          ext x; cases x <;> simp [Pi.single_apply]
        rw [hsel] at h1 h2
        simpa [Matrix.single_vecMul, Matrix.row] using h1.trans h2.symm
      | inr j =>
        have h1 := h 0 (Pi.single j 1)
        have h2 := B.right_transition_eq 0 (Pi.single j 1)
        have hsel : Sum.elim (0 : Fin k'' → ZMod 2) (Pi.single j (1 : ZMod 2)) =
            Pi.single (Sum.inr j) 1 := by
          ext x; cases x <;> simp [Pi.single_apply]
        rw [hsel] at h1 h2
        simpa [Matrix.single_vecMul, Matrix.row] using h1.trans h2.symm
    generalize hw : (B.Btilde.row r ᵥ* B.BR.Gs) + (B.Gtilde.row r ᵥ* B.BR.G') = w at heq ⊢
    have hmem : w ∈ puncturedSectionCode C z y hy := by
      rw [← hw, ← B.BR.vecMul_fromRows_eq, ← SectionBasis.isGen_eq B.BR.Gp_gen]
      exact Matrix.mem_generatedBy_iff.mpr ⟨_, rfl⟩
    have huniq := (B.BR.existsUnique_decomp hmem).unique
      (y₁ := (B'.row r, G'.row r)) (y₂ := (B.Btilde.row r, B.Gtilde.row r)) heq hw
    exact ⟨congrArg Prod.fst huniq, congrArg Prod.snd huniq⟩
  exact ⟨Matrix.ext fun r c ↦ congr_fun (hrow r).1 c, Matrix.ext fun r c ↦ congr_fun (hrow r).2 c⟩

/-- Left coset index $a(w, v) = (w, v) \widehat{G}_{x,y}$. -/
def leftCosetIdx (w : Fin k'' → ZMod 2) (v : Fin k' → ZMod 2) : Fin kCL → ZMod 2 :=
  Sum.elim w v ᵥ* B.Ghat

theorem leftCosetIdx_def (w : Fin k'' → ZMod 2) (v : Fin k' → ZMod 2) :
    B.leftCosetIdx w v = Sum.elim w v ᵥ* B.Ghat := by rfl

/-- Right coset index $b(w, v) = (w, v) \widetilde{G}_{x,y}$. -/
def rightCosetIdx (w : Fin k'' → ZMod 2) (v : Fin k' → ZMod 2) : Fin kCR → ZMod 2 :=
  Sum.elim w v ᵥ* B.Gtilde

theorem rightCosetIdx_def (w : Fin k'' → ZMod 2) (v : Fin k' → ZMod 2) :
    B.rightCosetIdx w v = Sum.elim w v ᵥ* B.Gtilde := by rfl

/-- Merged CBT maximum correlation $T_{x,y}[v].q = \max_{c \in D_v} Q(c, r_x^{y-1})$ directly on
the genuine section coset $D_v = v G'_{x,y} + s_{x,y}(C)$. -/
def cbtQ (s : Fin n → ℝ) (v : Fin k' → ZMod 2) : ℝ :=
  cosetMaxCorrelation hy (sectionCosetOfRep C hy (v ᵥ* B.G'))
    (sectionCosetOfRep_nonempty C hy (v ᵥ* B.G')) s

theorem cbtQ_def (s : Fin n → ℝ) (v : Fin k' → ZMod 2) :
    B.cbtQ s v = cosetMaxCorrelation hy (sectionCosetOfRep C hy (v ᵥ* B.G'))
      (sectionCosetOfRep_nonempty C hy (v ᵥ* B.G')) s := by rfl

/-- Characterization of membership in the genuine merged section coset $D_v = v G'_{x,y} +
s_{x,y}(C)$ as concatenations $c_L \bullet c_R$ of subsection coset words. -/
theorem mem_sectionCosetOfRep_iff_concat (v : Fin k' → ZMod 2) (c : Fin (y - x) → ZMod 2) :
    c ∈ sectionCosetOfRep C hy (v ᵥ* B.G') ↔
      ∃ w : Fin k'' → ZMod 2,
        ∃ cL ∈ sectionCosetOfRep C (hzy.trans hy) (B.leftCosetIdx w v ᵥ* B.BL.G'),
        ∃ cR ∈ sectionCosetOfRep C hy (B.rightCosetIdx w v ᵥ* B.BR.G'),
          c = concatSectionWords hxz hzy cL cR := by
  rw [mem_sectionCosetOfRep_iff, ← SectionBasis.isGen_eq B.Gs_gen, Matrix.mem_generatedBy_iff]
  simp only [B.BL.sectionCosetOfRep_eq_image, B.BR.sectionCosetOfRep_eq_image,
    mem_image, mem_univ, true_and]
  have hvec : ∀ (uL : Fin kSL → ZMod 2) (uR : Fin kSR → ZMod 2) (w : Fin k'' → ZMod 2),
      Sum.elim (Sum.elim uL uR) w ᵥ* B.Gs =
        concatSectionWords hxz hzy
          ((uL ᵥ* B.BL.Gs) + (w ᵥ* B.G00)) ((uR ᵥ* B.BR.Gs) + (w ᵥ* B.G01)) := by
    intro uL uR w
    have h1 : Sum.elim (Sum.elim uL uR) w ᵥ* B.Gs =
        (uL ᵥ* concatCols hxz hzy B.BL.Gs 0) +
          (uR ᵥ* concatCols hxz hzy 0 B.BR.Gs) + (w ᵥ* B.G'') := by
      ext j
      simp only [Gs, G'', Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Pi.add_apply]
    rw [h1, G'', vecMul_concatCols, vecMul_concatCols, vecMul_concatCols,
      Matrix.vecMul_zero, Matrix.vecMul_zero, ← concatSectionWords_add, ← concatSectionWords_add,
      add_zero, zero_add]
  constructor
  · rintro ⟨coeff, hcoeff⟩
    let uL : Fin kSL → ZMod 2 := fun r ↦ coeff (Sum.inl (Sum.inl r))
    let uR : Fin kSR → ZMod 2 := fun r ↦ coeff (Sum.inl (Sum.inr r))
    let w : Fin k'' → ZMod 2 := fun r ↦ coeff (Sum.inr r)
    have hce : coeff = Sum.elim (Sum.elim uL uR) w := by
      ext x; rcases x with (r | r) | r <;> rfl
    change coeff ᵥ* B.Gs = c - v ᵥ* B.G' at hcoeff
    rw [hce, hvec] at hcoeff
    refine ⟨w,
      ((uL + (Sum.elim w v ᵥ* B.Ahat)) ᵥ* B.BL.Gs) + (B.leftCosetIdx w v ᵥ* B.BL.G'),
      ⟨uL + (Sum.elim w v ᵥ* B.Ahat), rfl⟩,
      ((uR + (Sum.elim w v ᵥ* B.Btilde)) ᵥ* B.BR.Gs) + (B.rightCosetIdx w v ᵥ* B.BR.G'),
      ⟨uR + (Sum.elim w v ᵥ* B.Btilde), rfl⟩, ?_⟩
    have hc : c = (c - v ᵥ* B.G') + v ᵥ* B.G' := by abel
    rw [hc, ← hcoeff, G', vecMul_concatCols, ← concatSectionWords_add]
    congr 1
    · rw [Matrix.add_vecMul, add_assoc, leftCosetIdx, ← B.left_transition_eq w v]; abel
    · rw [Matrix.add_vecMul, add_assoc, rightCosetIdx, ← B.right_transition_eq w v]; abel
  · rintro ⟨w, _, ⟨a₁, rfl⟩, _, ⟨b₁, rfl⟩, rfl⟩
    refine ⟨Sum.elim (Sum.elim (a₁ - (Sum.elim w v ᵥ* B.Ahat))
      (b₁ - (Sum.elim w v ᵥ* B.Btilde))) w, ?_⟩
    change Sum.elim (Sum.elim (a₁ - (Sum.elim w v ᵥ* B.Ahat))
      (b₁ - (Sum.elim w v ᵥ* B.Btilde))) w ᵥ* B.Gs = _
    rw [hvec]
    have hsub : concatSectionWords hxz hzy
        (a₁ ᵥ* B.BL.Gs + B.leftCosetIdx w v ᵥ* B.BL.G')
        (b₁ ᵥ* B.BR.Gs + B.rightCosetIdx w v ᵥ* B.BR.G') - v ᵥ* B.G' =
      concatSectionWords hxz hzy
        (a₁ ᵥ* B.BL.Gs + B.leftCosetIdx w v ᵥ* B.BL.G' - v ᵥ* B.G10)
        (b₁ ᵥ* B.BR.Gs + B.rightCosetIdx w v ᵥ* B.BR.G' - v ᵥ* B.G11) := by
      rw [G', vecMul_concatCols]
      ext j; by_cases hlt : j.val < z - x <;> simp [concatSectionWords, hlt]
    rw [hsub]
    congr 1
    · rw [Matrix.sub_vecMul, leftCosetIdx]
      calc a₁ ᵥ* B.BL.Gs - Sum.elim w v ᵥ* B.Ahat ᵥ* B.BL.Gs + w ᵥ* B.G00
          = a₁ ᵥ* B.BL.Gs + (w ᵥ* B.G00 + v ᵥ* B.G10) -
              Sum.elim w v ᵥ* B.Ahat ᵥ* B.BL.Gs - v ᵥ* B.G10 := by abel
        _ = _ := by rw [← B.left_transition_eq w v]; abel
    · rw [Matrix.sub_vecMul, rightCosetIdx]
      calc b₁ ᵥ* B.BR.Gs - Sum.elim w v ᵥ* B.Btilde ᵥ* B.BR.Gs + w ᵥ* B.G01
          = b₁ ᵥ* B.BR.Gs + (w ᵥ* B.G01 + v ᵥ* B.G11) -
              Sum.elim w v ᵥ* B.Btilde ᵥ* B.BR.Gs - v ᵥ* B.G11 := by abel
        _ = _ := by rw [← B.right_transition_eq w v]; abel

include B in
/-- Dimension identity: $k_{x,y}'' = \dim s_{x,y}(C) - \dim s_{x,z}(C) - \dim s_{z,y}(C)$. -/
theorem dim_shortened_split :
    kSL + kSR + k'' = Module.finrank (ZMod 2) (shortenedSectionCode C x y hy) := by
  have hli : LinearIndependent (ZMod 2) B.Gs.row :=
    B.rows_linIndep.comp Sum.inl Sum.inl_injective
  have hcard := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    B.Gs_gen hli
  simpa [Fintype.card_sum] using hcard

end SplitSectionBasis

/-- **Existence of Equation (4) (`\label{mMSF}`)**: For every linear code $C$, every section split
$x \le z \le y \le n$, and any left/right subsection bases `BL` and `BR`, there exists a
`SplitSectionBasis` extending `BL` and `BR`. -/
theorem exists_splitSectionBasis {n x z y kSL kSR kCL kCR : ℕ}
    (C : LinearCode (ZMod 2) (Fin n)) (hxz : x ≤ z) (hzy : z ≤ y) (hy : y ≤ n)
    (BL : SectionBasis C x z (hzy.trans hy) kSL kCL)
    (BR : SectionBasis C z y hy kSR kCR) :
    ∃ (k'' k' : ℕ), Nonempty (SplitSectionBasis C hxz hzy hy kSL kSR kCL kCR k'' k') := by
  let GL : Matrix (Fin kSL) (Fin (y - x)) (ZMod 2) := concatCols hxz hzy BL.Gs 0
  let GR : Matrix (Fin kSR) (Fin (y - x)) (ZMod 2) := concatCols hxz hzy 0 BR.Gs
  let G0 : Matrix (Fin kSL ⊕ Fin kSR) (Fin (y - x)) (ZMod 2) := Matrix.fromRows GL GR
  have hG0_li : LinearIndependent (ZMod 2) G0.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hvec : c ᵥ* G0 = 0 := by
      ext j
      simpa [Matrix.vecMul, dotProduct, Matrix.row, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] using congr_fun hc j
    have hL : (c ∘ Sum.inl) ᵥ* BL.Gs = 0 := by
      have := congrArg (leftSectionProj hzy) hvec
      ext j
      have hj := congr_fun this j
      simpa [G0, GL, GR, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, concatCols,
        leftSectionProj, concatSectionWords, j.isLt] using hj
    have hR : (c ∘ Sum.inr) ᵥ* BR.Gs = 0 := by
      have := congrArg (rightSectionProj hxz) hvec
      ext j
      have hnotlt : ¬ ((z - x) + j.val < z - x) := by omega
      have hj := congr_fun this j
      simpa [G0, GL, GR, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, concatCols,
        rightSectionProj, concatSectionWords, hnotlt] using hj
    have hliL := Fintype.linearIndependent_iff.mp BL.Gs_linIndep
    have hliR := Fintype.linearIndependent_iff.mp BR.Gs_linIndep
    have hcL : c ∘ Sum.inl = 0 := by
      ext i
      exact hliL (c ∘ Sum.inl) (by
        ext j; simpa [Matrix.vecMul, dotProduct, Matrix.row, Finset.sum_apply] using
          congr_fun hL j) i
    have hcR : c ∘ Sum.inr = 0 := by
      ext i
      exact hliR (c ∘ Sum.inr) (by
        ext j; simpa [Matrix.vecMul, dotProduct, Matrix.row, Finset.sum_apply] using
          congr_fun hR j) i
    intro x
    cases x with
    | inl i => exact congr_fun hcL i
    | inr i => exact congr_fun hcR i
  have hG0_le : Submodule.span (ZMod 2) (Set.range G0.row) ≤ shortenedSectionCode C x y hy := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    cases r with
    | inl i =>
      have hi : BL.Gs.row i ∈ shortenedSectionCode C x z (hzy.trans hy) := by
        rw [← SectionBasis.isGen_eq BL.Gs_gen]
        exact Matrix.row_mem_generatedBy BL.Gs i
      exact concatSectionWords_mem_shortenedSectionCode hxz hzy hy hi (Submodule.zero_mem _)
    | inr i =>
      have hi : BR.Gs.row i ∈ shortenedSectionCode C z y hy := by
        rw [← SectionBasis.isGen_eq BR.Gs_gen]
        exact Matrix.row_mem_generatedBy BR.Gs i
      exact concatSectionWords_mem_shortenedSectionCode hxz hzy hy (Submodule.zero_mem _) hi
  let e0 : Fin (kSL + kSR) ≃ Fin kSL ⊕ Fin kSR := finSumFinEquiv.symm
  have hG0_li' : LinearIndependent (ZMod 2) (G0.row ∘ e0) := hG0_li.comp e0 e0.injective
  have hG0_span : Submodule.span (ZMod 2) (Set.range (G0.row ∘ e0)) =
      Submodule.span (ZMod 2) (Set.range G0.row) := by
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  obtain ⟨k'', h'', hli_s, hspan_s⟩ := exists_fin_basis_extension hG0_le hG0_li' hG0_span
  let e1 : Fin ((kSL + kSR) + k'') ≃ Fin (kSL + kSR) ⊕ Fin k'' := finSumFinEquiv.symm
  have hli_s' : LinearIndependent (ZMod 2) (Sum.elim (G0.row ∘ e0) h'' ∘ e1) :=
    hli_s.comp e1 e1.injective
  have hspan_s' : Submodule.span (ZMod 2) (Set.range (Sum.elim (G0.row ∘ e0) h'' ∘ e1)) =
      shortenedSectionCode C x y hy := by
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]; exact hspan_s
  obtain ⟨k', h', hli_p, hspan_p⟩ := exists_fin_basis_extension
    (shortenedSectionCode_le_puncturedSectionCode C x y hy) hli_s' hspan_s'
  let G00 : Matrix (Fin k'') (Fin (z - x)) (ZMod 2) :=
    Matrix.of fun r ↦ leftSectionProj hzy (h'' r)
  let G01 : Matrix (Fin k'') (Fin (y - z)) (ZMod 2) :=
    Matrix.of fun r ↦ rightSectionProj hxz (h'' r)
  let G10 : Matrix (Fin k') (Fin (z - x)) (ZMod 2) :=
    Matrix.of fun r ↦ leftSectionProj hzy (h' r)
  let G11 : Matrix (Fin k') (Fin (y - z)) (ZMod 2) :=
    Matrix.of fun r ↦ rightSectionProj hxz (h' r)
  have hG'' : (concatCols hxz hzy G00 G01).row = h'' := by
    ext r j; exact congr_fun (concatSectionWords_left_right hxz hzy (h'' r)) j
  have hG' : (concatCols hxz hzy G10 G11).row = h' := by
    ext r j; exact congr_fun (concatSectionWords_left_right hxz hzy (h' r)) j
  let eS : (Fin kSL ⊕ Fin kSR) ⊕ Fin k'' ≃ Fin (kSL + kSR) ⊕ Fin k'' :=
    Equiv.sumCongr e0.symm (Equiv.refl _)
  have hrowS :
      (Matrix.fromRows G0 (concatCols hxz hzy G00 G01)).row =
        Sum.elim (G0.row ∘ e0) h'' ∘ eS := by
    ext x c
    rcases x with (i | i) | i
    · change G0 (Sum.inl i) c = G0 (e0 (e0.symm (Sum.inl i))) c; simp
    · change G0 (Sum.inr i) c = G0 (e0 (e0.symm (Sum.inr i))) c; simp
    · change (concatCols hxz hzy G00 G01).row i c = h'' i c; rw [hG'']
  let eP : ((Fin kSL ⊕ Fin kSR) ⊕ Fin k'') ⊕ Fin k' ≃
      Fin ((kSL + kSR) + k'') ⊕ Fin k' :=
    Equiv.sumCongr (eS.trans e1.symm) (Equiv.refl _)
  have hrowP :
      (Matrix.fromRows (Matrix.fromRows G0 (concatCols hxz hzy G00 G01))
        (concatCols hxz hzy G10 G11)).row =
        Sum.elim (Sum.elim (G0.row ∘ e0) h'' ∘ e1) h' ∘ eP := by
    ext x c
    rcases x with ((i | i) | i) | i
    · change G0 (Sum.inl i) c =
        Sum.elim (G0.row ∘ e0) h'' (e1 (e1.symm (eS (Sum.inl (Sum.inl i))))) c
      simp [eS]
    · change G0 (Sum.inr i) c =
        Sum.elim (G0.row ∘ e0) h'' (e1 (e1.symm (eS (Sum.inl (Sum.inr i))))) c
      simp [eS]
    · change (concatCols hxz hzy G00 G01).row i c =
        Sum.elim (G0.row ∘ e0) h'' (e1 (e1.symm (eS (Sum.inr i)))) c
      simp only [Equiv.apply_symm_apply, eS, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
        Sum.elim_inr]
      exact congr_fun (congr_fun hG'' i) c
    · change (concatCols hxz hzy G10 G11).row i c = h' i c; rw [hG']
  refine ⟨k'', k', ⟨{
    BL := BL
    BR := BR
    G00 := G00
    G01 := G01
    G10 := G10
    G11 := G11
    Gs_gen := by
      rw [TauCeti.LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_eq_span_rows]
      change Submodule.span (ZMod 2)
        (Set.range (Matrix.fromRows G0 (concatCols hxz hzy G00 G01)).row) = _
      rw [hrowS, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
      exact hspan_s
    Gp_gen := by
      rw [TauCeti.LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_eq_span_rows]
      change Submodule.span (ZMod 2)
        (Set.range (Matrix.fromRows (Matrix.fromRows G0 (concatCols hxz hzy G00 G01))
          (concatCols hxz hzy G10 G11)).row) = _
      rw [hrowP, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
      exact hspan_p
    rows_linIndep := by
      change LinearIndependent (ZMod 2)
        (Matrix.fromRows (Matrix.fromRows G0 (concatCols hxz hzy G00 G01))
          (concatCols hxz hzy G10 G11)).row
      rw [hrowP]
      exact hli_p.comp eP eP.injective }⟩⟩

/-- **Equation (5) (`\label{mCBTMax}`, Section II-B)**: Recursive Composite Branch Table (CBT)
maximization across a partitioned section $x \le z \le y \le n$ of any linear code $C$:
$$T_{x,y}[v].q = \max_{c \in D_v} Q(c, r_x^{y-1}) =
  \max_{w \in \mathbb{F}_2^{k_{x,y}''}}
    \left(T_{x,z}[a(w, v)].q + T_{z,y}[b(w, v)].q\right).$$ -/
theorem cbtMaxCorrelation_eq_max_add
    {n x z y kSL kSR kCL kCR k'' k' : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (B : SplitSectionBasis C hxz hzy hy kSL kSR kCL kCR k'' k')
    (s : Fin n → ℝ) (v : Fin k' → ZMod 2) :
    B.cbtQ s v =
      univMax (fun w : Fin k'' → ZMod 2 ↦
        B.BL.cbtQ s (B.leftCosetIdx w v) + B.BR.cbtQ s (B.rightCosetIdx w v)) := by
  apply le_antisymm
  · rw [SplitSectionBasis.cbtQ_def, cosetMaxCorrelation_le_iff]
    intro c hc
    rcases (B.mem_sectionCosetOfRep_iff_concat v c).mp hc with ⟨w, cL, hcL, cR, hcR, rfl⟩
    rw [sectionCorrelation_concatSectionWords hxz hzy hy cL cR s]
    have hL : sectionCorrelation (hzy.trans hy) cL s ≤ B.BL.cbtQ s (B.leftCosetIdx w v) :=
      sectionCorrelation_le_cosetMaxCorrelation (hzy.trans hy) _ _ s hcL
    have hR : sectionCorrelation hy cR s ≤ B.BR.cbtQ s (B.rightCosetIdx w v) :=
      sectionCorrelation_le_cosetMaxCorrelation hy _ _ s hcR
    exact (add_le_add hL hR).trans
      (le_univMax (fun w' : Fin k'' → ZMod 2 ↦
        B.BL.cbtQ s (B.leftCosetIdx w' v) + B.BR.cbtQ s (B.rightCosetIdx w' v)) w)
  · rw [univMax_le_iff]
    intro w
    obtain ⟨cL, hcL, hL_eq⟩ := exists_mem_eq_cosetMaxCorrelation (hzy.trans hy)
      (sectionCosetOfRep C (hzy.trans hy) (B.leftCosetIdx w v ᵥ* B.BL.G'))
      (sectionCosetOfRep_nonempty _ _ _) s
    obtain ⟨cR, hcR, hR_eq⟩ := exists_mem_eq_cosetMaxCorrelation hy
      (sectionCosetOfRep C hy (B.rightCosetIdx w v ᵥ* B.BR.G'))
      (sectionCosetOfRep_nonempty _ _ _) s
    rw [SectionBasis.cbtQ_def, SectionBasis.cbtQ_def, ← hL_eq, ← hR_eq,
      ← sectionCorrelation_concatSectionWords hxz hzy hy cL cR s, SplitSectionBasis.cbtQ_def]
    have hmem : concatSectionWords hxz hzy cL cR ∈ sectionCosetOfRep C hy (v ᵥ* B.G') :=
      (B.mem_sectionCosetOfRep_iff_concat v _).mpr ⟨w, cL, hcL, cR, hcR, rfl⟩
    exact sectionCorrelation_le_cosetMaxCorrelation hy _ _ s hmem

/-- **Representative Concatenation (Section II-B, line 151)**: Concatenating the optimal
subsection representatives $T_{x,z}[\hat{a}].l \bullet T_{z,y}[\hat{b}].l$ at the maximizing
$\hat{w}$ yields a word in $D_v$ achieving $T_{x,y}[v].q$. -/
theorem exists_concat_rep_eq_cbtQ
    {n x z y kSL kSR kCL kCR k'' k' : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (B : SplitSectionBasis C hxz hzy hy kSL kSR kCL kCR k'' k')
    (s : Fin n → ℝ) (v : Fin k' → ZMod 2) :
    ∃ w : Fin k'' → ZMod 2,
      let entryL := mkCBTEntry (hzy.trans hy)
        (sectionCosetOfRep C (hzy.trans hy) (B.leftCosetIdx w v ᵥ* B.BL.G'))
        (sectionCosetOfRep_nonempty _ _ _) s
      let entryR := mkCBTEntry hy
        (sectionCosetOfRep C hy (B.rightCosetIdx w v ᵥ* B.BR.G'))
        (sectionCosetOfRep_nonempty _ _ _) s
      concatSectionWords hxz hzy entryL.l entryR.l ∈ sectionCosetOfRep C hy (v ᵥ* B.G') ∧
        sectionCorrelation hy (concatSectionWords hxz hzy entryL.l entryR.l) s = B.cbtQ s v := by
  obtain ⟨w, hw_eq⟩ := exists_eq_univMax (fun w : Fin k'' → ZMod 2 ↦
    B.BL.cbtQ s (B.leftCosetIdx w v) + B.BR.cbtQ s (B.rightCosetIdx w v))
  refine ⟨w, ?_, ?_⟩
  · have hL := (mkCBTEntry_l_spec (hzy.trans hy)
      (sectionCosetOfRep C (hzy.trans hy) (B.leftCosetIdx w v ᵥ* B.BL.G'))
      (sectionCosetOfRep_nonempty _ _ _) s).1
    have hR := (mkCBTEntry_l_spec hy
      (sectionCosetOfRep C hy (B.rightCosetIdx w v ᵥ* B.BR.G'))
      (sectionCosetOfRep_nonempty _ _ _) s).1
    exact (B.mem_sectionCosetOfRep_iff_concat v _).mpr ⟨w, _, hL, _, hR, rfl⟩
  · have hL := (mkCBTEntry_l_spec (hzy.trans hy)
      (sectionCosetOfRep C (hzy.trans hy) (B.leftCosetIdx w v ᵥ* B.BL.G'))
      (sectionCosetOfRep_nonempty _ _ _) s).2
    have hR := (mkCBTEntry_l_spec hy
      (sectionCosetOfRep C hy (B.rightCosetIdx w v ᵥ* B.BR.G'))
      (sectionCosetOfRep_nonempty _ _ _) s).2
    rw [sectionCorrelation_concatSectionWords hxz hzy hy, hL, hR, mkCBTEntry_q, mkCBTEntry_q,
      cbtMaxCorrelation_eq_max_add B s v, ← hw_eq]
    rfl

end Papers.arxiv_2101_08081

end
