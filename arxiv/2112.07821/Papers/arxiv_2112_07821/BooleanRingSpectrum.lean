module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hussain Rashed, "The Stone's Representation Theorems and compactifications of a discrete space",
arXiv:2112.07821 (v1, 2021-12-14), https://arxiv.org/abs/2112.07821. Original paper copyright (c)
2021 Hussain Rashed, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Order.BooleanAlgebra.StoneDuality
public import PaperLib.RingTheory.Spectrum.Maximal

/-!
# Stone's Space of a Boolean Algebra as the Spectrum of Its Induced Boolean Ring

This module formalizes the prime-spectrum realization of the Stone space of a Boolean algebra:
basic ideal generation and existence of maximal ideals, the Zariski basic-open basis and
quasi-compactness of `PrimeSpectrum R`, idempotent clopen basic opens, the Stone-space structure of
`PrimeSpectrum R` for a Boolean ring `R`, the mutual passage between Boolean algebras and Boolean
rings via `AsBoolRing` and `AsBoolAlg`, the correspondence between order ideals of a Boolean algebra
and ring ideals of its induced Boolean ring, the characterization of clopen subsets of
`PrimeSpectrum R` as basic opens, and the explicit canonical homeomorphism
`PrimeSpectrum (AsBoolRing B) ≃ₜ StoneSpectrum B`.

## Main declarations

- `Papers.arxiv_2112_07821.ideal_span_eq_finset_sum`,
  `Papers.arxiv_2112_07821.ideal_exists_le_maximal`,
  `Papers.arxiv_2112_07821.ideal_isPrime_of_isMaximal`: finite linear combination
  characterization of generated ideals, Krull's theorem, and primality of maximal ideals.
- `Papers.arxiv_2112_07821.zariskiBasicOpen_mul`,
  `Papers.arxiv_2112_07821.isTopologicalBasis_zariskiBasicOpen`,
  `Papers.arxiv_2112_07821.compactSpace_primeSpectrum`: Zariski basic opens and
  quasi-compactness of `PrimeSpectrum R`.
- `Papers.arxiv_2112_07821.booleanRing_charTwo_and_comm`,
  `Papers.arxiv_2112_07821.compl_basicOpen_of_isIdempotentElem`,
  `Papers.arxiv_2112_07821.isClopen_basicOpen_of_isIdempotentElem`,
  `Papers.arxiv_2112_07821.primeSpectrum_booleanRing_stoneSpace`: characteristic-two and
  commutativity identities, clopen basic opens of idempotents, and the Stone-space properties of
  `PrimeSpectrum R` for a Boolean ring `R`.
- `Papers.arxiv_2112_07821.inducedBooleanRing_ops`,
  `Papers.arxiv_2112_07821.inducedBooleanAlgebra_ops`,
  `Papers.arxiv_2112_07821.idealOfOrderIdeal`,
  `Papers.arxiv_2112_07821.isPrime_idealOfOrderIdeal`: algebraic operations of the
  induced Boolean ring and induced Boolean algebra, and transfer of order ideals and prime order
  ideals to ring ideals of `AsBoolRing B`.
- `Papers.arxiv_2112_07821.basicOpen_sup_eq_union`,
  `Papers.arxiv_2112_07821.exists_basicOpen_eq_of_isClopen`,
  `Papers.arxiv_2112_07821.primeSpectrumAsBoolRingHomeomorphStoneSpectrum`: join law for
  basic opens, clopen exhaustion by basic opens, and the canonical homeomorphism
  `PrimeSpectrum (AsBoolRing B) ≃ₜ StoneSpectrum B`.

## Source correspondence

From `main.tex` (Section 5, `arXiv:2112.07821v2`):

- Lemma 5.2 (`\label{IdealsProperties}`, lines 544–555):
  - (a) `Papers.arxiv_2112_07821.ideal_span_eq_finset_sum`
  - (b) `Papers.arxiv_2112_07821.ideal_exists_le_maximal`
  - (c) `Papers.arxiv_2112_07821.ideal_isPrime_of_isMaximal`
- Lemma 5.3 (`\label{ZarBasis}`, lines 557–565):
  - (a) `Papers.arxiv_2112_07821.zariskiBasicOpen_mul`
  - (b) `Papers.arxiv_2112_07821.isTopologicalBasis_zariskiBasicOpen`
- Theorem 5.4 (`\label{SpecIsCompact}`, lines 566–571):
  `Papers.arxiv_2112_07821.compactSpace_primeSpectrum`
- Boolean ring identities prose (lines 577–579):
  `Papers.arxiv_2112_07821.booleanRing_charTwo_and_comm`
- Lemma 5.6 (`\label{ClopenBasis}`, lines 580–585):
  `Papers.arxiv_2112_07821.compl_basicOpen_of_isIdempotentElem`,
  `Papers.arxiv_2112_07821.isClopen_basicOpen_of_isIdempotentElem`
- Theorem 5.7 (lines 586–591):
  `Papers.arxiv_2112_07821.primeSpectrum_booleanRing_stoneSpace`
- Proposition 5.8 (lines 593–600):
  - (a) `Papers.arxiv_2112_07821.inducedBooleanRing_ops`
  - (b) `Papers.arxiv_2112_07821.inducedBooleanAlgebra_ops`
- Lemma 5.9 (`\label{RelationBtwIdeals}`, lines 602–609):
  - (a) `Papers.arxiv_2112_07821.idealOfOrderIdeal`,
    `Papers.arxiv_2112_07821.coe_idealOfOrderIdeal`
  - (b) `Papers.arxiv_2112_07821.isPrime_idealOfOrderIdeal`
- Lemma 5.10 (`\label{EveryClopenIsAbasis}`, lines 610–618):
  - (a) `Papers.arxiv_2112_07821.basicOpen_sup_eq_union`
  - (b) `Papers.arxiv_2112_07821.exists_basicOpen_eq_of_isClopen`
- Theorem 5.11 (`\label{StoneAsSpec}`, lines 619–630):
  `Papers.arxiv_2112_07821.primeSpectrumAsBoolRingHomeomorphStoneSpectrum`,
  `preimage_basicSet_primeSpectrumAsBoolRingHomeomorphStoneSpectrum`
-/

@[expose] public section

namespace Papers.arxiv_2112_07821

/-! ### Ideals and Zariski topology of commutative rings -/

section CommRingSpectrum

variable {R : Type*} [CommRing R]

/-- The ideal `Ideal.span A` generated by a subset `A` of a commutative ring `R` consists precisely
of all finite `R`-linear combinations of elements of `A`. -/
theorem ideal_span_eq_finset_sum (A : Set R) :
    (Ideal.span A : Set R) =
      {x | ∃ (n : ℕ) (r a : Fin n → R), (∀ i, a i ∈ A) ∧ x = ∑ i, r i * a i} := by
  ext x
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rw [← Ideal.submodule_span_eq, Finsupp.mem_span_iff_linearCombination] at hx
    obtain ⟨c, rfl⟩ := hx
    let e : Fin c.support.card ≃ c.support := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
    refine ⟨c.support.card, fun i ↦ c (e i).1, fun i ↦ (e i).1.1, fun i ↦ (e i).1.2, ?_⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine (Finset.sum_coe_sort c.support (fun y : A ↦ c y • y.1)).symm.trans ?_
    exact (Fintype.sum_equiv e (fun i ↦ c (e i).1 * (e i).1.1)
      (fun y : c.support ↦ c y.1 • y.1.1) (fun _ ↦ rfl)).symm
  · rintro ⟨n, r, a, ha, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ (r i) (Ideal.subset_span (ha i))

/-- Every proper ideal of a commutative ring `R` is contained in a maximal ideal. -/
theorem ideal_exists_le_maximal {I : Ideal R} (hI : I ≠ ⊤) :
    ∃ M : Ideal R, M.IsMaximal ∧ I ≤ M :=
  I.exists_le_maximal hI

/-- Every maximal ideal of a commutative ring `R` is prime. -/
theorem ideal_isPrime_of_isMaximal {M : Ideal R} (hM : M.IsMaximal) : M.IsPrime :=
  hM.isPrime

/-- The Zariski basic open of a product `x * y` equals the intersection of the basic opens of `x`
and `y`. -/
theorem zariskiBasicOpen_mul (x y : R) :
    (PrimeSpectrum.basicOpen (x * y) : Set (PrimeSpectrum R)) =
      (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum R)) ∩ PrimeSpectrum.basicOpen y := by
  rw [PrimeSpectrum.basicOpen_mul, TopologicalSpace.Opens.coe_inf]

variable (R) in
/-- The family of Zariski basic opens `{D(x) | x ∈ R}` forms a topological basis for
`PrimeSpectrum R`. -/
theorem isTopologicalBasis_zariskiBasicOpen :
    TopologicalSpace.IsTopologicalBasis
      (Set.range fun x : R ↦ (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum R))) :=
  PrimeSpectrum.isTopologicalBasis_basic_opens

variable (R) in
/-- The prime spectrum `PrimeSpectrum R` of any commutative ring `R` is compact. -/
theorem compactSpace_primeSpectrum : CompactSpace (PrimeSpectrum R) :=
  inferInstance

/-- For an idempotent element `x` of a commutative ring `R`, the complement of `basicOpen x` in
`PrimeSpectrum R` is `basicOpen (1 - x)`. -/
theorem compl_basicOpen_of_isIdempotentElem {x : R} (hx : IsIdempotentElem x) :
    (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum R))ᶜ = PrimeSpectrum.basicOpen (1 - x) := by
  rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl, compl_compl,
    PrimeSpectrum.zeroLocus_eq_basicOpen_of_isIdempotentElem x hx]

/-- For an idempotent element `x` of a commutative ring `R`, the Zariski basic open `basicOpen x`
is clopen in `PrimeSpectrum R`. -/
theorem isClopen_basicOpen_of_isIdempotentElem {x : R} (hx : IsIdempotentElem x) :
    IsClopen (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum R)) :=
  ⟨isOpen_compl_iff.mp (compl_basicOpen_of_isIdempotentElem hx ▸ PrimeSpectrum.isOpen_basicOpen),
    PrimeSpectrum.isOpen_basicOpen⟩

end CommRingSpectrum

/-! ### Boolean rings, their prime spectra, and the Boolean algebra–ring correspondence -/

section BooleanRingProperties

variable {R : Type*} [BooleanRing R]

/-- Every Boolean ring `R` has characteristic two (`x + x = 0`, `-x = x`) and is commutative
(`x * y = y * x`). -/
theorem booleanRing_charTwo_and_comm (x y : R) :
    x + x = 0 ∧ -x = x ∧ x * y = y * x :=
  ⟨BooleanRing.add_self x, BooleanRing.neg_eq x, mul_comm x y⟩

variable (R) in
/-- The prime spectrum `PrimeSpectrum R` of any Boolean ring `R` is a Stone space: compact,
Hausdorff, and totally disconnected. -/
theorem primeSpectrum_booleanRing_stoneSpace :
    CompactSpace (PrimeSpectrum R) ∧
      T2Space (PrimeSpectrum R) ∧
      TotallyDisconnectedSpace (PrimeSpectrum R) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- The induced Boolean algebra `AsBoolAlg R` of a Boolean ring `R` has join
`toBoolAlg (x + y + x * y)`, meet `toBoolAlg (x * y)`, and complement `toBoolAlg (1 + x)`. -/
theorem inducedBooleanAlgebra_ops (x y : R) :
    toBoolAlg x ⊔ toBoolAlg y = toBoolAlg (x + y + x * y) ∧
      toBoolAlg x ⊓ toBoolAlg y = toBoolAlg (x * y) ∧
      (toBoolAlg x)ᶜ = toBoolAlg (1 + x) :=
  ⟨rfl, rfl, rfl⟩

/-- In a Boolean ring `R`, the basic open of `x + y + x * y` equals the union of the basic opens
of `x` and `y`. -/
theorem basicOpen_sup_eq_union (x y : R) :
    (PrimeSpectrum.basicOpen (x + y + x * y) : Set (PrimeSpectrum R)) =
      (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum R)) ∪ PrimeSpectrum.basicOpen y := by
  have hsup : BooleanRing.basicClopen (x + y + x * y) =
      BooleanRing.basicClopen x ⊔ BooleanRing.basicClopen y := by
    change BooleanRing.basicClopen (ofBoolAlg (toBoolAlg x ⊔ toBoolAlg y)) = _
    rw [← BooleanRing.asBoolAlgOrderIsoClopens_apply, map_sup,
      BooleanRing.asBoolAlgOrderIsoClopens_apply, BooleanRing.asBoolAlgOrderIsoClopens_apply]
    rfl
  exact congrArg SetLike.coe hsup

/-- Every clopen subset of the prime spectrum of a Boolean ring `R` is a Zariski basic open
`PrimeSpectrum.basicOpen x` for some `x : R`. -/
theorem exists_basicOpen_eq_of_isClopen {V : Set (PrimeSpectrum R)} (hV : IsClopen V) :
    ∃ x : R, V = PrimeSpectrum.basicOpen x := by
  let K : TopologicalSpace.Clopens (PrimeSpectrum R) := ⟨V, hV⟩
  refine ⟨ofBoolAlg ((BooleanRing.asBoolAlgOrderIsoClopens R).symm K), ?_⟩
  have hK := (BooleanRing.asBoolAlgOrderIsoClopens R).apply_symm_apply K
  rw [BooleanRing.asBoolAlgOrderIsoClopens_apply] at hK
  exact (congrArg SetLike.coe hK).symm

end BooleanRingProperties

/-! ### Induced Boolean rings, order ideals, and the homeomorphism `Spec (AsBoolRing B) ≃ₜ U(B)` -/

section BooleanAlgebraSpectrum

variable {B : Type*} [BooleanAlgebra B]

/-- The induced Boolean ring `AsBoolRing B` of a Boolean algebra `B` has addition given by symmetric
difference `(x ⊓ yᶜ) ⊔ (y ⊓ xᶜ)` and multiplication given by meet `x ⊓ y`. -/
theorem inducedBooleanRing_ops (x y : B) :
    toBoolRing x + toBoolRing y = toBoolRing ((x ⊓ yᶜ) ⊔ (y ⊓ xᶜ)) ∧
      toBoolRing x * toBoolRing y = toBoolRing (x ⊓ y) := by
  refine ⟨?_, rfl⟩
  rw [← toBoolRing_symmDiff, symmDiff_def, sdiff_eq, sdiff_eq]

/-- The ring ideal of `AsBoolRing B` induced by an order ideal `I : Order.Ideal B`, with carrier
`toBoolRing '' (I : Set B)`. -/
def idealOfOrderIdeal (I : Order.Ideal B) : Ideal (AsBoolRing B) where
  carrier := toBoolRing '' (I : Set B)
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨(a ⊓ bᶜ) ⊔ (b ⊓ aᶜ), I.sup_mem (I.lower inf_le_left ha) (I.lower inf_le_left hb), ?_⟩
    exact (inducedBooleanRing_ops a b).1.symm
  zero_mem' := ⟨⊥, I.bot_mem, rfl⟩
  smul_mem' := by
    rintro c _ ⟨a, ha, rfl⟩
    refine ⟨ofBoolRing c ⊓ a, I.lower inf_le_right ha, ?_⟩
    rfl

/-- An element `x : AsBoolRing B` lies in `idealOfOrderIdeal I` if and only if
`ofBoolRing x ∈ I`. -/
@[simp, grind =]
theorem mem_idealOfOrderIdeal_iff {I : Order.Ideal B} {x : AsBoolRing B} :
    x ∈ idealOfOrderIdeal I ↔ ofBoolRing x ∈ I := by
  change x ∈ toBoolRing '' (I : Set B) ↔ ofBoolRing x ∈ I
  exact ⟨by rintro ⟨a, ha, rfl⟩; exact ha, fun hx ↦ ⟨ofBoolRing x, hx, rfl⟩⟩

/-- The underlying set of `idealOfOrderIdeal I` is `toBoolRing '' (I : Set B)`. -/
theorem coe_idealOfOrderIdeal (I : Order.Ideal B) :
    (idealOfOrderIdeal I : Set (AsBoolRing B)) = toBoolRing '' (I : Set B) :=
  rfl

/-- If `I` is a prime order ideal of a Boolean algebra `B`, then `idealOfOrderIdeal I` is a prime
ring ideal of `AsBoolRing B`. -/
theorem isPrime_idealOfOrderIdeal {I : Order.Ideal B} (hI : I.IsPrime) :
    (idealOfOrderIdeal I).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨fun htop ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · have htopI : (⊤ : B) ∈ I :=
      mem_idealOfOrderIdeal_iff.mp ((Ideal.eq_top_iff_one _).mp htop)
    exact Order.Ideal.IsProper.top_notMem hI.toIsProper htopI
  · exact (hI.mem_or_mem (mem_idealOfOrderIdeal_iff.mp hxy)).imp
      mem_idealOfOrderIdeal_iff.mpr mem_idealOfOrderIdeal_iff.mpr

variable (B) in
/-- Explicit canonical homeomorphism `PrimeSpectrum (AsBoolRing B) ≃ₜ StoneSpectrum B` identifying
the Zariski prime spectrum of the induced Boolean ring `AsBoolRing B` with the Stone space of
ultrafilters `StoneSpectrum B`, sending `P` to `{x : B | toBoolRing x ∉ P.asIdeal}`. -/
def primeSpectrumAsBoolRingHomeomorphStoneSpectrum :
    PrimeSpectrum (AsBoolRing B) ≃ₜ StoneSpectrum B where
  toFun P :=
    { toPFilter := Order.IsPFilter.toPFilter <|
        Order.IsPFilter.of_def (F := {x : B | toBoolRing x ∉ P.asIdeal})
          ⟨⊤, fun h ↦ P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)⟩
          (fun a ha b hb ↦ ⟨a ⊓ b, fun hab ↦ (P.isPrime.mem_or_mem hab).elim ha hb,
            inf_le_left, inf_le_right⟩)
          (fun {a b} hab ha hb ↦ ha <| by
            have hmul : toBoolRing a = toBoolRing a * toBoolRing b := by
              rw [← toBoolRing_inf, inf_eq_left.mpr hab]
            exact hmul ▸ P.asIdeal.mul_mem_left (toBoolRing a) hb)
      isPrime := by
        rw [Order.PFilter.isPrime_iff]
        refine ⟨fun a b hba hb ha ↦ hb <| by
          change toBoolRing b ∉ P.asIdeal at ha
          change toBoolRing a ∉ P.asIdeal
          intro haP
          have hmul : toBoolRing b = toBoolRing b * toBoolRing a := by
            rw [← toBoolRing_inf, inf_eq_left.mpr hba]
          exact ha (hmul ▸ P.asIdeal.mul_mem_left (toBoolRing b) haP),
          ⟨⊥, fun h ↦ h P.asIdeal.zero_mem⟩,
          fun a ha b hb ↦ ⟨a ⊔ b, fun hab ↦ ?_, le_sup_left, le_sup_right⟩⟩
        have haP : toBoolRing a ∈ P.asIdeal := not_not.mp ha
        have hbP : toBoolRing b ∈ P.asIdeal := not_not.mp hb
        change toBoolRing (a ⊔ b) ∉ P.asIdeal at hab
        rw [toBoolRing_sup] at hab
        exact hab (P.asIdeal.add_mem (P.asIdeal.add_mem haP hbP)
          (P.asIdeal.mul_mem_left _ hbP)) }
  invFun U :=
    let hP := U.isPrime.toPrimePair
    ⟨idealOfOrderIdeal hP.I, isPrime_idealOfOrderIdeal hP.I_isPrime⟩
  left_inv P := PrimeSpectrum.ext <| Ideal.ext fun x ↦ by
    change x ∈ idealOfOrderIdeal _ ↔ x ∈ P.asIdeal
    rw [mem_idealOfOrderIdeal_iff]
    change ¬ (toBoolRing (ofBoolRing x) ∉ P.asIdeal) ↔ x ∈ P.asIdeal
    rw [toBoolRing_ofBoolRing, not_not]
  right_inv U := SetLike.ext fun x ↦ by
    change toBoolRing x ∉ idealOfOrderIdeal U.isPrime.toPrimePair.I ↔ x ∈ U
    rw [mem_idealOfOrderIdeal_iff, ofBoolRing_toBoolRing]
    exact not_not
  continuous_toFun := by
    refine continuous_generateFrom_iff.mpr ?_
    rintro _ ⟨x, rfl⟩
    change IsOpen {P : PrimeSpectrum (AsBoolRing B) | toBoolRing x ∉ P.asIdeal}
    exact PrimeSpectrum.isOpen_basicOpen (a := toBoolRing x)
  continuous_invFun := by
    rw [PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff]
    rintro _ ⟨x, rfl⟩
    have hpre : (fun U : StoneSpectrum B ↦
          (⟨idealOfOrderIdeal U.isPrime.toPrimePair.I,
            isPrime_idealOfOrderIdeal U.isPrime.toPrimePair.I_isPrime⟩ :
            PrimeSpectrum (AsBoolRing B))) ⁻¹'
        (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum (AsBoolRing B))) =
        StoneSpectrum.basicSet (ofBoolRing x) := by
      ext U
      simp only [Set.mem_preimage, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen,
        mem_idealOfOrderIdeal_iff]
      change ¬ (ofBoolRing x ∉ U) ↔ ofBoolRing x ∈ U
      exact not_not
    rw [hpre]
    exact StoneSpectrum.isOpen_basicSet (ofBoolRing x)

/-- Pointwise membership in `primeSpectrumAsBoolRingHomeomorphStoneSpectrum B P`: an element
`x : B` belongs to the image ultrafilter if and only if `toBoolRing x ∉ P.asIdeal`. -/
@[simp, grind =]
theorem mem_primeSpectrumAsBoolRingHomeomorphStoneSpectrum_iff
    {P : PrimeSpectrum (AsBoolRing B)} {x : B} :
    x ∈ primeSpectrumAsBoolRingHomeomorphStoneSpectrum B P ↔ toBoolRing x ∉ P.asIdeal :=
  Iff.rfl

/-- Pointwise membership in the inverse `(primeSpectrumAsBoolRingHomeomorphStoneSpectrum B).symm U`:
an element `x : AsBoolRing B` lies in the prime ideal if and only if `ofBoolRing x ∉ U`. -/
@[simp, grind =]
theorem mem_primeSpectrumAsBoolRingHomeomorphStoneSpectrum_symm_iff
    {U : StoneSpectrum B} {x : AsBoolRing B} :
    x ∈ ((primeSpectrumAsBoolRingHomeomorphStoneSpectrum B).symm U).asIdeal ↔
      ofBoolRing x ∉ U := by
  change x ∈ idealOfOrderIdeal U.isPrime.toPrimePair.I ↔ ofBoolRing x ∉ U
  rw [mem_idealOfOrderIdeal_iff]
  rfl

/-- Preimage of the Stone basic set `StoneSpectrum.basicSet x` under
`primeSpectrumAsBoolRingHomeomorphStoneSpectrum B` is the Zariski basic open
`PrimeSpectrum.basicOpen (toBoolRing x)`. -/
@[simp, grind =]
theorem preimage_basicSet_primeSpectrumAsBoolRingHomeomorphStoneSpectrum (x : B) :
    primeSpectrumAsBoolRingHomeomorphStoneSpectrum B ⁻¹' StoneSpectrum.basicSet x =
      PrimeSpectrum.basicOpen (toBoolRing x) :=
  rfl

end BooleanAlgebraSpectrum

end Papers.arxiv_2112_07821
