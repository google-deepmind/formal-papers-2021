module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Dow, Klaas Pieter Hart,
   "$\mathsf{PFA}$ and $\omega_1$-free compact spaces", arXiv:2104.13698,
   https://arxiv.org/abs/2104.13698, DOI: https://doi.org/10.1007/s10474-021-01197-9. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Forcing.CohenCollapse
public import PaperLib.Topology.Cardinal.ForcedGroundTopology
public import PaperLib.Topology.Cardinal.OmegaOneFree
public import PaperLib.Topology.Compactness.FeeblyCompact

/-!
# Preliminaries and Ultra-Fréchet Spaces (`arXiv:2104.13698`, Sections 1 and 3)

This module formalizes the foundational notions, preliminary observations, and ultra-Fréchet
definitions from Alan Dow and Klaas Pieter Hart, *"$\mathsf{PFA}$ and $\omega_1$-free compact
spaces"*, `arXiv:2104.13698v3` (*Acta Mathematica Hungarica*, 2022):

1. **Section 1 preliminaries (`main.tex`, lines 121–160)**:
   - Neighborhood-closure characterization of $\omega_1$-sequence convergence in regular spaces
     (`tendsto_omegaOne_iff_eventually_mem_closure`).
   - Mutual exclusivity of the first-countability / converging $\omega_1$-sequence dichotomy: a
     point with a countable local neighborhood base in a $T_1$ space cannot be the limit of a
     non-trivial (injective) $\omega_1$-sequence, since any $\omega_1$-sequence converging to it is
     eventually constant (`eventually_eq_of_isCountablyGenerated_nhds_of_tendsto`,
     `not_injective_of_isCountablyGenerated_nhds_of_tendsto`,
     `dichotomy_exclusive_of_firstCountableTopology`).
2. **Countable partial-function forcing $\mathrm{Fn}(\omega_1, 2, \aleph_1)$ (`main.tex`, lines
   248–258)**:
   - Canonical alias `FnOmegaOneTwo` for
     `Forcing.AddPoset (Cardinal.aleph 1) (Ordinal.omega 1 : Ordinal.{u}).ToType Bool`, which is
     $\omega$-closed and proper.
3. **Pseudointersections, cofinite set convergence, and ultra-Fréchet spaces (`main.tex`,
   Definition 6 and remarks, lines 308–345)**:
   - `IsPseudointersection`, `TendstoCofinite`, `IsUltraFrechet`, `IsForcedCountablyTight`, and
     `IsForcedUltraFrechet`.
   - Equivalence of `IsUltraFrechet` on compact spaces with the convergence-unrestricted
     formulation (`isUltraFrechet_iff_forall_free_ultrafilter_of_compactSpace`), uniqueness of the
     pseudointersection limit (`tendstoCofinite_of_isPseudointersection`), preservation of ground
     failure into extensions (`IsForcedCountablyTight.isCountablyTight`,
     `IsForcedUltraFrechet.isUltraFrechet`), first-countable witnesses
     (`IsUltraFrechet.of_firstCountableTopology`,
     `IsForcedCountablyTight.of_firstCountableTopology`,
     `IsForcedUltraFrechet.of_firstCountableTopology`).
4. **Convergent subset extraction in compact sequential spaces (`main.tex`, lines 341–366)**:
   - `exists_infinite_tendstoCofinite_of_sequentialSpace` and
     `exists_infinite_tendstoCofinite_ne_of_not_tendstoCofinite`.
5. **Non-vacuity witnesses**:
   - `cantorSpace_isUltraFrechet_and_isForcedUltraFrechet` and
     `exists_isForcedFreeConvUltrafilter_cantorSpace`.

## Main declarations

- `Papers.arxiv_2104_13698.FnOmegaOneTwo`
- `Papers.arxiv_2104_13698.tendsto_omegaOne_iff_eventually_mem_closure`
- `Papers.arxiv_2104_13698.eventually_eq_of_isCountablyGenerated_nhds_of_tendsto`
- `Papers.arxiv_2104_13698.not_injective_of_isCountablyGenerated_nhds_of_tendsto`
- `Papers.arxiv_2104_13698.dichotomy_exclusive_of_firstCountableTopology`
- `Papers.arxiv_2104_13698.IsPseudointersection`, `Papers.arxiv_2104_13698.TendstoCofinite`
- `Papers.arxiv_2104_13698.IsUltraFrechet`, `Papers.arxiv_2104_13698.IsForcedCountablyTight`,
  `Papers.arxiv_2104_13698.IsForcedUltraFrechet`
- `Papers.arxiv_2104_13698.isUltraFrechet_iff_forall_free_ultrafilter_of_compactSpace`
- `Papers.arxiv_2104_13698.tendstoCofinite_of_isPseudointersection`
- `Papers.arxiv_2104_13698.IsForcedCountablyTight.isCountablyTight`
- `Papers.arxiv_2104_13698.IsForcedCountablyTight.of_firstCountableTopology`
- `Papers.arxiv_2104_13698.IsForcedUltraFrechet.isUltraFrechet`
- `Papers.arxiv_2104_13698.IsForcedUltraFrechet.of_firstCountableTopology`
- `Papers.arxiv_2104_13698.exists_infinite_tendstoCofinite_of_sequentialSpace`
- `Papers.arxiv_2104_13698.exists_infinite_tendstoCofinite_ne_of_not_tendstoCofinite`
- `Papers.arxiv_2104_13698.cantorSpace_isUltraFrechet_and_isForcedUltraFrechet`
- `Papers.arxiv_2104_13698.exists_isForcedFreeConvUltrafilter_cantorSpace`

## Source correspondence

In `main.tex` (`arXiv:2104.13698v3`):

- Section 1, *Converging $\omega_1$-sequences* (lines 126–147):
  `tendsto_omegaOne_iff_eventually_mem_closure`,
  `eventually_eq_of_isCountablyGenerated_nhds_of_tendsto`,
  `not_injective_of_isCountablyGenerated_nhds_of_tendsto`,
  `dichotomy_exclusive_of_firstCountableTopology`
- Section 3, forcing poset $\mathrm{Fn}(\omega_1, 2, \aleph_1)$ (lines 248–258):
  `FnOmegaOneTwo`
- Section 3, Definition 6 and remarks (lines 308–345):
  `IsPseudointersection`, `TendstoCofinite`, `IsUltraFrechet`, `IsForcedCountablyTight`,
  `IsForcedUltraFrechet`, `isUltraFrechet_iff_forall_free_ultrafilter_of_compactSpace`,
  `tendstoCofinite_of_isPseudointersection`, `IsForcedCountablyTight.isCountablyTight`,
  `IsForcedCountablyTight.of_firstCountableTopology`, `IsForcedUltraFrechet.isUltraFrechet`,
  `IsForcedUltraFrechet.of_firstCountableTopology`,
  `exists_infinite_tendstoCofinite_of_sequentialSpace`,
  `exists_infinite_tendstoCofinite_ne_of_not_tendstoCofinite`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_13698

open Cardinal Filter Forcing Ordinal Set TopologicalSpace Topology

universe u v

/-! ### 1. Section 1 Preliminaries: Converging $\omega_1$-Sequences and Dichotomy Exclusivity -/

/-- The forcing partial order $\mathrm{Fn}(\omega_1, 2, \aleph_1)$ of countable partial functions
from $\omega_1$ to $2 = \mathrm{Bool}$, realized on the canonical `PaperLib` partial-function
poset `Forcing.AddPoset`. -/
abbrev FnOmegaOneTwo : Type u :=
  Forcing.AddPoset (Cardinal.aleph 1) (Ordinal.omega 1 : Ordinal.{u}).ToType Bool

/-- **Section 1 Regularity Characterization (`main.tex`, lines 137–142)**: in a regular topological
space $X$, an $\omega_1$-sequence $(s_\alpha)_{\alpha < \omega_1}$ converges to $x \in X$ if and
only if for every neighborhood $U$ of $x$ there exists $\alpha < \omega_1$ such that
$s_\beta \in \overline{U}$ for all $\beta \ge \alpha$. -/
theorem tendsto_omegaOne_iff_eventually_mem_closure {X : Type*} [TopologicalSpace X]
    [RegularSpace X] {s : (Ordinal.omega 1 : Ordinal.{v}).ToType → X} {x : X} :
    Filter.Tendsto s Filter.atTop (nhds x) ↔
      ∀ U ∈ nhds x, ∃ α : (Ordinal.omega 1 : Ordinal.{v}).ToType, ∀ β ≥ α, s β ∈ closure U := by
  refine ⟨fun hs U hU ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
    obtain ⟨α, hα⟩ := (TopologicalSpace.tendsto_omegaOne_nhds_iff.mp hs) V hVo hxV
    exact ⟨α, fun β hβ ↦ subset_closure (hVU (hα β hβ))⟩
  · rw [TopologicalSpace.tendsto_omegaOne_nhds_iff_closure]
    intro U hUo hxU
    exact h U (hUo.mem_nhds hxU)

/-- **Section 1 Tail Constancy at Countable-Character Points (`main.tex`, lines 144–146)**: in a
$T_1$ space $X$, if $x \in X$ has a countable local neighborhood base and an $\omega_1$-sequence
$(s_\alpha)_{\alpha < \omega_1}$ converges to $x$, then $(s_\alpha)$ is constant with value $x$ on a
tail $[\alpha, \omega_1)$. -/
theorem eventually_eq_of_isCountablyGenerated_nhds_of_tendsto {X : Type*} [TopologicalSpace X]
    [T1Space X] {x : X} [(nhds x).IsCountablyGenerated]
    {s : (Ordinal.omega 1 : Ordinal.{v}).ToType → X}
    (hs : Filter.Tendsto s Filter.atTop (nhds x)) :
    ∃ α : (Ordinal.omega 1 : Ordinal.{v}).ToType, ∀ β ≥ α, s β = x := by
  obtain ⟨B, hB⟩ := Filter.exists_antitone_basis (nhds x)
  have hex : ∀ n : ℕ, ∃ α : (Ordinal.omega 1 : Ordinal.{v}).ToType, ∀ β ≥ α, s β ∈ B n :=
    fun n ↦ Filter.eventually_atTop.mp (hs.eventually (hB.mem n))
  choose α hα using hex
  obtain ⟨γ, hγ⟩ := Ordinal.exists_gt_of_countable_omegaOneToType (Set.countable_range α)
  refine ⟨γ, fun β hβ ↦ ?_⟩
  by_contra hne
  have hcompl : ({s β}ᶜ : Set X) ∈ nhds x :=
    isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm hne)
  obtain ⟨n, -, hn⟩ := hB.toHasBasis.mem_iff.mp hcompl
  exact hn (hα n β ((hγ _ ⟨n, rfl⟩).le.trans hβ)) rfl

/-- **Section 1 Local Non-Injectivity (`main.tex`, lines 144–146)**: a point with a countable local
neighborhood base in a $T_1$ space cannot be the limit of an injective $\omega_1$-sequence. -/
theorem not_injective_of_isCountablyGenerated_nhds_of_tendsto {X : Type*} [TopologicalSpace X]
    [T1Space X] {x : X} [(nhds x).IsCountablyGenerated]
    {s : (Ordinal.omega 1 : Ordinal.{v}).ToType → X}
    (hs : Filter.Tendsto s Filter.atTop (nhds x)) :
    ¬ Function.Injective s := by
  intro hinj
  obtain ⟨α, hα⟩ := eventually_eq_of_isCountablyGenerated_nhds_of_tendsto hs
  exact (Ordinal.lt_omegaOneSucc α).ne
    (hinj ((hα α le_rfl).trans (hα (Ordinal.omegaOneSucc α) (Ordinal.lt_omegaOneSucc α).le).symm))

/-- **Section 1 Mutual Exclusivity of the Dichotomy (`main.tex`, lines 143–147)**: no
first-countable $T_1$ space contains a non-trivial (injective) converging $\omega_1$-sequence. -/
theorem dichotomy_exclusive_of_firstCountableTopology (X : Type u) [TopologicalSpace X]
    [FirstCountableTopology X] [T1Space X] :
    ¬ ∃ (s : (Ordinal.omega 1 : Ordinal.{u}).ToType → X) (x : X),
      Function.Injective s ∧ Filter.Tendsto s Filter.atTop (nhds x) := by
  rintro ⟨s, x, hinj, hs⟩
  exact not_injective_of_isCountablyGenerated_nhds_of_tendsto hs hinj

/-! ### 2. Pseudointersections and Cofinite Convergence -/

/-- A subset $a \subseteq \alpha$ is a *pseudointersection* of a family $\mathcal{F}$ of subsets of
$\alpha$ if $a \setminus A$ is finite for every $A \in \mathcal{F}$. -/
def IsPseudointersection {α : Type*} (ℱ : Set (Set α)) (a : Set α) : Prop :=
  ∀ A ∈ ℱ, (a \ A).Finite

lemma isPseudointersection_def {α : Type*} (ℱ : Set (Set α)) (a : Set α) :
    IsPseudointersection ℱ a = ∀ A ∈ ℱ, (a \ A).Finite := by
  rfl

@[simp, grind =]
lemma isPseudointersection_iff {α : Type*} {ℱ : Set (Set α)} {a : Set α} :
    IsPseudointersection ℱ a ↔ ∀ A ∈ ℱ, (a \ A).Finite := by
  rfl

/-- Pseudointersections are preserved under shrinking the family and passing to subsets. -/
theorem IsPseudointersection.mono {α : Type*} {ℱ 𝒢 : Set (Set α)} {a b : Set α}
    (h : IsPseudointersection ℱ a) (h𝒢 : 𝒢 ⊆ ℱ) (hba : b ⊆ a) :
    IsPseudointersection 𝒢 b :=
  fun A hA ↦ (h A (h𝒢 hA)).subset (Set.sdiff_subset_sdiff_left hba)

/-- The union of two pseudointersections of $\mathcal{F}$ is a pseudointersection of $\mathcal{F}$.
-/
theorem IsPseudointersection.union {α : Type*} {ℱ : Set (Set α)} {a b : Set α}
    (ha : IsPseudointersection ℱ a) (hb : IsPseudointersection ℱ b) :
    IsPseudointersection ℱ (a ∪ b) := fun A hA ↦ by
  rw [Set.union_sdiff_distrib]
  exact (ha A hA).union (hb A hA)

/-- Every countable subfamily of a free ultrafilter admits an infinite pseudointersection. -/
theorem exists_infinite_isPseudointersection_of_countable_ultrafilter {α : Type*}
    (𝒰 : Ultrafilter α) (hfree : (𝒰 : Filter α) ≤ Filter.cofinite)
    {ℱ : Set (Set α)} (hℱcnt : ℱ.Countable) (hℱsub : ∀ A ∈ ℱ, A ∈ 𝒰) :
    ∃ a : Set α, a.Infinite ∧ IsPseudointersection ℱ a := by
  classical
  have hmem_inf : ∀ S : Set α, S ∈ 𝒰 → S.Infinite := fun S hS hfin ↦ by
    have hcompl : Sᶜ ∈ (𝒰 : Filter α) := hfree hfin.compl_mem_cofinite
    have hempty : (∅ : Set α) ∈ (𝒰 : Filter α) := by
      simpa only [Set.inter_compl_self] using Filter.inter_mem hS hcompl
    exact 𝒰.empty_notMem hempty
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨A₀, hA₀⟩
  · exact ⟨Set.univ, hmem_inf Set.univ Filter.univ_mem, fun _ h ↦ False.elim h⟩
  · obtain ⟨enum, henum⟩ := hℱcnt.exists_eq_range ⟨A₀, hA₀⟩
    let B : ℕ → Set α := fun n ↦ ⋂ k ≤ n, enum k
    have hB_mem : ∀ n, B n ∈ 𝒰 := fun n ↦
      (Filter.biInter_mem (Set.finite_le_nat n)).mpr
        fun k _ ↦ hℱsub (enum k) (henum ▸ Set.mem_range_self k)
    have hstep : ∀ (n : ℕ) (S : Finset α), ∃ x : α, x ∈ B n ∧ x ∉ S := fun n S ↦ by
      obtain ⟨x, hxB, hxS⟩ := ((hmem_inf (B n) (hB_mem n)).sdiff S.finite_toSet).nonempty
      exact ⟨x, hxB, hxS⟩
    let acc : ℕ → Finset α :=
      Nat.rec {(hstep 0 ∅).choose} fun n S ↦ insert (hstep (n + 1) S).choose S
    let pick : ℕ → α := fun n ↦
      match n with
      | 0 => (hstep 0 ∅).choose
      | n + 1 => (hstep (n + 1) (acc n)).choose
    have hpick_acc : ∀ {m n : ℕ}, m ≤ n → pick m ∈ acc n := fun {m n} hmn ↦ by
      induction n with
      | zero =>
        obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn
        exact Finset.mem_singleton_self _
      | succ n ih =>
        rcases Nat.of_le_succ hmn with hle | rfl
        · exact Finset.mem_insert_of_mem (ih hle)
        · exact Finset.mem_insert_self _ _
    have hpick_B : ∀ n, pick n ∈ B n := fun n ↦ by
      cases n with
      | zero => exact (hstep 0 ∅).choose_spec.1
      | succ n => exact (hstep (n + 1) (acc n)).choose_spec.1
    have hpick_ne : ∀ {m n : ℕ}, m < n → pick n ≠ pick m := fun {m n} hmn heq ↦ by
      cases n with
      | zero => exact Nat.not_lt_zero m hmn
      | succ n =>
        have hmem : pick m ∈ acc n := hpick_acc (Nat.le_of_lt_succ hmn)
        rw [← heq] at hmem
        exact (hstep (n + 1) (acc n)).choose_spec.2 hmem
    have hpick_inj : Function.Injective pick := fun m n heq ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hpick_ne hlt heq.symm
      · exact hpick_ne hgt heq
    refine ⟨Set.range pick, Set.infinite_range_of_injective hpick_inj, fun A hA ↦ ?_⟩
    rw [henum] at hA
    obtain ⟨k, rfl⟩ := hA
    refine ((Set.finite_lt_nat k).image pick).subset ?_
    rintro _ ⟨⟨n, rfl⟩, hnot⟩
    refine ⟨n, ?_, rfl⟩
    by_contra hge
    exact hnot (Set.mem_iInter₂.mp (hpick_B n) k (le_of_not_gt hge))

/-- A subset $a \subseteq X$ of a topological space *converges to $x$* (in the cofinite subset
sense of Dow–Hart) if $a \setminus U$ is finite for every open neighborhood $U$ of $x$. -/
def TendstoCofinite {X : Type*} [TopologicalSpace X] (a : Set X) (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U → (a \ U).Finite

lemma tendstoCofinite_def {X : Type*} [TopologicalSpace X] (a : Set X) (x : X) :
    TendstoCofinite a x = ∀ U : Set X, IsOpen U → x ∈ U → (a \ U).Finite := by
  rfl

@[simp, grind =]
lemma tendstoCofinite_iff {X : Type*} [TopologicalSpace X] {a : Set X} {x : X} :
    TendstoCofinite a x ↔ ∀ U : Set X, IsOpen U → x ∈ U → (a \ U).Finite := by
  rfl

/-- Cofinite subset convergence is preserved under passing to subsets. -/
theorem TendstoCofinite.mono_subset {X : Type*} [TopologicalSpace X] {a b : Set X} {x : X}
    (ha : TendstoCofinite a x) (hba : b ⊆ a) : TendstoCofinite b x :=
  fun U hUo hxU ↦ (ha U hUo hxU).subset (Set.sdiff_subset_sdiff_left hba)

/-- The union of two subsets converging to $x$ also converges to $x$. -/
theorem TendstoCofinite.union {X : Type*} [TopologicalSpace X] {a b : Set X} {x : X}
    (ha : TendstoCofinite a x) (hb : TendstoCofinite b x) : TendstoCofinite (a ∪ b) x :=
  fun U hUo hxU ↦ by
    rw [Set.union_sdiff_distrib]
    exact (ha U hUo hxU).union (hb U hUo hxU)

/-- In a Hausdorff space, an infinite subset has at most one cofinite limit. -/
theorem TendstoCofinite.unique {X : Type*} [TopologicalSpace X] [T2Space X] {a : Set X}
    (hinf : a.Infinite) {x y : X} (hx : TendstoCofinite a x) (hy : TendstoCofinite a y) :
    x = y := by
  by_contra hne
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩ := t2_separation hne
  refine hinf (((hx U hUo hxU).union (hy V hVo hyV)).subset fun z hz ↦ ?_)
  by_cases hzU : z ∈ U
  · exact Or.inr ⟨hz, fun hzV ↦ Set.disjoint_left.mp hdisj hzU hzV⟩
  · exact Or.inl ⟨hz, hzU⟩

/-- If an infinite subset $a \subseteq X$ converges to $x$ and $a \setminus S$ is finite, then
$x \in \overline{S}$. -/
theorem TendstoCofinite.mem_closure_of_diff_finite {X : Type*} [TopologicalSpace X] {a S : Set X}
    {x : X} (hinf : a.Infinite) (ha : TendstoCofinite a x) (hdiff : (a \ S).Finite) :
    x ∈ closure S := by
  rw [mem_closure_iff]
  intro U hUo hxU
  obtain ⟨z, hza, hznot⟩ := (hinf.sdiff ((ha U hUo hxU).union hdiff)).nonempty
  refine ⟨z, ?_, ?_⟩
  · by_contra h; exact hznot (Or.inl ⟨hza, h⟩)
  · by_contra h; exact hznot (Or.inr ⟨hza, h⟩)

/-- Every infinite subset $a \subseteq X$ converging to $x$ satisfies $x \in \overline{a}$. -/
theorem TendstoCofinite.mem_closure {X : Type*} [TopologicalSpace X] {a : Set X} {x : X}
    (hinf : a.Infinite) (ha : TendstoCofinite a x) : x ∈ closure a :=
  ha.mem_closure_of_diff_finite hinf (by simp)

/-- In a Hausdorff space, subsets converging to distinct points have finite intersection. -/
theorem TendstoCofinite.finite_inter_of_ne {X : Type*} [TopologicalSpace X] [T2Space X]
    {a b : Set X} {x y : X} (ha : TendstoCofinite a x) (hb : TendstoCofinite b y)
    (hne : x ≠ y) : (a ∩ b).Finite := by
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩ := t2_separation hne
  refine ((ha U hUo hxU).union (hb V hVo hyV)).subset fun z ⟨hza, hzb⟩ ↦ ?_
  by_cases hzU : z ∈ U
  · exact Or.inr ⟨hzb, fun hzV ↦ Set.disjoint_left.mp hdisj hzU hzV⟩
  · exact Or.inl ⟨hza, hzU⟩

/-- The range of any convergent $\mathbb{N}$-sequence converges to its limit in the cofinite sense.
-/
theorem TendstoCofinite.of_tendsto_nat {X : Type*} [TopologicalSpace X] {u : ℕ → X} {x : X}
    (hlim : Filter.Tendsto u Filter.atTop (nhds x)) :
    TendstoCofinite (Set.range u) x := fun U hUo hxU ↦ by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (hUo.mem_nhds hxU))
  refine ((Set.finite_lt_nat N).image u).subset ?_
  rintro _ ⟨⟨n, rfl⟩, hnot⟩
  refine ⟨n, ?_, rfl⟩
  by_contra hge
  exact hnot (hN n (le_of_not_gt hge))

/-! ### 3. Definition 6: Ultra-Fréchet Spaces and Forced Ultra-Fréchet Property -/

/-- **Definition 6 (`main.tex`, lines 308–314)**: a topological space $Z$ is
*ultra-Fréchet* if $Z$ has countable tightness and for every countable subset $D \subseteq Z$ and
every free ultrafilter $\mathcal{U}$ on $D$ (`(𝒰 : Filter D) ≤ Filter.cofinite`) that converges in
$Z$, there exists a countable subfamily $\mathcal{U}' \subseteq \mathcal{U}$ such that every
infinite pseudointersection of $\mathcal{U}'$ in $D$ converges in $Z$. -/
def IsUltraFrechet (Z : Type u) [TopologicalSpace Z] : Prop :=
  TopologicalSpace.IsCountablyTight Z ∧
    ∀ (D : Set Z), D.Countable →
      ∀ (𝒰 : Ultrafilter D), (𝒰 : Filter D) ≤ Filter.cofinite →
        (∃ x : Z, Filter.Tendsto (Subtype.val : D → Z) (𝒰 : Filter D) (nhds x)) →
          ∃ 𝒰' : Set (Set D), 𝒰'.Countable ∧ (∀ A ∈ 𝒰', A ∈ 𝒰) ∧
            ∀ a : Set D, a.Infinite → IsPseudointersection 𝒰' a →
              ∃ y : Z, TendstoCofinite ((Subtype.val : D → Z) '' a) y

lemma isUltraFrechet_def (Z : Type u) [TopologicalSpace Z] :
    IsUltraFrechet Z =
      (TopologicalSpace.IsCountablyTight Z ∧
        ∀ (D : Set Z), D.Countable →
          ∀ (𝒰 : Ultrafilter D), (𝒰 : Filter D) ≤ Filter.cofinite →
            (∃ x : Z, Filter.Tendsto (Subtype.val : D → Z) (𝒰 : Filter D) (nhds x)) →
              ∃ 𝒰' : Set (Set D), 𝒰'.Countable ∧ (∀ A ∈ 𝒰', A ∈ 𝒰) ∧
                ∀ a : Set D, a.Infinite → IsPseudointersection 𝒰' a →
                  ∃ y : Z, TendstoCofinite ((Subtype.val : D → Z) '' a) y) := by
  rfl

@[simp, grind =]
lemma isUltraFrechet_iff {Z : Type u} [TopologicalSpace Z] :
    IsUltraFrechet Z ↔
      TopologicalSpace.IsCountablyTight Z ∧
        ∀ (D : Set Z), D.Countable →
          ∀ (𝒰 : Ultrafilter D), (𝒰 : Filter D) ≤ Filter.cofinite →
            (∃ x : Z, Filter.Tendsto (Subtype.val : D → Z) (𝒰 : Filter D) (nhds x)) →
              ∃ 𝒰' : Set (Set D), 𝒰'.Countable ∧ (∀ A ∈ 𝒰', A ∈ 𝒰) ∧
                ∀ a : Set D, a.Infinite → IsPseudointersection 𝒰' a →
                  ∃ y : Z, TendstoCofinite ((Subtype.val : D → Z) '' a) y := by
  rfl

/-- **Remark after Definition 6 (`main.tex`, lines 316–320)**: on a compact space $Z$, every
ultrafilter on $D \subseteq Z$ converges in $Z$, so `IsUltraFrechet Z` agrees with the unquantified
formulation over all free ultrafilters on countable subsets of $Z$. -/
theorem isUltraFrechet_iff_forall_free_ultrafilter_of_compactSpace (Z : Type u)
    [TopologicalSpace Z] [CompactSpace Z] :
    IsUltraFrechet Z ↔
      TopologicalSpace.IsCountablyTight Z ∧
        ∀ (D : Set Z), D.Countable →
          ∀ (𝒰 : Ultrafilter D), (𝒰 : Filter D) ≤ Filter.cofinite →
            ∃ 𝒰' : Set (Set D), 𝒰'.Countable ∧ (∀ A ∈ 𝒰', A ∈ 𝒰) ∧
              ∀ a : Set D, a.Infinite → IsPseudointersection 𝒰' a →
                ∃ y : Z, TendstoCofinite ((Subtype.val : D → Z) '' a) y := by
  rw [isUltraFrechet_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun D ↦ imp_congr_right fun _ ↦
    forall_congr' fun 𝒰 ↦ imp_congr_right fun _ ↦
      ⟨fun h ↦ ?_, fun h _ ↦ h⟩
  obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds
    (𝒰.map (Subtype.val : D → Z)) (by simp)
  exact h ⟨x, hx⟩

/-- **Remark after Definition 6 (`main.tex`, lines 322–325)**: in a regular Hausdorff space, all
infinite pseudointersections of a witnessing countable subfamily $\mathcal{U}'$ of $\mathcal{U}$
converge to the same point, namely the limit $x$ of $\mathcal{U}$. -/
theorem tendstoCofinite_of_isPseudointersection {Z : Type*} [TopologicalSpace Z]
    [RegularSpace Z] [T2Space Z] {D : Set Z} {𝒰 : Ultrafilter D}
    (hfree : (𝒰 : Filter D) ≤ Filter.cofinite) {x : Z}
    (hlim : Filter.Tendsto (Subtype.val : D → Z) (𝒰 : Filter D) (nhds x))
    {𝒰' : Set (Set D)} (h𝒰'cnt : 𝒰'.Countable) (h𝒰'sub : ∀ A ∈ 𝒰', A ∈ 𝒰)
    (hconv : ∀ a : Set D, a.Infinite → IsPseudointersection 𝒰' a →
      ∃ y : Z, TendstoCofinite ((Subtype.val : D → Z) '' a) y)
    {a : Set D} (ha_inf : a.Infinite) (ha_pi : IsPseudointersection 𝒰' a) :
    TendstoCofinite ((Subtype.val : D → Z) '' a) x := by
  obtain ⟨y, hy⟩ := hconv a ha_inf ha_pi
  have hyx : y = x := by
    by_contra hne
    obtain ⟨F, ⟨hF_nhds, hF_cl⟩, hFy⟩ :=
      (closed_nhds_basis x).mem_iff.mp (isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm hne))
    obtain ⟨V, hVF, hVo, hxV⟩ := mem_nhds_iff.mp hF_nhds
    have hVmem : (Subtype.val : D → Z) ⁻¹' V ∈ 𝒰 := hlim (hVo.mem_nhds hxV)
    obtain ⟨b, hb_inf, hb_pi⟩ :=
      exists_infinite_isPseudointersection_of_countable_ultrafilter 𝒰 hfree
        (h𝒰'cnt.insert ((Subtype.val : D → Z) ⁻¹' V))
        (fun A hA ↦ (Set.mem_insert_iff.mp hA).elim (fun h ↦ h ▸ hVmem) (h𝒰'sub A))
    have hb_pi' : IsPseudointersection 𝒰' b :=
      hb_pi.mono (Set.subset_insert _ _) subset_rfl
    obtain ⟨z, hz⟩ := hconv (a ∪ b) (ha_inf.mono Set.subset_union_left) (ha_pi.union hb_pi')
    have hza : TendstoCofinite ((Subtype.val : D → Z) '' a) z :=
      hz.mono_subset (Set.image_mono Set.subset_union_left)
    have hzb : TendstoCofinite ((Subtype.val : D → Z) '' b) z :=
      hz.mono_subset (Set.image_mono Set.subset_union_right)
    have hyz : y = z := hy.unique (ha_inf.image Subtype.val_injective.injOn) hza
    have hb_diff : ((Subtype.val : D → Z) '' b \ V).Finite := by
      refine ((hb_pi ((Subtype.val : D → Z) ⁻¹' V) (Set.mem_insert _ _)).image
        (Subtype.val : D → Z)).subset ?_
      rintro _ ⟨⟨d, hdb, rfl⟩, hdV⟩
      exact ⟨d, ⟨hdb, hdV⟩, rfl⟩
    have hz_clV : z ∈ closure V :=
      hzb.mem_closure_of_diff_finite (hb_inf.image Subtype.val_injective.injOn) hb_diff
    exact hFy (closure_minimal hVF hF_cl (hyz.symm ▸ hz_clV)) rfl
  exact hyx ▸ hy

/-- Every first-countable space is ultra-Fréchet. -/
theorem IsUltraFrechet.of_firstCountableTopology (Z : Type u) [TopologicalSpace Z]
    [FirstCountableTopology Z] : IsUltraFrechet Z := by
  refine ⟨TopologicalSpace.isCountablyTight_of_firstCountableTopology Z,
    fun D _ 𝒰 _ ⟨x, hlim⟩ ↦ ?_⟩
  obtain ⟨B, hB⟩ := Filter.exists_antitone_basis (nhds x)
  refine ⟨Set.range (fun n : ℕ ↦ (Subtype.val : D → Z) ⁻¹' B n), Set.countable_range _, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hlim (hB.mem n)
  · intro a _ ha_pi
    refine ⟨x, fun U hUo hxU ↦ ?_⟩
    obtain ⟨n, -, hn⟩ := hB.toHasBasis.mem_iff.mp (hUo.mem_nhds hxU)
    refine ((ha_pi ((Subtype.val : D → Z) ⁻¹' B n) (Set.mem_range_self n)).image
      (Subtype.val : D → Z)).subset ?_
    rintro _ ⟨⟨d, hda, rfl⟩, hdU⟩
    exact ⟨d, ⟨hda, fun hdB ↦ hdU (hn hdB)⟩, rfl⟩

/-- **Boolean-Valued Free Convergent Ultrafilter Predicate**: `IsForcedFreeConvUltrafilter p₀ u`
asserts that below `p₀ : P` in `Forcing.RegularOpenAlgebra P`, `u : Set D → RegularOpenAlgebra P`
is a free ultrafilter on `D` converging in the ground-base topology of `Z`. -/
def IsForcedFreeConvUltrafilter {P : Type*} [Preorder P] {Z : Type*} [TopologicalSpace Z]
    {D : Set Z} (p₀ : P) (u : Set D → Forcing.RegularOpenAlgebra P) : Prop :=
  Forcing.toRegularOpen p₀ ≤ u Set.univ ∧
    (∀ F : Set D, F.Finite → Forcing.toRegularOpen p₀ ⊓ u F = ⊥) ∧
    (∀ A₁ A₂ : Set D,
      Forcing.toRegularOpen p₀ ⊓ u (A₁ ∩ A₂) =
        Forcing.toRegularOpen p₀ ⊓ u A₁ ⊓ u A₂) ∧
    (∀ A : Set D, Forcing.toRegularOpen p₀ ≤ u A ⊔ u Aᶜ) ∧
    Forcing.toRegularOpen p₀ ≤
      sSup (Set.range fun x : Z ↦
        sInf ((fun U : Set Z ↦ u ((Subtype.val : D → Z) ⁻¹' U)) '' {U | IsOpen U ∧ x ∈ U}))

lemma isForcedFreeConvUltrafilter_def {P : Type*} [Preorder P] {Z : Type*} [TopologicalSpace Z]
    {D : Set Z} (p₀ : P) (u : Set D → Forcing.RegularOpenAlgebra P) :
    IsForcedFreeConvUltrafilter p₀ u =
      (Forcing.toRegularOpen p₀ ≤ u Set.univ ∧
        (∀ F : Set D, F.Finite → Forcing.toRegularOpen p₀ ⊓ u F = ⊥) ∧
        (∀ A₁ A₂ : Set D,
          Forcing.toRegularOpen p₀ ⊓ u (A₁ ∩ A₂) =
            Forcing.toRegularOpen p₀ ⊓ u A₁ ⊓ u A₂) ∧
        (∀ A : Set D, Forcing.toRegularOpen p₀ ≤ u A ⊔ u Aᶜ) ∧
        Forcing.toRegularOpen p₀ ≤
          sSup (Set.range fun x : Z ↦
            sInf ((fun U : Set Z ↦ u ((Subtype.val : D → Z) ⁻¹' U)) ''
              {U | IsOpen U ∧ x ∈ U}))) := by
  rfl

@[simp, grind =]
lemma isForcedFreeConvUltrafilter_iff {P : Type*} [Preorder P] {Z : Type*} [TopologicalSpace Z]
    {D : Set Z} {p₀ : P} {u : Set D → Forcing.RegularOpenAlgebra P} :
    IsForcedFreeConvUltrafilter p₀ u ↔
      Forcing.toRegularOpen p₀ ≤ u Set.univ ∧
        (∀ F : Set D, F.Finite → Forcing.toRegularOpen p₀ ⊓ u F = ⊥) ∧
        (∀ A₁ A₂ : Set D,
          Forcing.toRegularOpen p₀ ⊓ u (A₁ ∩ A₂) =
            Forcing.toRegularOpen p₀ ⊓ u A₁ ⊓ u A₂) ∧
        (∀ A : Set D, Forcing.toRegularOpen p₀ ≤ u A ⊔ u Aᶜ) ∧
        Forcing.toRegularOpen p₀ ≤
          sSup (Set.range fun x : Z ↦
            sInf ((fun U : Set Z ↦ u ((Subtype.val : D → Z) ⁻¹' U)) ''
              {U | IsOpen U ∧ x ∈ U})) := by
  rfl

/-- **Forced Countable Tightness (`main.tex`, Definition 6 and Lemma 7, lines 308–339)**:
`(Z, ⟨τ_Z⟩)` has countable tightness upon forcing with $P$ if whenever a condition $p_0 \in P$
forces a point $x \in Z$ into the extension closure of a Boolean-valued subset
$A : Z \to \mathrm{RO}(P)$ (meaning every ground-open neighborhood $U \ni x$ satisfies
$e_P(p_0) \le \bigvee_{z \in U} A(z)$), some extension $q \le p_0$ decides a countable subset
$B \subseteq Z$ forced into $A$ with $x \in \overline{B}$. -/
def IsForcedCountablyTight (P : Type*) [Preorder P] (Z : Type u) [TopologicalSpace Z] : Prop :=
  ∀ (p₀ : P) (A : Z → Forcing.RegularOpenAlgebra P) (x : Z),
    (∀ U : Set Z, IsOpen U → x ∈ U → Forcing.toRegularOpen p₀ ≤ ⨆ z ∈ U, A z) →
      ∃ q ≤ p₀, ∃ B : Set Z, B.Countable ∧
        (∀ b ∈ B, Forcing.toRegularOpen q ≤ A b) ∧ x ∈ closure B

lemma isForcedCountablyTight_def (P : Type*) [Preorder P] (Z : Type u) [TopologicalSpace Z] :
    IsForcedCountablyTight P Z =
      ∀ (p₀ : P) (A : Z → Forcing.RegularOpenAlgebra P) (x : Z),
        (∀ U : Set Z, IsOpen U → x ∈ U → Forcing.toRegularOpen p₀ ≤ ⨆ z ∈ U, A z) →
          ∃ q ≤ p₀, ∃ B : Set Z, B.Countable ∧
            (∀ b ∈ B, Forcing.toRegularOpen q ≤ A b) ∧ x ∈ closure B := by
  rfl

@[simp, grind =]
lemma isForcedCountablyTight_iff {P : Type*} [Preorder P] {Z : Type u} [TopologicalSpace Z] :
    IsForcedCountablyTight P Z ↔
      ∀ (p₀ : P) (A : Z → Forcing.RegularOpenAlgebra P) (x : Z),
        (∀ U : Set Z, IsOpen U → x ∈ U → Forcing.toRegularOpen p₀ ≤ ⨆ z ∈ U, A z) →
          ∃ q ≤ p₀, ∃ B : Set Z, B.Countable ∧
            (∀ b ∈ B, Forcing.toRegularOpen q ≤ A b) ∧ x ∈ closure B := by
  rfl

/-- If $P$ is nonempty and `(Z, ⟨τ_Z⟩)` has forced countable tightness over $P$, then $Z$ has
countable tightness in the ground model. -/
theorem IsForcedCountablyTight.isCountablyTight {P : Type*} [Preorder P] [Nonempty P]
    {Z : Type u} [TopologicalSpace Z] (hf : IsForcedCountablyTight P Z) :
    TopologicalSpace.IsCountablyTight Z := by
  classical
  rw [TopologicalSpace.isCountablyTight_iff]
  intro S x hx
  obtain ⟨p₀⟩ := ‹Nonempty P›
  let A : Z → Forcing.RegularOpenAlgebra P := fun z ↦ if z ∈ S then ⊤ else ⊥
  have hx_cl : ∀ U : Set Z, IsOpen U → x ∈ U → Forcing.toRegularOpen p₀ ≤ ⨆ z ∈ U, A z :=
    fun U hUo hxU ↦ by
      obtain ⟨z, hzU, hzS⟩ := mem_closure_iff.mp hx U hUo hxU
      have hAz : A z = ⊤ := ite_eq_left hzS
      exact le_top.trans (hAz ▸ le_biSup A hzU)
  obtain ⟨q, _, B, hBcnt, hBA, hxB⟩ := hf p₀ A x hx_cl
  refine ⟨B, fun b hb ↦ ?_, hBcnt, hxB⟩
  by_contra hnot
  have hle : Forcing.toRegularOpen q ≤ ⊥ := by
    have h := hBA b hb; dsimp only [A] at h; rwa [ite_eq_right hnot] at h
  exact Forcing.toRegularOpen_ne_bot q (le_bot_iff.mp hle)

/-- Every first-countable space remains countably tight upon forcing with any $\omega$-closed
preorder $P$. -/
theorem IsForcedCountablyTight.of_firstCountableTopology (P : Type*) [Preorder P]
    [Forcing.IsOmegaClosed P] (Z : Type u) [TopologicalSpace Z] [FirstCountableTopology Z] :
    IsForcedCountablyTight P Z := by
  classical
  rw [isForcedCountablyTight_iff]
  intro p₀ A x hx_cl
  obtain ⟨V, hV⟩ := Filter.exists_antitone_basis (nhds x)
  have hstep_ex : ∀ (n : ℕ) (p : Set.Iic p₀),
      ∃ q : Set.Iic p₀, q ≤ p ∧ ∃ z ∈ V n, Forcing.toRegularOpen q.val ≤ A z :=
    fun n p ↦ by
      obtain ⟨U, hUV, hUo, hxU⟩ := mem_nhds_iff.mp (hV.mem n)
      have hp : Forcing.toRegularOpen p.val ≤ ⨆ z ∈ U, A z :=
        (Forcing.toRegularOpen.monotone p.prop).trans (hx_cl U hUo hxU)
      have hex_z : ∃ z ∈ U, Forcing.toRegularOpen p.val ⊓ A z ≠ ⊥ := by
        by_contra! hall
        have hbot : Forcing.toRegularOpen p.val = ⊥ := by
          calc
            Forcing.toRegularOpen p.val
                = Forcing.toRegularOpen p.val ⊓ ⨆ z ∈ U, A z := (inf_eq_left.mpr hp).symm
            _ = ⨆ z : Z, (Forcing.toRegularOpen p.val ⊓ ⨆ (_ : z ∈ U), A z) :=
                inf_iSup_eq (Forcing.toRegularOpen p.val) _
            _ = ⊥ := iSup_eq_bot.mpr fun z ↦ by
                rw [inf_iSup_eq]
                exact iSup_eq_bot.mpr (hall z)
        exact Forcing.toRegularOpen_ne_bot p.val hbot
      obtain ⟨z, hzU, hne⟩ := hex_z
      obtain ⟨s₀, hs₀⟩ := Forcing.exists_toRegularOpen_le hne
      obtain ⟨r, hrs₀, hrp⟩ :=
        Forcing.compat_iff.mp ((Forcing.toRegularOpen_le_iff.mp (hs₀.trans inf_le_left)) s₀ le_rfl)
      exact ⟨⟨r, hrp.trans p.prop⟩, hrp, z, hUV hzU,
        (Forcing.toRegularOpen.monotone hrs₀).trans (hs₀.trans inf_le_right)⟩
  let seq : ℕ → Set.Iic p₀ := Nat.rec ⟨p₀, le_rfl⟩ fun n cur ↦ (hstep_ex n cur).choose
  have hseq_step : ∀ n : ℕ, seq (n + 1) ≤ seq n ∧
      ∃ z ∈ V n, Forcing.toRegularOpen (seq (n + 1)).val ≤ A z :=
    fun n ↦ (hstep_ex n (seq n)).choose_spec
  obtain ⟨q, hq⟩ := Forcing.IsOmegaClosed.exists_lowerBound_nat (fun n ↦ (seq n).val)
    (antitone_nat_of_succ_le fun n ↦ (hseq_step n).1)
  choose b hbV hbA using fun n : ℕ ↦ (hseq_step n).2
  refine ⟨q, (hq 0).trans le_rfl, Set.range b, Set.countable_range b, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (Forcing.toRegularOpen.monotone (hq (n + 1))).trans (hbA n)
  · rw [mem_closure_iff_nhds_basis hV.toHasBasis]
    intro n _
    exact ⟨b n, ⟨n, rfl⟩, hbV n⟩

/-- **Forced Ultra-Fréchet Property (`main.tex`, Definition 6 and Lemma 7, lines 308–339 and
420–425)**: `(Z, ⟨τ_Z⟩)` is ultra-Fréchet upon forcing with $P$ if `(Z, ⟨τ_Z⟩)` has forced countable
tightness over $P$ (`IsForcedCountablyTight P Z`) and for every countable subset $D \subseteq Z$,
condition $p_0 \in P$, and forced free convergent ultrafilter `u` on $D$ below $p_0$, some
extension $q \le p_0$ decides a countable subfamily $\mathcal{U}'$ forced into `u` whose infinite
pseudointersections all converge in $Z$ (note that since ground-model open sets form a base for the
extension topology on $Z$, convergence of a subset of $D$ in the extension topology coincides with
`TendstoCofinite` in $Z$). -/
def IsForcedUltraFrechet (P : Type*) [Preorder P] (Z : Type u) [TopologicalSpace Z] : Prop :=
  IsForcedCountablyTight P Z ∧
    ∀ (D : Set Z), D.Countable →
      ∀ (p₀ : P) (u : Set D → Forcing.RegularOpenAlgebra P),
        IsForcedFreeConvUltrafilter p₀ u →
          ∃ (q : P), q ≤ p₀ ∧ ∃ 𝒰' : Set (Set D), 𝒰'.Countable ∧
            (∀ A ∈ 𝒰', Forcing.toRegularOpen q ≤ u A) ∧
            ∀ a : Set D, a.Infinite → IsPseudointersection 𝒰' a →
              ∃ y : Z, TendstoCofinite ((Subtype.val : D → Z) '' a) y

lemma isForcedUltraFrechet_def (P : Type*) [Preorder P] (Z : Type u) [TopologicalSpace Z] :
    IsForcedUltraFrechet P Z =
      (IsForcedCountablyTight P Z ∧
        ∀ (D : Set Z), D.Countable →
          ∀ (p₀ : P) (u : Set D → Forcing.RegularOpenAlgebra P),
            IsForcedFreeConvUltrafilter p₀ u →
              ∃ (q : P), q ≤ p₀ ∧ ∃ 𝒰' : Set (Set D), 𝒰'.Countable ∧
                (∀ A ∈ 𝒰', Forcing.toRegularOpen q ≤ u A) ∧
                ∀ a : Set D, a.Infinite → IsPseudointersection 𝒰' a →
                  ∃ y : Z, TendstoCofinite ((Subtype.val : D → Z) '' a) y) := by
  rfl

@[simp, grind =]
lemma isForcedUltraFrechet_iff {P : Type*} [Preorder P] {Z : Type u} [TopologicalSpace Z] :
    IsForcedUltraFrechet P Z ↔
      IsForcedCountablyTight P Z ∧
        ∀ (D : Set Z), D.Countable →
          ∀ (p₀ : P) (u : Set D → Forcing.RegularOpenAlgebra P),
            IsForcedFreeConvUltrafilter p₀ u →
              ∃ (q : P), q ≤ p₀ ∧ ∃ 𝒰' : Set (Set D), 𝒰'.Countable ∧
                (∀ A ∈ 𝒰', Forcing.toRegularOpen q ≤ u A) ∧
                ∀ a : Set D, a.Infinite → IsPseudointersection 𝒰' a →
                  ∃ y : Z, TendstoCofinite ((Subtype.val : D → Z) '' a) y := by
  rfl

/-- **Ground-Model Reduction (`main.tex`, lines 337–339)**: if $P$ is nonempty and $Z$ satisfies
`IsForcedUltraFrechet P Z`, then $Z$ satisfies `IsUltraFrechet Z` in the ground model ("a 'bad'
pair $\langle D, \mathcal{U} \rangle$ from the ground model is still 'bad' in the extension"). -/
theorem IsForcedUltraFrechet.isUltraFrechet {P : Type*} [Preorder P] [Nonempty P] {Z : Type u}
    [TopologicalSpace Z] (hf : IsForcedUltraFrechet P Z) : IsUltraFrechet Z := by
  classical
  refine ⟨hf.1.isCountablyTight, fun D hDcnt 𝒰 hfree ⟨x, hlim⟩ ↦ ?_⟩
  obtain ⟨p₀⟩ := ‹Nonempty P›
  let ℱ : Filter D := 𝒰
  let u : Set D → Forcing.RegularOpenAlgebra P := fun A ↦ if A ∈ ℱ then ⊤ else ⊥
  have hu : IsForcedFreeConvUltrafilter p₀ u := by
    refine ⟨?_, fun F hF ↦ ?_, fun A₁ A₂ ↦ ?_, fun A ↦ ?_, ?_⟩
    · dsimp only [u]; rw [ite_eq_left Filter.univ_mem]; exact le_top
    · have hnot : F ∉ ℱ := fun hmem ↦
        𝒰.empty_notMem (by simpa using Filter.inter_mem hmem (hfree hF.compl_mem_cofinite))
      dsimp only [u]; rw [ite_eq_right hnot]; exact inf_bot_eq _
    · dsimp only [u]
      by_cases h₁ : A₁ ∈ ℱ <;> by_cases h₂ : A₂ ∈ ℱ
      · rw [ite_eq_left (Filter.inter_mem h₁ h₂), ite_eq_left h₁, ite_eq_left h₂]
        simp
      · have hnot : A₁ ∩ A₂ ∉ ℱ := fun h ↦ h₂ (Filter.mem_of_superset h Set.inter_subset_right)
        rw [ite_eq_right hnot, ite_eq_left h₁, ite_eq_right h₂]
        simp
      · have hnot : A₁ ∩ A₂ ∉ ℱ := fun h ↦ h₁ (Filter.mem_of_superset h Set.inter_subset_left)
        rw [ite_eq_right hnot, ite_eq_right h₁, ite_eq_left h₂]
        simp
      · have hnot : A₁ ∩ A₂ ∉ ℱ := fun h ↦ h₁ (Filter.mem_of_superset h Set.inter_subset_left)
        rw [ite_eq_right hnot, ite_eq_right h₁, ite_eq_right h₂]
        simp
    · dsimp only [u]
      rcases 𝒰.mem_or_compl_mem A with hA | hAc
      · have hA' : A ∈ ℱ := hA
        rw [ite_eq_left hA', top_sup_eq]; exact le_top
      · have hAc' : Aᶜ ∈ ℱ := hAc
        rw [ite_eq_left hAc', sup_top_eq]; exact le_top
    · refine le_trans ?_ (le_sSup ⟨x, rfl⟩)
      dsimp only
      have htop : sInf ((fun U : Set Z ↦ u ((Subtype.val : D → Z) ⁻¹' U)) ''
          {U | IsOpen U ∧ x ∈ U}) = ⊤ := by
        refine eq_top_iff.mpr (le_sInf ?_)
        rintro _ ⟨U, ⟨hUo, hxU⟩, rfl⟩
        have hmem : (Subtype.val : D → Z) ⁻¹' U ∈ ℱ := hlim (hUo.mem_nhds hxU)
        dsimp only [u]; rw [ite_eq_left hmem]
      rw [htop]
      exact le_top
  obtain ⟨q, _, 𝒰', h𝒰'cnt, h𝒰'sub, hconv⟩ := hf.2 D hDcnt p₀ u hu
  refine ⟨𝒰', h𝒰'cnt, fun A hA ↦ ?_, hconv⟩
  change A ∈ ℱ
  by_contra hnot
  have hle : Forcing.toRegularOpen q ≤ ⊥ := by
    have h := h𝒰'sub A hA; dsimp only [u] at h; rwa [ite_eq_right hnot] at h
  exact Forcing.toRegularOpen_ne_bot q (le_bot_iff.mp hle)

/-- Every first-countable space remains ultra-Fréchet upon forcing with any $\omega$-closed
preorder $P$. -/
theorem IsForcedUltraFrechet.of_firstCountableTopology (P : Type*) [Preorder P]
    [Forcing.IsOmegaClosed P] (Z : Type u) [TopologicalSpace Z] [FirstCountableTopology Z] :
    IsForcedUltraFrechet P Z := by
  refine ⟨IsForcedCountablyTight.of_firstCountableTopology P Z, fun D _ p₀ u hu ↦ ?_⟩
  have hconv := (isForcedFreeConvUltrafilter_iff.mp hu).2.2.2.2
  rw [sSup_range] at hconv
  have hex_x : ∃ x : Z,
      Forcing.toRegularOpen p₀ ⊓
        sInf ((fun U : Set Z ↦ u ((Subtype.val : D → Z) ⁻¹' U)) ''
          {U | IsOpen U ∧ x ∈ U}) ≠ ⊥ := by
    by_contra! hall
    have hbot : Forcing.toRegularOpen p₀ = ⊥ := by
      calc
        Forcing.toRegularOpen p₀
            = Forcing.toRegularOpen p₀ ⊓
                ⨆ x : Z, sInf ((fun U : Set Z ↦ u ((Subtype.val : D → Z) ⁻¹' U)) ''
                  {U | IsOpen U ∧ x ∈ U}) := (inf_eq_left.mpr hconv).symm
        _ = ⨆ x : Z, (Forcing.toRegularOpen p₀ ⊓
                sInf ((fun U : Set Z ↦ u ((Subtype.val : D → Z) ⁻¹' U)) ''
                  {U | IsOpen U ∧ x ∈ U})) := inf_iSup_eq _ _
        _ = ⊥ := iSup_eq_bot.mpr hall
    exact Forcing.toRegularOpen_ne_bot p₀ hbot
  obtain ⟨x, hx_ne⟩ := hex_x
  obtain ⟨s₀, hs₀⟩ := Forcing.exists_toRegularOpen_le hx_ne
  obtain ⟨q, hqs₀, hqp₀⟩ :=
    Forcing.compat_iff.mp ((Forcing.toRegularOpen_le_iff.mp (hs₀.trans inf_le_left)) s₀ le_rfl)
  have hq_inf : Forcing.toRegularOpen q ≤
      sInf ((fun U : Set Z ↦ u ((Subtype.val : D → Z) ⁻¹' U)) '' {U | IsOpen U ∧ x ∈ U}) :=
    (Forcing.toRegularOpen.monotone hqs₀).trans (hs₀.trans inf_le_right)
  obtain ⟨B, hB⟩ := Filter.exists_antitone_basis (nhds x)
  have hopen : ∀ n : ℕ, ∃ U : Set Z, U ⊆ B n ∧ IsOpen U ∧ x ∈ U :=
    fun n ↦ mem_nhds_iff.mp (hB.mem n)
  choose U hUB hUo hxU using hopen
  refine ⟨q, hqp₀, Set.range (fun n : ℕ ↦ (Subtype.val : D → Z) ⁻¹' U n),
    Set.countable_range _, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hq_inf.trans (sInf_le ⟨U n, ⟨hUo n, hxU n⟩, rfl⟩)
  · intro a _ ha_pi
    refine ⟨x, fun V hVo hxV ↦ ?_⟩
    obtain ⟨n, -, hn⟩ := hB.toHasBasis.mem_iff.mp (hVo.mem_nhds hxV)
    refine ((ha_pi ((Subtype.val : D → Z) ⁻¹' U n) (Set.mem_range_self n)).image
      (Subtype.val : D → Z)).subset ?_
    rintro _ ⟨⟨d, hda, rfl⟩, hdV⟩
    exact ⟨d, ⟨hda, fun hdU ↦ hdV (hn (hUB n hdU))⟩, rfl⟩

/-! ### 4. Convergent Subset Extraction in Compact Sequential Spaces (`main.tex`, lines 341–366) -/

/-- **Sequential Subset Convergence (`main.tex`, lines 341–345)**: in a compact sequential
space $X$, every infinite subset $c \subseteq X$ contains an infinite subset converging to some
point of $X$. -/
theorem exists_infinite_tendstoCofinite_of_sequentialSpace {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [SequentialSpace X] {c : Set X} (hc_inf : c.Infinite) :
    ∃ a ⊆ c, a.Infinite ∧ ∃ y : X, TendstoCofinite a y := by
  have : SeqCompactSpace X := seqCompactSpace_of_sequentialSpace_countablyCompactSpace
  let u : ℕ ↪ c := hc_inf.natEmbedding
  obtain ⟨y, -, φ, hφ_mono, hlim⟩ :=
    SeqCompactSpace.isSeqCompact_univ (x := fun n ↦ (u n : X)) (fun _ ↦ Set.mem_univ _)
  have hcomp_inj : Function.Injective (fun n ↦ (u (φ n) : X)) :=
    (Subtype.val_injective.comp u.injective).comp hφ_mono.injective
  refine ⟨Set.range (fun n ↦ (u (φ n) : X)), ?_,
    Set.infinite_range_of_injective hcomp_inj, y, TendstoCofinite.of_tendsto_nat hlim⟩
  rintro _ ⟨n, rfl⟩
  exact (u (φ n)).2

/-- **Non-Limit Convergent Subset Extraction (`main.tex`, lines 361–366)**: in a compact
sequential space $X$, if an infinite subset $c \subseteq X$ does not converge to $x$, then $c$
contains an infinite subset converging to some point $y \neq x$. -/
theorem exists_infinite_tendstoCofinite_ne_of_not_tendstoCofinite {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [SequentialSpace X] {c : Set X} {x : X}
    (hnot : ¬ TendstoCofinite c x) :
    ∃ a ⊆ c, a.Infinite ∧ ∃ y : X, y ≠ x ∧ TendstoCofinite a y := by
  rw [tendstoCofinite_iff] at hnot
  push Not at hnot
  obtain ⟨U, hUo, hxU, hinf⟩ := hnot
  obtain ⟨a, ha_sub, ha_inf, y, hy⟩ := exists_infinite_tendstoCofinite_of_sequentialSpace hinf
  refine ⟨a, ha_sub.trans Set.sdiff_subset, ha_inf, y, ?_, hy⟩
  intro hyx
  have hcl : y ∈ closure (Uᶜ) :=
    closure_mono (ha_sub.trans fun _ hz ↦ hz.2) (hy.mem_closure ha_inf)
  rw [hUo.isClosed_compl.closure_eq] at hcl
  exact hcl (hyx ▸ hxU)

/-! ### 5. Non-Vacuity Witnesses -/

private lemma isOmegaClosed_fnOmegaOneTwo_defs : Forcing.IsOmegaClosed FnOmegaOneTwo.{u} := by
  rw [Forcing.isOmegaClosed_iff]
  intro f hf
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  let U : Set Ω := ⋃ n : ℕ, (f n).toPFun.Dom
  have hUcnt : U.Countable := Set.countable_iUnion fun n ↦
    Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lt_aleph_one_iff.mp (f n).card_dom_lt)
  have hUcard : #U < Cardinal.aleph 1 :=
    (Cardinal.le_aleph0_iff_set_countable.mpr hUcnt).trans_lt Cardinal.aleph0_lt_aleph_one
  let q : FnOmegaOneTwo.{u} :=
    { toPFun := fun x ↦ ⟨x ∈ U, fun hx ↦
        (f (Set.mem_iUnion.mp hx).choose).toPFun.fn x (Set.mem_iUnion.mp hx).choose_spec⟩
      card_dom_lt := hUcard }
  refine ⟨q, fun n ↦ Forcing.AddPoset.le_iff_dom_subset_and_fn_eq.mpr ⟨?_, fun x hxn hxq ↦ ?_⟩⟩
  · exact fun x hxn ↦ Set.mem_iUnion.mpr ⟨n, hxn⟩
  · let m := (Set.mem_iUnion.mp hxq).choose
    have hxm : x ∈ (f m).toPFun.Dom := (Set.mem_iUnion.mp hxq).choose_spec
    have hc : Forcing.Compat (f m) (f n) :=
      Forcing.compat_iff.mpr ⟨f (max m n), hf (le_max_left m n), hf (le_max_right m n)⟩
    exact Forcing.fn_eq_of_compat hc x hxm hxn

/-- **Non-Vacuity Witness for `IsUltraFrechet`, `IsForcedCountablyTight`, and
`IsForcedUltraFrechet`**: in every universe `u`, the Cantor space `ℕ → ULift.{u} Bool` is both
ultra-Fréchet and forced countably tight / ultra-Fréchet over `FnOmegaOneTwo.{u}`. -/
theorem cantorSpace_isUltraFrechet_and_isForcedUltraFrechet :
    IsUltraFrechet (ℕ → ULift.{u} Bool) ∧
      IsForcedCountablyTight FnOmegaOneTwo.{u} (ℕ → ULift.{u} Bool) ∧
      IsForcedUltraFrechet FnOmegaOneTwo.{u} (ℕ → ULift.{u} Bool) := by
  let e : Bool ≃ₜ ULift.{u} Bool := Homeomorph.ulift.{u, 0}.symm
  have : DiscreteTopology (ULift.{u} Bool) := e.symm.isEmbedding.discreteTopology
  have : Forcing.IsOmegaClosed FnOmegaOneTwo.{u} := isOmegaClosed_fnOmegaOneTwo_defs
  exact ⟨IsUltraFrechet.of_firstCountableTopology (ℕ → ULift.{u} Bool),
    IsForcedCountablyTight.of_firstCountableTopology FnOmegaOneTwo.{u} (ℕ → ULift.{u} Bool),
    IsForcedUltraFrechet.of_firstCountableTopology FnOmegaOneTwo.{u} (ℕ → ULift.{u} Bool)⟩

/-- **Non-Vacuity Witness for `IsForcedFreeConvUltrafilter`, `TendstoCofinite`, and
`IsPseudointersection`**: in every universe `u`, the sequence `n ↦ (k ↦ ULift.up (decide (k = n)))`
in `ℕ → ULift.{u} Bool` forms a countable infinite subset `D` converging cofinitely to the constant
`false` point `x₀`, and any free ultrafilter `𝒰` on `D` induces a canonical forced free convergent
ultrafilter below `(⊤ : FnOmegaOneTwo.{u})` with empty-family pseudointersection `Set.univ`. -/
theorem exists_isForcedFreeConvUltrafilter_cantorSpace :
    ∃ (D : Set (ℕ → ULift.{u} Bool)) (x₀ : ℕ → ULift.{u} Bool)
      (u : Set D → Forcing.RegularOpenAlgebra FnOmegaOneTwo.{u}),
      D.Countable ∧ D.Infinite ∧ TendstoCofinite D x₀ ∧
        IsForcedFreeConvUltrafilter (⊤ : FnOmegaOneTwo.{u}) u ∧
        IsPseudointersection (∅ : Set (Set D)) Set.univ := by
  let seq : ℕ → ℕ → ULift.{u} Bool := fun n k ↦ ULift.up (decide (k = n))
  let D : Set (ℕ → ULift.{u} Bool) := Set.range seq
  let x₀ : ℕ → ULift.{u} Bool := fun _ ↦ ULift.up false
  have hseq_inj : Function.Injective seq := fun m n hmn ↦ by
    have hval : ULift.up (decide (m = m)) = ULift.up (decide (m = n)) := congrFun hmn m
    have hdec : decide (m = m) = decide (m = n) := ULift.up.inj hval
    have htrue : decide (m = n) = true := hdec.symm.trans (decide_eq_true rfl)
    exact of_decide_eq_true htrue
  have hDcnt : D.Countable := Set.countable_range seq
  have hDinf : D.Infinite := Set.infinite_range_of_injective hseq_inj
  have hlim_nat : Filter.Tendsto seq Filter.atTop (nhds x₀) := by
    rw [tendsto_pi_nhds]
    intro k
    refine tendsto_nhds_of_eventually_eq ?_
    refine Filter.eventually_atTop.mpr ⟨k + 1, fun n hn ↦ ?_⟩
    have hne : k ≠ n := Nat.ne_of_lt (Nat.lt_of_succ_le hn)
    dsimp only [seq, x₀]
    rw [decide_eq_false hne]
  classical
  have htc : TendstoCofinite D x₀ := TendstoCofinite.of_tendsto_nat hlim_nat
  have : Infinite D := hDinf.to_subtype
  let 𝒰 : Ultrafilter D := Ultrafilter.of (Filter.cofinite : Filter D)
  have hfree : (𝒰 : Filter D) ≤ Filter.cofinite := Ultrafilter.of_le Filter.cofinite
  have hlim_D : Filter.Tendsto (Subtype.val : D → ℕ → ULift.{u} Bool) (𝒰 : Filter D) (nhds x₀) := by
    rw [tendsto_nhds]
    intro U hUo hx₀U
    have hfin : (D \ U).Finite := htc U hUo hx₀U
    let S : Set D := (Subtype.val : D → ℕ → ULift.{u} Bool) ⁻¹' U
    have hSc_fin : Sᶜ.Finite := by
      refine ((hfin).preimage Subtype.val_injective.injOn).subset ?_
      rintro ⟨d, hdD⟩ hdnot
      exact ⟨hdD, hdnot⟩
    exact hfree (by simpa only [S, compl_compl] using hSc_fin.compl_mem_cofinite)
  let ℱ : Filter D := 𝒰
  let u : Set D → Forcing.RegularOpenAlgebra FnOmegaOneTwo.{u} :=
    fun A ↦ if A ∈ ℱ then ⊤ else ⊥
  have hu : IsForcedFreeConvUltrafilter (⊤ : FnOmegaOneTwo.{u}) u := by
    refine ⟨?_, fun F hF ↦ ?_, fun A₁ A₂ ↦ ?_, fun A ↦ ?_, ?_⟩
    · dsimp only [u]; rw [ite_eq_left Filter.univ_mem]; exact le_top
    · have hnot : F ∉ ℱ := fun hmem ↦
        𝒰.empty_notMem (by simpa using Filter.inter_mem hmem (hfree hF.compl_mem_cofinite))
      dsimp only [u]; rw [ite_eq_right hnot]; exact inf_bot_eq _
    · dsimp only [u]
      by_cases h₁ : A₁ ∈ ℱ <;> by_cases h₂ : A₂ ∈ ℱ
      · rw [ite_eq_left (Filter.inter_mem h₁ h₂), ite_eq_left h₁, ite_eq_left h₂]
        simp
      · have hnot : A₁ ∩ A₂ ∉ ℱ := fun h ↦ h₂ (Filter.mem_of_superset h Set.inter_subset_right)
        rw [ite_eq_right hnot, ite_eq_left h₁, ite_eq_right h₂]
        simp
      · have hnot : A₁ ∩ A₂ ∉ ℱ := fun h ↦ h₁ (Filter.mem_of_superset h Set.inter_subset_left)
        rw [ite_eq_right hnot, ite_eq_right h₁, ite_eq_left h₂]
        simp
      · have hnot : A₁ ∩ A₂ ∉ ℱ := fun h ↦ h₁ (Filter.mem_of_superset h Set.inter_subset_left)
        rw [ite_eq_right hnot, ite_eq_right h₁, ite_eq_right h₂]
        simp
    · dsimp only [u]
      rcases 𝒰.mem_or_compl_mem A with hA | hAc
      · have hA' : A ∈ ℱ := hA
        rw [ite_eq_left hA', top_sup_eq]; exact le_top
      · have hAc' : Aᶜ ∈ ℱ := hAc
        rw [ite_eq_left hAc', sup_top_eq]; exact le_top
    · refine le_trans ?_ (le_sSup ⟨x₀, rfl⟩)
      dsimp only
      have htop : sInf ((fun U : Set (ℕ → ULift.{u} Bool) ↦
          u ((Subtype.val : D → ℕ → ULift.{u} Bool) ⁻¹' U)) ''
          {U | IsOpen U ∧ x₀ ∈ U}) = ⊤ := by
        refine eq_top_iff.mpr (le_sInf ?_)
        rintro _ ⟨U, ⟨hUo, hx₀U⟩, rfl⟩
        have hmem : (Subtype.val : D → ℕ → ULift.{u} Bool) ⁻¹' U ∈ ℱ :=
          hlim_D (hUo.mem_nhds hx₀U)
        dsimp only [u]; rw [ite_eq_left hmem]
      rw [htop]
      exact le_top
  exact ⟨D, x₀, u, hDcnt, hDinf, htc, hu, fun _ h ↦ False.elim h⟩

end Papers.arxiv_2104_13698
