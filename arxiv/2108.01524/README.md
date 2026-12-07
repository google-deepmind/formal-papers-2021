# Generalising Kapranov's Theorem for Tropical Geometry over Hyperfields (`arXiv:2108.01524`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of James Maxwell, *"Generalising Kapranov's theorem for tropical geometry over
hyperfields"*, `arXiv:2108.01524` (`arXiv:2108.01524v3`, published in *Journal of Algebra* 637
(2024), DOI: https://doi.org/10.1016/j.jalgebra.2023.09.018).

## Formalization Notes

Source: James Maxwell, *Generalising Kapranov's theorem for tropical geometry over hyperfields*,
`arXiv:2108.01524` (`main.tex`, April 2022 manuscript corresponding to
`arXiv:2108.01524v3`; published in *Journal of Algebra* 637 (2024),
DOI: https://doi.org/10.1016/j.jalgebra.2023.09.018).

### 1. Omitted Surjectivity Hypothesis in Generalised Kapranov's Theorem (Theorem 1.1, lines 145–148; Theorem 3.4, lines 566–569)

### Source Statement and Proof Step
In Section 1 (Theorem 1.1, `main.tex` lines 145–148) and Section 3 (Theorem 3.4, *Generalised
Kapranov's Theorem*, `main.tex` lines 566–569), the theorem states that for any relatively
algebraically closed (RAC) hyperfield homomorphism $f : \mathbb{H} \to \mathbb{T}$ and any
multivariate polynomial $p \in \mathbb{H}[X_1, \dots, X_n]$,
$$V(f_*(p)) = f(V(p)),$$
without assuming that $f$ is surjective. Earlier in Section 2.4 (Example 2.30, `main.tex` lines
409–411), the paper explicitly observes that the RAC definition does not require $f$ to be
surjective (illustrated there by the transcendental field inclusion
$\mathbb{Q} \hookrightarrow \mathbb{Q}(\alpha)$). However, the first step of the reverse-inclusion
proof in Section 3 (`main.tex` line 576) chooses coordinate lifts $\lambda_i \in f^{-1}(a_i)$ for an
arbitrary point $\underline{a} = (a_1, \dots, a_n) \in V(f_*(p)) \subseteq \mathbb{T}^n$, which
requires each $a_i$ to lie in the image of $f$ when $n \ge 2$.

### Counterexample Without Surjectivity
Consider the order-preserving inclusion $\iota : \mathbb{Q} \hookrightarrow \mathbb{R}$ and the
induced hyperfield homomorphism
$$\iota_* : \mathbb{T}_{\mathbb{Q}} \to \mathbb{T}$$
from the rational tropical hyperfield `MaxTropHyper ℚ` into the real tropical hyperfield
`MaxTropHyper ℝ` (`Papers.arxiv_2108_01524.ratCastTropHom` in
`Papers/arxiv_2108_01524/Kapranov.lean`).

1. **Univariate RAC holds (`isRelAlgClosed_ratCastTropHom`)**: For every nonzero univariate
   polynomial $p \in \mathbb{T}_{\mathbb{Q}}[X]$ and every root $b \in V(\iota_*(p))$, either
   $b = -\infty = \iota_*(-\infty)$ with $c_0 = -\infty$ (so $-\infty \in V(p)$), or $b = r \in \mathbb{R}$
   attains the maximum of $c_k + k r$ at two distinct exponents $i_1 < i_2$ in the support of $p$
   with $c_{i_1}, c_{i_2} \in \mathbb{Q}$. Then $(i_2 - i_1) r = c_{i_1} - c_{i_2}$ forces
   $r = (c_{i_1} - c_{i_2}) / (i_2 - i_1) \in \mathbb{Q}$, and strict monotonicity of
   $\mathbb{Q} \hookrightarrow \mathbb{R}$ implies $r \in V(p)$ in $\mathbb{T}_{\mathbb{Q}}$.
2. **Multivariate variety equality fails (`errata_kapranov_counterexample_ratCastTropHom` and
   `not_forall_kapranov_without_surjective`)**: For the bivariate polynomial
   $p(X_0, X_1) = X_0 \boxplus X_1 \in \mathbb{T}_{\mathbb{Q}}[X_0, X_1]$ (`errataTropBinomial`), the
   point $(\sqrt{2}, \sqrt{2}) \in \mathbb{T}^2$ belongs to $V(\iota_*(p))$ because the two monomial
   terms attain the same value $\sqrt{2}$ in $\mathbb{T}$, yet $(\sqrt{2}, \sqrt{2}) \notin \iota_*(V(p))$
   because $\sqrt{2} \notin \mathbb{Q}$ (`ofVal_sqrt_two_notMem_range_ratCastTropHom`).

### Formalization
Both sharp forms of the theorem are proved in `Papers/arxiv_2108_01524/Kapranov.lean`:
- **Unconditional range-restricted form (`generalised_kapranov_inter_range`)**: For every RAC
  homomorphism $f : \mathbb{H} \to \mathbb{T}$ and every $p \in \mathbb{H}[X_1, \dots, X_n]$,
  $$V(f_*(p)) \cap (\mathrm{im}\, f)^n = f(V(p)).$$
- **Surjective form (`generalised_kapranov`)**: Adding `(hf_surj : Function.Surjective f)` yields the
  full equality $V(f_*(p)) = f(V(p))$. Both main applications in the paper — the logarithmic-modulus
  map $\eta : \mathbb{T}\mathbb{C} \to \mathbb{T}$ (`eta_surjective`, `tropComplex_kapranov`) and
  surjective valuations $\mathrm{trop} : K \to \mathbb{R} \cup \{-\infty\}$ on algebraically closed
  fields (`classical_kapranov_mvPolynomial`, `classical_kapranov_laurent`) — satisfy surjectivity and
  therefore hold without extra hypotheses.

## Source & Attribution

- **Title**: *Generalising Kapranov's theorem for tropical geometry over hyperfields*
- **Author(s)**: James Maxwell
- **Copyright**: Copyright © 2024 James Maxwell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.01524 (`arXiv:2108.01524`, manuscript version `arXiv:2108.01524v3`); DOI: https://doi.org/10.1016/j.jalgebra.2023.09.018; *Journal of Algebra* 637 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Open conjectures**: The two open conjectures posed in Section 4 (Conjectures 4.6 and 4.7: whether every doubly distributive hyperfield satisfies the root-multiplicity bound and the linear-factor inheritance property) are formalized as canonical `Prop` definitions `Hyperstructure.HyperPoly.DoublyDistributiveMultiplicityBoundConjecture` and `Hyperstructure.HyperPoly.DoublyDistributiveInheritanceConjecture` in `PaperLib/Algebra/Hyperstructure/HyperPolynomial.lean` (never assumed as axioms), and verified unconditionally on the motivating classes `KrasnerHyper`, `DiscreteHyper K`, and `MaxTropHyper G` (`doublyDistributive_known_instances`).
- **Formalization note repair**: Theorem 1.1 / Theorem 3.4 (*Generalised Kapranov's Theorem*) omits surjectivity of the RAC homomorphism $f : \mathbb{H} \to \mathbb{T}$ when lifting coordinate tuples in $n \ge 2$ variables. As documented in [Formalization Notes](#formalization-notes), `Papers/arxiv_2108_01524/Kapranov.lean` proves a counterexample without surjectivity via the RAC inclusion $\mathbb{T}_{\mathbb{Q}} \hookrightarrow \mathbb{T}$ (`errata_kapranov_counterexample_ratCastTropHom`), proves the unconditional range-restricted equality $V(f_*(p)) \cap (\mathrm{im}\, f)^n = f(V(p))$ (`generalised_kapranov_inter_range`), and proves the full equality $V(f_*(p)) = f(V(p))$ for surjective RAC homomorphisms (`generalised_kapranov`), from which both main applications ($\eta : \mathbb{T}\mathbb{C} \to \mathbb{T}$ and surjective valuations $K \to \mathbb{R} \cup \{-\infty\}$ on algebraically closed fields, instantiated concretely on $\mathbb{C}\llbracket \mathbb{R} \rrbracket$) follow unconditionally.

## Module Architecture

### Shared `PaperLib` Foundations (`PaperLib/Algebra/Hyperstructure/`)
- `PaperLib/Algebra/Hyperstructure/FinsetSum.lean`: finite multiset/finset hypersums `AddCanonicalHypergroup.haddMultiset` and `AddCanonicalHypergroup.haddFinset`, unital hyperring homomorphisms `Hyperstructure.HyperringHom`, and `CommKrasnerHyperring.IsDoublyDistributive`.
- `PaperLib/Algebra/Hyperstructure/HyperPolynomial.lean`: univariate (`Hyperstructure.HyperPoly`) and multivariate (`Hyperstructure.MvHyperPoly`) polynomials over hyperstructures, set-valued evaluation, varieties, multivalued polynomial multiplication, Baker–Lorscheid recursive root multiplicity `HyperPoly.rootMult`, `HasMultiplicityBound`, `HasMultiplicityEquality`, `HasInheritance`, `DoublyDistributiveMultiplicityBoundConjecture`, `DoublyDistributiveInheritanceConjecture`, and field polynomial bridges.
- `PaperLib/Algebra/Hyperstructure/TropComplex.lean`: the phase hyperfield `Hyperstructure.PhaseHyper` ($\mathbb{P}$) and Viro's tropical complex hyperfield `Hyperstructure.TropComplex` ($\mathbb{T}\mathbb{C}$), including hyperaddition laws and finite hypersum domination/closed-disk lemmas.
- `PaperLib/Algebra/Hyperstructure/TropicalHyperfield.lean`: the Krasner hyperfield `Hyperstructure.KrasnerHyper` ($\mathbb{K}$), sign hyperfield `Hyperstructure.SignHyper` ($\mathbb{S}$), max-plus and min-plus tropical hyperfields `Hyperstructure.MaxTropHyper` / `Hyperstructure.MinTropHyper` ($\mathbb{T}$), and additive valuation bridge `AddValuation.toMaxTropHyperHom`.

### Paper Formalization (`Papers/arxiv_2108_01524/`, exported via `Papers/arxiv_2108_01524.lean`)
All declarations reside inside `namespace Papers.arxiv_2108_01524`:
- `Papers/arxiv_2108_01524/Defs.lean`: Section 2.1–2.4 definitions and examples, plus Lemma 2.37 (`eta`, `norm_lt_of_eta_lt`, `IsRelAlgClosed`, `isRelAlgClosed_ratFuncInclHom`, `not_surjective_ratFuncInclHom`, `IsHyperfieldAlgClosed`, `isHyperfieldAlgClosed_krasnerHyper`, `isHyperfieldAlgClosed_iff_isRelAlgClosed_ofHyperfield`, `isHyperfieldAlgClosed_maxTropHyper_real`, `not_isRelAlgClosed_signOfReal`, `not_isRelAlgClosed_phaseOfComplex`).
- `Papers/arxiv_2108_01524/TropicalComplex.lean`: Section 2.5 root characterizations over $\mathbb{T}\mathbb{C}$ and $\mathbb{T}$ (Propositions 2.35 and 2.36: `mem_variety_tropComplex_of_max_Icc`, `mem_variety_maxTropHyper_iff_exists_two_max_range`, `mem_variety_maxTropHyper_iff_exists_two_max_support`), Theorem 2.38 (`isRelAlgClosed_eta`), Corollary 2.40 (`isHyperfieldAlgClosed_tropComplex`), and Example 2.42 (`example_tropComplex_quadratic_lift`).
- `Papers/arxiv_2108_01524/KrasnerMultiplicity.lean`: root multiplicity at $0$ (`rootMult_zero_eq_min_support`) and exact multiplicities, multiplicity equality, multiplicity bound, and inheritance over $\mathbb{K}$ (`krasnerHyper_hasMultiplicityEquality`, `krasnerHyper_hasInheritance`).
- `Papers/arxiv_2108_01524/TropicalMultiplicity.lean`: root-multiplicity bound over $\mathbb{T}_G$ (`maxTropHyper_hasMultiplicityBound`), Proposition 4.2 (`prop_b_field_rootMult_le`, `prop_b_field_rootMult_eq_of_splits`), Lemma 4.3 (`lemma_local_back_inclusion`), and Example 2.32 (`isRelAlgClosed_toMaxTropHyperHom`).
- `Papers/arxiv_2108_01524/CharacterisingRAC.lean`: Section 4 Example 4.4 (`phase_to_krasner_multiplicity_counterexample`), doubly distributive instances (`doublyDistributive_known_instances`), Lemma 4.8 (`fiber_rootMult_le_of_hasMultiplicityBound_of_hasInheritance`), Theorem 4.10 (`fiber_rootMult_eq_of_hasMultiplicityEquality_and_hasInheritance`, `isRelAlgClosed_of_hasMultiplicityEquality_and_hasInheritance`), Remark 4.11 $\mathbb{C}\llbracket \mathbb{R} \rrbracket$ instantiation (`hahnSeries_toMaxTropHyperHom_rac_and_fiber_eq`), and Example 4.12 (`not_hasMultiplicityBound_tropComplex`).
- `Papers/arxiv_2108_01524/Kapranov.lean`: Lemma 3.2 (`image_mvVariety_subset_variety_map`), monomial-curve pullback (`monomialPullback`, `exists_injOn_expDot`), Generalised Kapranov's Theorem (`generalised_kapranov_inter_range`, `generalised_kapranov`), rational-to-real tropical counterexample (`errata_kapranov_counterexample_ratCastTropHom`), $\mathbb{T}\mathbb{C} \to \mathbb{T}$ Kapranov (`tropComplex_kapranov`), and Classical Kapranov (`classical_kapranov_mvPolynomial`, `classical_kapranov_laurent`, `classical_kapranov_hahnSeries_complex`).

## Source-to-Lean Correspondence

| Source label (`main.tex`:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Sec. 1 Thm. 1.1 (`main.tex`:145) & Sec. 3 Thm. 3.4 (`main.tex`:566) | `generalised_kapranov`, `generalised_kapranov_inter_range`, `errata_kapranov_counterexample_ratCastTropHom` | `[Finite σ] [KrasnerHyperfield H]`, RAC `f : HyperringHom H (MaxTropHyper ℝ)`, plus `Function.Surjective f` in `generalised_kapranov` (omitted in source; counterexample without surjectivity in [Formalization Notes](#formalization-notes)) | `(p.map f).variety = (fun x i ↦ f (x i)) '' p.variety` (and range-restricted equality without surjectivity) | `MvHyperPoly.variety`, `MvHyperPoly.map`, `IsRelAlgClosed`, `MaxTropHyper` | Jointly instantiated on `eta : TropComplex → MaxTropHyper ℝ` and `(HahnSeries.addVal ℝ ℂ).toMaxTropHyperHom` | Faithful (surjectivity repair; see [Formalization Notes](#formalization-notes)) |
| Sec. 2.3 Ex. 2.18 (`main.tex`:330) | `eta`, `eta_of_ne_zero`, `eta_surjective` | Nonzero `z : TropComplex` mapped to `MaxTropHyper.ofVal (Real.log ‖z.val‖)`, `0 ↦ 0` | Valid surjective `HyperringHom TropComplex (MaxTropHyper ℝ)` | `HyperringHom`, `TropComplex`, `MaxTropHyper`, `Real.log` | Guarded `z = 0` before `Real.log ‖z.val‖`; verified norm positivity | `FAITHFUL` |
| Sec. 2.4 Def. 2.29 (`main.tex`:402) & univariate consequence (`main.tex`:406) | `IsRelAlgClosed`, `IsRelAlgClosed.variety_map_eq_image` | `[KrasnerHyperfield H₁] [KrasnerHyperfield H₂]`, `f : HyperringHom H₁ H₂`, nonzero `p : HyperPoly H₁` | Root lifting from `(p.map f).variety` to `p.variety` and `(p.map f).variety = f '' p.variety` | `HyperPoly.variety`, `HyperPoly.map`, `HyperringHom` | Nonzero guard `p ≠ 0` matches transcendental non-surjective RAC example | `FAITHFUL` |
| Sec. 2.4 Ex. 2.30 (`main.tex`:409) | `isRelAlgClosed_ratFuncInclHom`, `not_surjective_ratFuncInclHom`, `isRelAlgClosed_and_not_surjective_ratFunc_rat` | Arbitrary `[Field K]` (generalizing `ℚ`) for `K ↪ RatFunc K` | `IsRelAlgClosed (ratFuncInclHom K)` and `¬ Function.Surjective (ratFuncInclHom K)` | `DiscreteHyper`, `RatFunc`, `RingHom.toHyperringHom` | Specialized explicitly to `ℚ ↪ ℚ(X)` | `GENERALIZES` |
| Sec. 2.4 Def. 2.31 & Krasner criterion (`main.tex`:413–417) | `IsHyperfieldAlgClosed`, `isHyperfieldAlgClosed_krasnerHyper`, `isHyperfieldAlgClosed_iff_isRelAlgClosed_ofHyperfield` | `[KrasnerHyperfield H]`, positive degree `0 < p.natDegree` | `IsHyperfieldAlgClosed KrasnerHyper` and `IsHyperfieldAlgClosed H ↔ IsRelAlgClosed (KrasnerHyper.ofHyperfield H)` | `HyperPoly.natDegree`, `HyperPoly.variety`, `KrasnerHyper.ofHyperfield` | Verified equivalence forces `0 < p.natDegree` convention | `FAITHFUL` |
| Sec. 2.4 Ex. 2.32 (`main.tex`:421) | `isRelAlgClosed_toMaxTropHyperHom` | `[Field K] [IsAlgClosed K]`, linearly ordered abelian group `G` (generalizing `ℝ`), `v : AddValuation K (WithTop G)` | `IsRelAlgClosed v.toMaxTropHyperHom` | `AddValuation.toMaxTropHyperHom`, `DiscreteHyper`, `MaxTropHyper` | Instantiated on `HahnSeries ℝ ℂ` with surjective real valuation | `GENERALIZES` |
| Sec. 2.4 Exs. 2.33, 2.34 (`main.tex`:425, 430) | `not_isRelAlgClosed_signOfReal`, `ofAngle_mem_variety_phase_quadratic`, `not_isRelAlgClosed_phaseOfComplex` | Canonical homomorphisms `ℝ → SignHyper` and `ℂ → PhaseHyper` | Neither map is RAC; every `θ ∈ (π/2, 3π/2)` gives a root of `ph_*(X² + X + 1)` | `SignHyper.ofLinearOrderedField`, `PhaseHyper.ofComplex`, `PhaseHyper.ofAngle` | Verified on `X² - X + 1 ∈ ℝ[X]` and `X² + X + 1 ∈ ℂ[X]` | `FAITHFUL` |
| Sec. 2.5 Prop. 2.35 (`main.tex`:438) | `mem_variety_tropComplex_of_max_Icc`, `mem_variety_tropComplex_iff_of_max_Icc` | `p.natDegree ≤ n`, nonempty `J ⊆ Icc 1 n` attaining max modulus `R` strictly above `Icc 1 n \ J` | `a ∈ p.variety ↔ -p.coeff 0 ∈ haddFinset J (fun j ↦ p.coeff j * a ^ j)` | `TropComplex`, `AddCanonicalHypergroup.haddFinset`, `HyperPoly.variety` | Matches proof equivalence and forward implication | `FAITHFUL` |
| Sec. 2.5 Prop. 2.36 (`main.tex`:453) | `mem_variety_maxTropHyper_iff_exists_two_max_range`, `mem_variety_maxTropHyper_iff_exists_two_max_support` | Linearly ordered abelian group `G` (generalizing `ℝ`), range `1 ≤ n` (`p.natDegree ≤ n`) or support (`p ≠ 0`, `a ≠ 0`) | `a ∈ p.variety` iff two distinct monomial terms tie for the maximum | `MaxTropHyper`, `HyperPoly.variety`, `HyperPoly.support` | Explicitly accounts for the `a = 0` single-monomial remark in `main.tex`:460 | `GENERALIZES` |
| Sec. 2.5 Lem. 2.37 (`main.tex`:464) | `norm_lt_of_eta_lt`, `norm_lt_of_mem_preimage_eta_of_lt` | `b < a` in `MaxTropHyper ℝ` with `α ∈ eta ⁻¹' {a}`, `β ∈ eta ⁻¹' {b}` | `‖β.val‖ < ‖α.val‖` | `eta`, `TropComplex`, `MaxTropHyper` | Handles `β = 0` (`eta β = 0 = -∞`) as well as nonzero complex numbers | `FAITHFUL` |
| Sec. 2.5 Thm. 2.38 (`main.tex`:471), Cor. 2.40 (`main.tex`:502) & Ex. 2.42 (`main.tex`:513) | `isRelAlgClosed_eta`, `isHyperfieldAlgClosed_tropComplex`, `example_tropComplex_quadratic_lift` | No extra hypotheses | `IsRelAlgClosed eta`, `IsHyperfieldAlgClosed TropComplex`, and lifted root on `iX² ⊞ ((-1+i√3)/2)X ⊞ -1` | `eta`, `IsRelAlgClosed`, `IsHyperfieldAlgClosed`, `TropComplex` | Covers `b = 0`, single-positive-maximizer, and multi-positive-maximizer cases | `FAITHFUL` |
| Sec. 3 Thm. 3.1 (`main.tex`:536) & $\mathbb{T}\mathbb{C} \to \mathbb{T}$ application (`main.tex`:632) | `classical_kapranov_mvPolynomial`, `classical_kapranov_laurent`, `classical_kapranov_hahnSeries_complex`, `tropComplex_kapranov` | `[Finite σ]`, `[Field K] [IsAlgClosed K]`, surjective `v : AddValuation K (WithTop ℝ)` (and unconditional for `eta` and `ℂ⟦ℝ⟧`) | `V(trop(p)) = trop(V(p))` for polynomials and Laurent polynomials on `(Kˣ)^σ`, and `V(η_*(p)) = η(V(p))` | `AddMonoidAlgebra`, `MvPolynomial.toMvHyperPoly`, `AddValuation.toMaxTropHyperHom`, `eta` | Concrete witness on `HahnSeries ℝ ℂ` lifting `(√2, √2)` on `X₀ + X₁ + 1` | `FAITHFUL` |
| Sec. 3 Lem. 3.2 (`main.tex`:544) | `image_mvVariety_subset_variety_map` | Arbitrary `[KrasnerHyperfield H₁] [KrasnerHyperfield H₂]`, `f : HyperringHom H₁ H₂`, `p : MvHyperPoly σ H₁` | `(fun x i ↦ f (x i)) '' p.variety ⊆ (p.map f).variety` | `MvHyperPoly.variety`, `MvHyperPoly.map` | Arbitrary index type `σ` without finiteness restriction | `GENERALIZES` |
| Sec. 4 Prop. 4.2 (`main.tex`:646) & Lem. 4.3 (`main.tex`:653) | `prop_b_field_rootMult_le`, `prop_b_field_rootMult_eq_of_splits_local`, `prop_b_field_rootMult_eq_of_splits`, `lemma_local_back_inclusion_of_bound`, `lemma_local_back_inclusion` | `[Field K] [KrasnerHyperfield H]`, `f : HyperringHom (DiscreteHyper K) H`, splitting `p ∈ K[X]` and local/global multiplicity bound | Fiber multiplicity inequality, equality under splitting, and `V(f_*(p)) ⊆ f(V(p))` | `Polynomial.rootMultiplicity`, `HyperPoly.rootMult`, `HyperPoly.HasMultiplicityBound` | Both local (`f_*(p)` bound) and global (`HasMultiplicityBound H`) forms proved | `FAITHFUL` |
| Sec. 4 Ex. 4.4 (`main.tex`:665) | `krasnerHyper_hasMultiplicityEquality`, `phase_to_krasner_multiplicity_counterexample` | `p = X² ⊞ X ⊞ 1` over `PhaseHyper`, `f = KrasnerHyper.ofHyperfield PhaseHyper` | `HasMultiplicityEquality KrasnerHyper`, `(p.map f).rootMult 1 = 2`, while fiber sum over `f⁻¹(1)` is `⊤` | `PhaseHyper`, `KrasnerHyper`, `HyperPoly.rootMult`, `HyperPoly.totalRootMult` | Infinite sums valued in `ℕ∞` (`⊤ ≰ 2`) | `FAITHFUL` |
| Sec. 4 Conjs. 4.6, 4.7 (`main.tex`:683, 687) | `Hyperstructure.HyperPoly.DoublyDistributiveMultiplicityBoundConjecture`, `Hyperstructure.HyperPoly.DoublyDistributiveInheritanceConjecture`, `doublyDistributive_known_instances` | Universe-polymorphic `Prop` definitions over `[KrasnerHyperfield H]` with `IsDoublyDistributive H` | Conjectures stated as `Prop` predicates; verified on `KrasnerHyper`, `DiscreteHyper K`, `MaxTropHyper G` | `CommKrasnerHyperring.IsDoublyDistributive`, `HasMultiplicityBound`, `HasInheritance` | Open conjectures never axiomatized | `FAITHFUL` |
| Sec. 4 Lem. 4.8 (`main.tex`:693), Thm. 4.10 (`main.tex`:712) & Rem. 4.11 (`main.tex`:722) | `fiber_rootMult_le_of_hasMultiplicityBound_of_hasInheritance`, `fiber_rootMult_eq_of_hasMultiplicityEquality_and_hasInheritance`, `isRelAlgClosed_of_hasMultiplicityEquality_and_hasInheritance`, `hahnSeries_toMaxTropHyperHom_rac_and_fiber_eq` | `HasMultiplicityBound H₁` (or `HasMultiplicityEquality H₁`), `HasInheritance H₁`, and `HasMultiplicityBound H₂` | Fiber multiplicity `≤` (Lemma 4.8), fiber multiplicity `=` and `IsRelAlgClosed f` (Theorem 4.10) | `HyperPoly.HasMultiplicityEquality`, `HyperPoly.HasInheritance`, `IsRelAlgClosed` | Jointly instantiated on `DiscreteHyper (HahnSeries ℝ ℂ) → MaxTropHyper ℝ` and `KrasnerHyper` | `FAITHFUL` |
| Sec. 4 Ex. 4.12 (`main.tex`:726) | `tropComplex_quadratic_three_roots`, `not_hasMultiplicityBound_tropComplex` | `p = X² ⊞ X ⊞ 1` over `TropComplex` | `-1, i, -i` are three distinct roots of degree-`2` `p`, proving `¬ HyperPoly.HasMultiplicityBound TropComplex` | `TropComplex`, `HyperPoly.variety`, `HyperPoly.HasMultiplicityBound` | Pairwise distinctness and `3 ≤ p.totalRootMult` proved explicitly | `FAITHFUL` |
