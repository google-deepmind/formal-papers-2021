# Dependent Typing through Closed Cartesian Categories (Chapter 5)

Lean 4 formalization of **Chapter 5** of Pedro Bonilla Nadal, *"Dependent Typing through Closed Cartesian Categories"* (Master's Thesis, Universidad Autónoma de Madrid, September 2021; source repository: <https://github.com/pedrobn23/Master-thesis>), which develops locally Cartesian closed categories, hyperdoctrines, syntactic LCCCs of extensional Martin-Löf type theories, and Seely's equivalence (following R. A. G. Seely, *Math. Proc. Cambridge Philos. Soc.* 95(1), 1984).

## Structure

All modules live under `Papers/bonilla_nadal_2021/` in `namespace Papers.bonilla_nadal_2021` (with Section 5.2 in `namespace Papers.bonilla_nadal_2021.Sec2`) and compile `sorry`-free using only Lean 4 `Init` (zero Mathlib imports, standard Lean axioms only).

### Section 5.2 — Locally Cartesian Closed Categories & Hyperdoctrines

- `Sec2Base.lean`: Core category theory, limits, colimits, slices, adjunctions, Cartesian closed categories, and reflective subcategories.
- `Sec2FinLim.lean`: Finite limits (`HasFiniteLimitsDef`, `FiniteLimits`, Definition 5.2.1).
- `Sec2Frobenius.lean`: Frobenius reciprocity and exponential preservation (`rightAdjoint_preservesExponentials`).
- `Sec2LCC.lean`: Locally Cartesian closed categories (`LCC`), slice finite limits, indexed categories, and self-indexing (`pullbackFunctor`, `selfIndexed`).
- `Sec2Reflective.lean`: Reflective subcategories (Proposition 5.2.1) and Freyd's theorem / Day's theorem (Theorem 5.2.2, `reflector_preserves_products_iff_exponential_ideal`).
- `Sec2SliceAdj.lean`: Slice forgetful functor `σ_b` (Corollary 5.2.2.1) and slice adjunctions `σ_b ⊣ ×_b ⊣ Π_b` (Propositions 5.2.2 and 5.2.3).
- `Sec2Main.lean`: Hyperdoctrines (`Hyperdoctrine`, Definition 5.2.5) and Theorem 5.2.1 (`lcc_iff_hyperdoctrine`).

### Sections 5.1, 5.3, and 5.4 — Martin-Löf Type Theory, `C(M)`, and Seely Equivalence

- `Basic.lean`: Extensional Martin-Löf type theories in HOAS form (`Theory`, `Theory.J`, `Theory.J_refl`, consistency witness `Theory.stdModel`, Definitions 5.1.1–5.1.3) and universal-property LCCC structures (`LCCStr`, `LCC`, `LCCFun`).
- `SyntacticLCC.lean`: Syntactic category `C(M)` (Definition 5.3.1), Cartesian/pullback/CCC structure (Propositions 5.3.1–5.3.3), strict `C(M)`-indexed category `P(M)` (Definition 5.3.2, Proposition 5.3.4), equivalence `C(M)/a ≃ P(M)(a)` (Lemmas 5.3.1–5.3.2, Proposition 5.3.5), and Theorem 5.3.3 (`Theory.lccCM`, `Theory.beck_obj`, `Theory.beck_map`).
- `Interpretation.lean`: Interpretations of extensional MLTT in LCCCs (`Interp`, Definitions 5.4.1–5.4.5, Proposition 5.4.1) and canonical interpretation into `C(M)`.
- `SeelyEquivalence.lean`: Internal language `L(C)` and Seely equivalence (`ConcreteSplitLCC`, Propositions 5.4.2–5.4.4, Theorems 5.4.1–5.4.2).

## Formalization Notes

- **Theorem 5.2.2 (Freyd's theorem):** The thesis quantifies the exponent `a` over the subcategory only, which fails for directed graphs with constant presheaves (reflector `π₀`). The formalization proves Freyd's Prop. 1.31 / Day's theorem with arbitrary `a`.
- **Corollary 5.2.2.1:** Unconditional colimit preservation of `σ_b : C/b → C` fails on discrete `{b, b'}`. The formalization states the valid hypotheses (underlying colimit exists, or `C` has binary products).
- **Theorem 5.2.1 (self-indexing):** Self-indexing by chosen pullbacks satisfies functoriality up to coherent natural isomorphism, so Theorem 5.2.1 is stated for pseudo `IndexedCategory`.
- **Proposition 5.3.3:** Fixes a minor thesis typo in `ϕ⁻¹`.
- **Theorems 5.4.1–5.4.2 (Seely equivalence):** As shown by Clairambault–Dybjer, Seely's strict equivalence requires splitting; the formalization proves the strict equivalence for `ConcreteSplitLCC`.

## Build

```bash
lake exe cache get
lake build
```
