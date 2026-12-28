# Metalean

Metalean is a verified typechecker for Lean.

We formalise the type theory of Lean within Lean itself, and prove decidability
of type checking and definitional equality, and consistency relative to a
sequence of inaccessible cardinals. We also implement four checkers for
Lean exports.

[Documentation](https://intgrah.github.io/metalean/) · [Lean API](https://intgrah.github.io/metalean/docs/)

## Type theory

The [declarative theory](Metalean/Typing/Defs.lean) follows the
[kernel changes in Lean 4.38](https://github.com/leanprover/lean4/issues/14977).
It includes universe polymorphism, dependent products,
an impredicative proof-irrelevant `Prop`, quotients, and indexed, mutual
and nested inductive types [[Lamiaux et al. 2026](#ref-pldi-2026)].
Definitional equality is transitive and includes η for functions and structures.

[Universe level comparison](Metalean/Level/Decide.lean) uses a complete algorithm
[[Géran 2026](#ref-csl-2026)].

## Metatheory

### [Definitional inversion](Metalean/Injectivity/Inversion.lean)

A domain-theoretic model establishes injectivity and disjointness of
type formers independently of normalisation
[[Carneiro et al. 2027](#ref-carneiro-et-al-2026)]. Consequences
include uniqueness of typing up to definitional equality and
[subject reduction](Metalean/SubjectReduction.lean) for weak-head reduction.

### [Normalisation](Metalean/Normalisation/Reification.lean)

A [logical relation](Metalean/Normalisation/Reducibility.lean) establishes
normalisation for well-typed open terms [[Abel et al. 2018](#ref-popl-2018)].
Two terms of the same type are definitionally equal exactly when their
normal forms coincide. As in Felicissimo et al. [[2027](#ref-popl-2027), §4.1],
we define [weak-head reduction and normalisation](Metalean/NormalForm/Evaluation.lean)
mutually.

### [Consistency](Metalean/SetSemantics/Consistency.lean)

The set-theoretic model assumes a strictly increasing sequence of
[inaccessible cardinals](Metalean/SetTheory/Cardinal/Inaccessible.lean)
[[Carneiro 2019](#ref-carneiro-2019), §6.2].
It validates `propext`, `Quot.sound` and `Classical.choice`. Every
well-formed extension of the [initial environment](Metalean/SetSemantics/ClassicalEnv.lean)
by declarations other than axioms is consistent.

## Checkers

All four checkers take an [NDJSON export](https://github.com/leanprover/lean4export/blob/master/format_ndjson.md)
from [lean4export](https://github.com/leanprover/lean4export).
The [frontend](Metalean/Checker/Frontend/Translate.lean) η-expands partially
applied constructors and recursors and permutes constructor fields to place
recursive arguments last.

- [Slow](Metalean/Checker/Slow/Infer.lean) implements the sound and complete
  decision procedures for type inference, type checking and conversion on
  [expressions of the formal theory](Metalean/Syntax/Expr.lean)
  [[Lennon-Bertrand 2025](#ref-fscd-2025)]. It declines exports containing
  natural number, string or byte array literals.
- [Safe](Metalean/Checker/Safe/Infer.lean) supports literals and tries a
  bounded comparison of heads before computing normal forms.
- [SafeFast](Metalean/Checker/SafeFast/Conversion.lean) checks independent
  declarations in parallel. Like Safe, it falls back on normalisation when
  the preliminary comparisons are inconclusive.
- [UnsafeFast](Metalean/Checker/UnsafeFast/Infer.lean) uses a separate term
  representation and safe pointer primitives for memoisation. Its
  [acceptance theorem](Metalean/Checker/UnsafeFast/Loader.lean#L230-L249)
  states that the resulting environment represents a well-formed
  environment of the formal theory.

### Usage

Use the Lean version specified in [lean-toolchain](lean-toolchain).
All four checkers reject unsafe and partial declarations.

```sh
lake build metalean
.lake/build/bin/metalean safefast example.ndjson
```

The subcommands are `slow`, `safe`, `safefast` and `unsafefast`.
`--verbose` reports per-declaration timings. For `safefast` and
`unsafefast`, `--jobs N` sets the number of workers (default: 8).

[Exit codes](Metalean/Checker/Driver.lean): `0` accepted, `1` rejected,
`2` unsupported feature, `3` I/O or internal error.

## Related work

[Lean4Lean](https://github.com/digama0/lean4lean) implements the type checking
algorithm of the Lean kernel in Lean, with the aim of verifying that
algorithm directly [[Carneiro 2026](#ref-carneiro-2024)].

[con-leche](https://github.com/leanprover/con-leche) proves that the
declarations in an accepted export admit a set-theoretic model
[[Breitner 2026](#ref-con-leche-2026)].

[MetaRocq](https://github.com/MetaRocq/metarocq) formalises type checking
and erasure for Rocq [[Sozeau et al. 2025](#ref-jacm-2025)].
[Rocq4All](https://github.com/MetaRocq/Rocq4All)
extends this to Lean and Rocq.

## AI use

Yes

## References

- <a id="ref-popl-2018"></a>[Abel et al. 2018] Andreas Abel, Joakim Öhman and Andrea Vezzosi. [Decidability of Conversion for Type Theory in Type Theory](https://doi.org/10.1145/3158111). _POPL 2018_.
- <a id="ref-carneiro-2019"></a>[Carneiro 2019] Mario Carneiro. [The Type Theory of Lean](https://github.com/digama0/lean-type-theory/releases/tag/v1.0). Master’s thesis, Carnegie Mellon University, 2019.
- <a id="ref-jacm-2025"></a>[Sozeau et al. 2025] Matthieu Sozeau, Yannick Forster, Meven Lennon-Bertrand, Jakob Nielsen, Nicolas Tabareau and Théo Winterhalter. [Correct and Complete Type Checking and Certified Erasure for Coq, in Coq](https://doi.org/10.1145/3706056). _Journal of the ACM_ 72(1), article 8, 2025.
- <a id="ref-fscd-2025"></a>[Lennon-Bertrand 2025] Meven Lennon-Bertrand. [What Does It Take to Certify a Conversion Checker?](https://doi.org/10.4230/LIPIcs.FSCD.2025.27). _FSCD 2025_.
- <a id="ref-carneiro-2024"></a>[Carneiro 2026] Mario Carneiro. [Lean4Lean: Verifying a Typechecker for Lean, in Lean](https://doi.org/10.4230/LIPIcs.TYPES.2025.2). _TYPES 2025_, LIPIcs 384, article 2, 2026.
- <a id="ref-csl-2026"></a>[Géran 2026] Yoan Géran. [A Canonical Form for Universe Levels in Impredicative Type Theory](https://doi.org/10.4230/LIPIcs.CSL.2026.39). _CSL 2026_.
- <a id="ref-pldi-2026"></a>[Lamiaux et al. 2026] Thomas Lamiaux, Yannick Forster, Matthieu Sozeau and Nicolas Tabareau. [Nested Inductive Types: Justified and Usable Nested Inductive Types in Lean and Rocq](https://doi.org/10.1145/3808322). _PLDI 2026_.
- <a id="ref-carneiro-et-al-2026"></a>[Carneiro et al. 2027] Mario Carneiro, Thierry Coquand, Adrien Frabetti Mathieu, Meven Lennon-Bertrand, Paul-André Melliès and Stephanie Weirich. [Definitional Inversion, Without Normalisation](https://arxiv.org/abs/2607.13662v2). _POPL 2027_, to appear.
- <a id="ref-con-leche-2026"></a>[Breitner 2026] Joachim Breitner. [Model existence for accepted JSON exports and exclusion of proofs of `False`](https://github.com/leanprover/con-leche/blob/master/ConLeche/MainTheorem.lean#L44-L59).
- <a id="ref-popl-2027"></a>[Felicissimo et al. 2027] Thiago Felicissimo, Rafael Bocquet, Kenji Maillard, Nicolas Tabareau, Éric Tanter and Théo Winterhalter. [Consolidating Equality in a Proof Irrelevant Universe](https://inria.hal.science/hal-05688985v3). _POPL 2027_, to appear.
