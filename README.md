# Mazur's theorem and the axiom of choice in Lean 4

Mazur's theorem (S. Mazur, [Studia Math. 2 (1930), 7–9](https://eudml.org/doc/217259)) says that the closed convex
hull of a compact subset of a Banach space is compact. This project contains a machine-checked proof that, without the
axiom of choice, the following are equivalent:

1. Mazur's theorem holds in every real Banach space.
2. Every sequence of nonempty compact metric spaces has a choice function.
3. Every compact metric space is separable.

Compact means that every open cover has a finite subcover.

**Status.** The proofs were written by an AI system (Claude). Lean checks that they are correct; no human expert has
refereed the work or confirmed that the formal statements express the theorem as intended.

The equivalence of (2) and (3) is known: it is Theorem 8 of K. Keremedis and E. Tachtsis, *Countable sums and products of
metrizable spaces in ZF*, Math. Log. Q. 51 (2005), 95–103, as quoted in Theorem 2.3 of
[arXiv:2008.01233](https://arxiv.org/abs/2008.01233). We did not find the equivalence with (1) in a literature search made
in December 2026. Of the 2005 paper only the abstract and the zbMATH review were available to us, not the full text.

## The statement

[`Challenge.lean`](Challenge.lean) contains all definitions and the statement. It imports nothing, not even Mathlib, so
it is the only file one has to read to judge what is proved.

```lean
theorem MazurZF.mazur_iff_choice_iff_separable
    (em : ∀ p : Prop, p ∨ ¬ p)
    (the : ∀ α : Type u, (∃ a : α, ∀ b : α, b = a) → α)
    (R : Type) [RealField R] :
    (MazurTheorem.{u} R ↔ CompactChoice.{u} R) ∧ (CompactChoice.{u} R ↔ CompactSeparable.{u} R)
```

* **No choice.** With Lean's axiom `Classical.choice` each of the three statements is provable, and the equivalence
  would say nothing. The proof therefore depends only on the axioms `propext` and `Quot.sound`, and `comparator.json`
  permits no others.
* **What replaces it.** Excluded middle (`em`) and definite description (`the`: a type with exactly one element gives
  that element) are explicit hypotheses. In Lean they are normally derived from `Classical.choice`; in ZF both hold.
* **Real numbers.** `R` is an arbitrary Dedekind complete ordered field. Up to isomorphism, ℝ is the only one.

The theorem is proved in Lean's type theory without choice, which plays the role of ZF here. The translation to a
first-order derivation from the axioms of ZF is not formalized.

[`Sanity.lean`](Sanity.lean) proves that the definitions agree with those of Mathlib: Mathlib's ℝ, metric spaces and Banach
spaces are instances of ours, and open, closed, compact and separable, as well as the closed convex hull, mean the same.
This file uses the axiom of choice, as Mathlib does, and the theorem does not depend on it.

## Proofs

* (1) ⇒ (2), `MazurZF/MazurToChoice.lean`. For $x\in K_n$ let $j_n(x)=\min(d_n(\cdot,x),1)$ on $K_n$, extended by zero to
  $\bigsqcup_m K_m$. The set $\lbrace 0\rbrace\cup\bigcup_n 2^{-n}j_n(K_n)$ is compact in $\ell^\infty(\bigsqcup_m K_m)$. By
  compactness, its closed convex hull contains a point whose restriction to each $K_n$ is a positive multiple of some
  $j_n(x_n)$. This function has exactly one zero in $K_n$, namely $x_n$.
* (2) ⇒ (3), `MazurZF/ChoiceToSeparable.lean`. The $2^{-n}$-nets of minimal length form a nonempty compact metric space, and
  one chooses a net for every $n$.
* (3) ⇒ (1), `MazurZF/SeparableToMazur.lean`. The hull is complete and totally bounded, and the iterated midpoints of a
  countable dense subset of the compact set are dense in it. They are coded by natural numbers, so the usual
  compactness proof can take least codes instead of making choices.

`MazurZF/Order.lean` and `MazurZF/Topology.lean` contain the arithmetic and the topology, developed without choice. Mathlib
is used only for the tactics `ring`, `module` and `abel`.

## Building

Lean and Mathlib `v4.36.0`.

```bash
lake exe cache get
```

```bash
lake build MazurZF Challenge Solution Sanity
```

## Verification with Comparator

Comparator checks that `Solution.lean` proves the statement of `Challenge.lean` with the same definitions, that the proof
uses no axioms other than `propext` and `Quot.sound`, and that it is accepted by Lean's kernel and by the independent
checkers NanoDa and con-ron. The workflow `.github/workflows/verify.yml` runs this in Comparator's Linux sandbox on every
push. On Linux with `bwrap` installed:

```bash
./scripts/verify-comparator.sh
```

On other systems the same comparison can be run without the sandbox:

```bash
./scripts/verify-comparator.sh --preliminary
```

The project uses Lean 4.36.0 on purpose. In 4.37.0-rc2 the core function `Nat.land`, which Comparator always exports, depends
on `Classical.choice`, so NanoDa rejects every export whose permitted axioms exclude it.

## License

Apache License 2.0, see `LICENSE`.
