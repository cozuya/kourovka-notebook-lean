# Kourovka Notebook 10.2: Mixed varieties of groups and Weak Vopěnka's Principle

**Problem.** A *mixed identity* of a group $`G`$ is, by definition, an identity of an algebraic system obtained from $`G`$ by supplementing its signature by some set of 0-ary operations. One can develop a theory of mixed varieties of groups on the basis of this notion (see, for example, V. S. Anashin, *Math. USSR Sbornik*, **57** (1987), 171–182). Construct an example of a class of groups which is not a mixed variety, but which is closed under taking factor-groups, Cartesian products, and those subgroups of Cartesian powers that contain the diagonal subgroup. (Posed by V. S. Anashin.)

**Answer.** In Problem 10.2 of the Kourovka Notebook, V. S. Anashin asks for a class of groups which is not a mixed variety but is closed under quotients, Cartesian products and passage to subgroups of Cartesian powers containing the diagonal. We prove that such a class exists if and only if Weak Vopěnka's Principle fails. Assuming the consistency of a supercompact cardinal, there are models of ZFC giving opposite answers even for classes definable with set parameters. The equivalence with failure of Semi-Weak Vopěnka's Principle has been checked in Lean 4 assuming Przeździecki's functor theorem. The proofs were found by AI systems.

## What Lean checks

- **Result of the check:** Passed, Lean-checked (conditional); statement review: Weaker than asked: it rests on published theorems the review confirmed. This is the wording on the page of [ColdHarvest run 26](https://coldharvest.io/run/26), from the check of 2026-12-23.
- **Main theorem:** `Kourovka102.existence_iff_descending_graphs` in [Kourovka102.lean](Kourovka102.lean). [Verification.lean](Verification.lean) states it again.
- **Versions:** Lean 4.35.0 and Mathlib commit `56a00585`.

From the paper (theorem and section numbers are those of the paper):

Theorem 1 has been checked conditionally in Lean 4 (version 4.35.0) with Mathlib (commit `56a00585`). The proof uses no axioms besides `propext`, `Classical.choice` and `Quot.sound`. The formal statement assumes the existence of a functor from graphs to abelian groups preserving identities and composition for which the map (2) is bijective for every pair of graphs. This is Przeździecki's theorem [[1, Theorem 3.14]](#references), assumed without proof.

At each universe $`u`$, the formal statement says that the existence assertion of Problem 10.2 is equivalent to failure of Semi-Weak Vopěnka's Principle, expressed by an `Ordinal.{u\`}-indexed family of directed graphs with a homomorphism backwards and none forwards for each strict pair of indices. Groups, graphs, product index sets and coefficient alphabets are small in $`u`$. Classes need not be small. Closure under surjective images includes isomorphism invariance. Products include the empty product, and subgroups of powers must contain every diagonal element. In a mixed variety one assignment of all coefficients per group must work for all words and all variable assignments. Countably many variable names suffice because words are finite. The check does not cover Wilson's equivalence of SWVP with WVP or Theorem 2. The files are available at <https://coldharvest.io/run/26>.

To check it yourself, run these commands in this folder:

```sh
lake exe cache get
lake build
```

## Earlier work

Apart from the direction discussed in the introduction, we found no earlier answer to Problem 10.2 in searches through December 24, 2026, but those searches were not exhaustive. The edition of the Kourovka Notebook dated December 14, 2026 lists the problem without a solution. We would be glad to hear of any work that we missed.

## Sources

- **Paper:** *Mixed varieties of groups and Weak Vopěnka's Principle*, in the collection [Proposed answers to problems from the Kourovka Notebook](https://doi.org/10.5281/zenodo.25610631).
- **Run:** <https://coldharvest.io/run/26>, with the written proof and the full record of the work.
- **Problem:** [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 10.2.

## Who did what

AI systems found the mathematics and wrote the Lean proof. Chris Ozols built ColdHarvest and directed the work. To our knowledge, no human expert has checked the mathematics.

## References

1. A. J. Przeździecki, *An almost full embedding of the category of graphs into the category of abelian groups*, Adv. Math. **257** (2014), 527–545. [doi:10.1016/j.aim.2014.02.027](https://doi.org/10.1016/j.aim.2014.02.027). [arXiv:1104.5689v2](https://arxiv.org/abs/1104.5689v2).
