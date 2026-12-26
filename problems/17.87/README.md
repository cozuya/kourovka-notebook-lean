# Kourovka Notebook 17.87: A group of intermediate growth with trivial Schur multiplier

**Problem.** Construct a group of intermediate growth with finitely generated Schur multiplier. (Posed by R. Mikhailov.)

**Answer.** We construct a finitely generated group of intermediate growth whose Schur multiplier is trivial. This answers Problem 17.87 of the Kourovka Notebook, posed by R. Mikhailov, which asks for a group of intermediate growth with finitely generated Schur multiplier. The group is the universal central extension of an explicit finitely generated perfect group built from the first Grigorchuk group. The same argument applies to every finitely generated perfect group of intermediate growth. The main theorem has been checked in Lean 4. The proof was found by AI systems.

## What Lean checks

- **Result of the check:** Passed, Lean-checked; statement review: Proves more than asked. This is the wording on the page of [ColdHarvest run 115](https://coldharvest.io/run/115), from the check of 2026-12-24.
- **Main theorem:** `Kourovka1787.solution` in [Kourovka1787.lean](Kourovka1787.lean). [Verification.lean](Verification.lean) states it again.
- **Versions:** Lean 4.35.0 and Mathlib commit `56a00585`.

From the paper (theorem and section numbers are those of the paper):

Theorem 1 has been checked in Lean 4 with Mathlib. The formal statement concerns the specific group $`E=[F,F]/[F,R]`$ of Section 3 for the group $`Q`$ of Section 2. It asserts that $`E`$ is finitely generated, that $`[E,E]=E`$, that $`E`$ has intermediate growth, and that $`H_2(E;\mathbb Z)=0`$. It has no hypotheses. In particular, the formal proof includes the growth bounds for $`\mathcal G`$ that it needs. The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. Theorem 2 in its general form and the remarks above have not been formalized. The files are available at <https://coldharvest.io/run/115>.

To check it yourself, run these commands in this folder:

```sh
lake exe cache get
lake build
```

## Earlier work

Zheng's paper [[1]](#references), discussed in the introduction, is the closest earlier work that we know of. It does not mention Problem 17.87. We found no earlier answer to the problem in searches through December 24, 2026, but those searches were not exhaustive. The edition of the Kourovka Notebook dated December 14, 2026 lists it without a solution. We would be glad to hear of any work that we missed.

## Sources

- **Paper:** *A group of intermediate growth with trivial Schur multiplier*, in the collection [Proposed answers to problems from the Kourovka Notebook](https://doi.org/10.5281/zenodo.25610631).
- **Run:** <https://coldharvest.io/run/115>, with the written proof and the full record of the work.
- **Problem:** [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 17.87.

## Who did what

AI systems found the mathematics and wrote the Lean proof. Chris Ozols built ColdHarvest and directed the work. To our knowledge, no human expert has checked the mathematics.

## References

1. T. Zheng, *On FC-central extensions of groups of intermediate growth*, [arXiv:2001.07814](https://arxiv.org/abs/2001.07814), 2020.
