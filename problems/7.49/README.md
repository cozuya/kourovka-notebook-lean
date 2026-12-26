# Kourovka Notebook 7.49: A finitely generated group with an infinite minimal normal elementary abelian subgroup of subexponential growth

**Problem.** Let $`G`$ be a finitely generated group, and $`N`$ a minimal normal subgroup of $`G`$ which is an elementary abelian $`p`$-group. Is it true that either $`N`$ is finite or the growth function for the elements of $`N`$ with respect to a finite generating set of $`G`$ is bounded below by an exponential function?

**Answer.** No, for every prime $`p`$. The example is $`G=F^{(X)}\rtimes\Gamma`$ with $`N=V^{(X)}`$. Here $`\Gamma`$ is the first Grigorchuk group, $`X`$ is the orbit of a ray, $`V`$ is the additive group of the field with $`p^2`$ elements, and $`F`$ is the semidirect product of $`V`$ with the multiplicative group of that field.

## What Lean checks

- **Result of the check:** Passed, Lean-checked; statement review: Proves more than asked. This is the wording on the page of [ColdHarvest run 116](https://coldharvest.io/run/116), from the check of 2026-12-24.
- **Main theorem:** `Kourovka749.counterexamples` in [Kourovka749.lean](Kourovka749.lean). [Verification.lean](Verification.lean) states it again.
- **Versions:** Lean 4.35.0 and Mathlib commit `56a00585`.

To check it yourself, run these commands in this folder:

```sh
lake exe cache get
lake build
```

## Earlier work

**Earlier public answer:** O. Khrulev [[1]](#references). Date of the earlier source: December 23, 2026.

## Sources

- **Run:** <https://coldharvest.io/run/116>, with the written proof and the full record of the work.
- **Problem:** [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 7.49.

## Who did what

AI systems found the mathematics and wrote the Lean proof. Chris Ozols built ColdHarvest and directed the work. To our knowledge, no human expert has checked the mathematics.

## References

1. O. Khrulev, *Minimal normal subgroups of subexponential relative growth: on Trofimov's problem 7.49*, 2026, <https://zenodo.org/records/25557992>.
