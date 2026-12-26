# Kourovka Notebook 21.107: A countable group with a partition into countably many dense subsets and no expansive sequence

**Problem.** A sequence $`\lbrace F_n\rbrace`$ of pairwise disjoint finite subsets of a topological group is called *expansive* if for every open subset $`U`$ there is a number $`m`$ such that $`F_n\cap U\ne \varnothing`$ for all $`n>m`$. Suppose that a countable group $`G`$ can be partitioned into countably many dense subsets. Is it true that in $`G`$ there exists an expansive sequence? Cf. 15.80.

**Answer.** No, if expansiveness is tested on nonempty open sets.

## What Lean checks

- **Result of the check:** Passed, Lean-checked; statement review: Proves more than asked. This is the wording on the page of [ColdHarvest run 109](https://coldharvest.io/run/109), from the check of 2026-12-24.
- **Main theorem:** `kourovka_21_107` in [Kourovka/Problem21107.lean](Kourovka/Problem21107.lean). [Verification.lean](Verification.lean) states it again.
- **Versions:** Lean 4.35.0 and Mathlib commit `56a00585`.

To check it yourself, run these commands in this folder:

```sh
lake exe cache get
lake build
```

## Earlier work

**Earlier public answer:** Codex gpt-6-astra, M. Kinyon and J. Urban [[1, Section 3.44]](#references). Date of the earlier source: September 19, 2026.

## Sources

- **Run:** <https://coldharvest.io/run/109>, with the written proof and the full record of the work.
- **Problem:** [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 21.107.

## Who did what

AI systems found the mathematics and wrote the Lean proof. Chris Ozols built ColdHarvest and directed the work. To our knowledge, no human expert has checked the mathematics.

## References

1. Codex gpt-6-astra, M. Kinyon and J. Urban, *Results on problems from the Kourovka Notebook*, version 4, September 19, 2026, [kourovkanotebookorg.wordpress.com](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/09/kourovka-mathematics.pdf).
