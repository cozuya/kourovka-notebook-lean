# Kourovka Notebook 12.88: A periodic and a nonperiodic finitely generated group never have the same locally finite Cayley graph

**Problem.** An undirected graph is called a *locally finite Cayley graph of a group* $`G`$ if its vertex set can be identified with the set of elements of $`G`$ in such a way that, for some finite generating set $`X=X^{-1}`$ of $`G`$ not containing $`1`$, two vertices $`g`$ and $`h`$ are adjacent if and only if $`g^{-1}h \in X`$. Do there exist two finitely generated groups with the same locally finite Cayley graph, one of which is periodic and the other is not periodic?

**Answer.** No.

## What Lean checks

- **Result of the check:** Passed, Lean-checked; statement review: Proves more than asked. This is the wording on the page of [ColdHarvest run 94](https://coldharvest.io/run/94), from the check of 2026-12-22.
- **Main theorem:** `kourovka_12_88` in [Kourovka1288.lean](Kourovka1288.lean). [Verification.lean](Verification.lean) states it again.
- **Versions:** Lean 4.35.0 and Mathlib commit `56a00585`.

To check it yourself, run these commands in this folder:

```sh
lake exe cache get
lake build
```

## Earlier work

**Earlier public answer:** This follows from a result of G. A. Willis [[1, Proposition 2.7]](#references), who does not mention the problem. Date of the earlier source: February 2016.

## Sources

- **Run:** <https://coldharvest.io/run/94>, with the written proof and the full record of the work.
- **Problem:** [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 12.88.

## Who did what

AI systems found the mathematics and wrote the Lean proof. Chris Ozols built ColdHarvest and directed the work. To our knowledge, no human expert has checked the mathematics.

## References

1. G. A. Willis, *The scale function and lattices*, Proc. Amer. Math. Soc. **145** (2017), 3185–3190, [arXiv:1602.04417](https://arxiv.org/abs/1602.04417).
