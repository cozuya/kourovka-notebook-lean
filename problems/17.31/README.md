# Kourovka Notebook 17.31: A nontrivial soluble right-orderable group has infinite abelianization

**Problem.** Can a soluble right-orderable group have finite quotient by the derived subgroup?

**Answer.** No, except for the trivial group.

## What Lean checks

- **Result of the check:** Passed, Lean-checked; statement review: Proves more than asked. This is the wording on the page of [ColdHarvest run 113](https://coldharvest.io/run/113), from the check of 2026-12-24.
- **Main theorem:** `Kourovka1731.finiteAbelianization` in [Kourovka1731.lean](Kourovka1731.lean). [Verification.lean](Verification.lean) states it again.
- **Versions:** Lean 4.35.0 and Mathlib commit `56a00585`.

To check it yourself, run these commands in this folder:

```sh
lake exe cache get
lake build
```

## Earlier work

**Earlier public answer:** V. M. Tararin for finitely generated groups (announced in 1991) and for metabelian groups (1994), as credited in the GitHub repository [[1]](#references), which has the general case with a Lean proof. Date of the earlier source: 1991–1994; December 16, 2026.

## Sources

- **Run:** <https://coldharvest.io/run/113>, with the written proof and the full record of the work.
- **Problem:** [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 17.31.

## Who did what

AI systems found the mathematics and wrote the Lean proof. Chris Ozols built ColdHarvest and directed the work. To our knowledge, no human expert has checked the mathematics.

## References

1. Sauers (SauersML), *group-approximation*, GitHub repository, 2026, <https://github.com/SauersML/group-approximation>.
