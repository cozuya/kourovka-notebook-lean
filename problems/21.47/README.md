# Kourovka Notebook 21.47: A finitely presented group isomorphic to its direct product with a nontrivial group

**Problem.** (Well-known problem). Does there exist a finitely presented group $`G`$ such that $`G \cong G \times H`$ for some non-trivial group $`H`$?

 The first finitely generated example was constructed in (J. M. Tyrer Jones, *J. Austral. Math. Soc.*, **17** (1974), 174–196). A finitely presented group that surjects onto its own direct square was constructed in (G. Baumslag, C. F. Miller, III, *Bull. London Math. Soc.*, **20**, no. 3 (1988), 239–244).

**Answer.** Yes.

## What Lean checks

- **Result of the check:** Passed, Lean-checked; statement review: Matches the problem as stated. This is the wording on the page of [ColdHarvest run 73](https://coldharvest.io/run/73), from the check of 2026-12-23.
- **Main theorem:** `Kourovka2147.answer` in [Kourovka2147.lean](Kourovka2147.lean). [Verification.lean](Verification.lean) states it again.
- **Versions:** Lean 4.35.0 and Mathlib commit `56a00585`.

To check it yourself, run these commands in this folder:

```sh
lake exe cache get
lake build
```

## Earlier work

**Earlier public answer:** W. Ji and J. Yang [[1, Theorem A]](#references), who prove more. Date of the earlier source: December 14, 2026.

## Sources

- **Run:** <https://coldharvest.io/run/73>, with the written proof and the full record of the work.
- **Problem:** [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 21.47.

## Who did what

AI systems found the mathematics and wrote the Lean proof. Chris Ozols built ColdHarvest and directed the work. To our knowledge, no human expert has checked the mathematics.

## References

1. W. Ji and J. Yang, *A universal finitely presented Kazhdan group isomorphic to its direct square*, 2026, [doi:10.13140/RG.2.2.26320.14080](https://doi.org/10.13140/RG.2.2.26320.14080).
