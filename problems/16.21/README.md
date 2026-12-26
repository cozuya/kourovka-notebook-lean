# Kourovka Notebook 16.21: Every noncentral matrix in SLₙ(F) is a product of n matrices similar to a given noncentral matrix

**Problem.** Given a non-central matrix $`\alpha \in SL_n(F)`$ over a field $`F`$ for $`n>2`$, is it true that every non-central matrix in $`SL_n(F)`$ is a product of $`n`$ matrices, each similar to $`\alpha`$?

**Answer.** Yes, for every field $`F`$ and every $`n>2`$.

## What Lean checks

- **Result of the check:** Passed, Lean-checked; statement review: Matches the problem as stated. This is the wording on the page of [ColdHarvest run 34](https://coldharvest.io/run/34), from the check of 2026-12-24.
- **Main theorem:** `kourovka_16_21` in [Kourovka1621.lean](Kourovka1621.lean). [Verification.lean](Verification.lean) states it again.
- **Versions:** Lean 4.35.0 and Mathlib commit `56a00585`.

To check it yourself, run these commands in this folder:

```sh
lake exe cache get
lake build
```

## Earlier work

**Earlier public answer:** A. Lev [[1]](#references) for fields with at least four elements, J. Cooke [[2, Propositions 5.3 and 5.4]](#references) for the field with two elements and, using a theorem of F. Knüppel and K. Nielsen, for the field with three elements if $`n\ne4`$, and A. Henriksson [[3]](#references) for the last case. Date of the earlier source: 1996; November 30 and December 4, 2026.

## Sources

- **Run:** <https://coldharvest.io/run/34>, with the written proof and the full record of the work.
- **Problem:** [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 16.21.

## Who did what

AI systems found the mathematics and wrote the Lean proof. Chris Ozols built ColdHarvest and directed the work. To our knowledge, no human expert has checked the mathematics.

## References

1. A. Lev, “The covering number of the group $`\mathrm{PSL}_n(F)`$”, J. Algebra **182** (1996), no. 1, 60–84.
2. J. Cooke, *Conjugation diameters and covering numbers within the general linear family over arbitrary fields. I. Special linear diameter and determinant fibres*, [arXiv:2611.41032](https://arxiv.org/abs/2611.41032), 2026.
3. A. Henriksson, “Products of $`n`$ similar matrices in $`SL_n(F)`$: the case $`SL_4(F_3)`$ and Kourovka Problem 16.21”, 2026, <https://zenodo.org/records/24847589>.
