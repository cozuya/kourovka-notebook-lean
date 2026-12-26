# Kourovka Notebook 12.92: The fourth coefficient of the generic minimal polynomial determines a finite group of odd order

**Problem.** For a field $`K`$ of characteristic 2, each finite group $`G=\lbrace g_1,\dots ,g_n\rbrace`$ of odd order $`n`$ is determined up to isomorphism by its group determinant (Formanek–Sibley, 1990) and even by its *reduced norm* which is defined as the last coefficient $`s_m(x)`$ of the minimal polynomial $`\varphi (\lambda ;x)=\lambda ^m - s_1(x)\lambda ^{m-1} + \cdots + (- 1)^{m}s_m(x)`$ for the generic element $`x=x_1g_1 + \cdots + x_ng_n`$ of the group ring $`KG`$ (Hoehnke, 1991). Is it possible in this theorem to replace $`s_m(x)`$ by some other coefficients $`s_i(x)`$, $`i < m`$? For notation see (G. Frobenius, *Sitzungsber. Preuss. Akad. Wiss. Berlin*, 1896, 1343–1382) and (K. W. Johnson, *Math. Proc. Cambridge Phil. Soc.*, **109** (1991), 299–311).

**Answer.** Yes, a single coefficient before the last one is enough. For groups of odd order at least five it can be the fourth coefficient $`s_4`$.

## What Lean checks

- **Result of the check:** Passed, Lean-checked; statement review: Proves more than asked. This is the wording on the page of [ColdHarvest run 53](https://coldharvest.io/run/53), from the check of 2026-12-18.
- **Main theorem:** `Kourovka1292.fourth_coefficient` in [Kourovka1292.lean](Kourovka1292.lean). [Verification.lean](Verification.lean) states it again.
- **Versions:** Lean 4.35.0 and Mathlib commit `56a00585`.

To check it yourself, run these commands in this folder:

```sh
lake exe cache get
lake build
```

## Earlier work

**Earlier public answer:** A. Henriksson [[1, Corollary 2.2]](#references) was first. Date of the earlier source: December 5, 2026.

## Sources

- **Run:** <https://coldharvest.io/run/53>, with the written proof and the full record of the work.
- **Problem:** [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 12.92.

## Who did what

AI systems found the mathematics and wrote the Lean proof. Chris Ozols built ColdHarvest and directed the work. To our knowledge, no human expert has checked the mathematics.

## References

1. A. Henriksson, *The penultimate coefficient of the generic minimal polynomial determines a group of odd order in characteristic two*, 2026, <https://zenodo.org/records/24875924>.
