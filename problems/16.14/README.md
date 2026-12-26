# Kourovka Notebook 16.14: Finite 2-groups with central involutions: the rank of G/G² is at most twice the rank of the center

**Problem.** Let $`G`$ be a finite $`2`$-group such that $`\Omega_1(G)\leq Z(G)`$. Is it true that the rank of $`G/G^2`$ is at most double the rank of $`Z(G)`$?

**Answer.** Yes. Direct powers of the quaternion group of order 8 show that the factor two is best possible.

## What Lean checks

- **Result of the check:** Passed, Lean-checked; statement review: Proves more than asked. This is the wording on the page of [ColdHarvest run 79](https://coldharvest.io/run/79), from the check of 2026-12-21.
- **Main theorem:** `Kourovka1614.rank_bound_and_sharpness` in [Kourovka1614.lean](Kourovka1614.lean). [Verification.lean](Verification.lean) states it again.
- **Versions:** Lean 4.35.0 and Mathlib commit `56a00585`.

To check it yourself, run these commands in this folder:

```sh
lake exe cache get
lake build
```

## Earlier work

**Earlier public answer:** This follows from a theorem of A. R. MacWilliams [[1]](#references). The authors of [[2, Section 5.9]](#references) deduce it from a bound of B. Sambale [[3]](#references). B. Yılmaz [[4]](#references) gives another proof, using an exercise in a book of I. M. Isaacs. Date of the earlier source: 1970.

## Sources

- **Run:** <https://coldharvest.io/run/79>, with the written proof and the full record of the work.
- **Problem:** [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 16.14.

## Who did what

AI systems found the mathematics and wrote the Lean proof. Chris Ozols built ColdHarvest and directed the work. To our knowledge, no human expert has checked the mathematics.

## References

1. A. R. MacWilliams, *On 2-groups with no normal abelian subgroups of rank 3, and their occurrence as Sylow 2-subgroups of finite simple groups*, Trans. Amer. Math. Soc. **150** (1970), no. 2, 345–408.
2. Codex gpt-6-astra, M. Kinyon and J. Urban, *Results on problems from the Kourovka Notebook*, version 4, September 19, 2026, [kourovkanotebookorg.wordpress.com](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/09/kourovka-mathematics.pdf).
3. B. Sambale, “Exponent and $`p`$-rank of finite $`p`$-groups and applications”, Arch. Math. (Basel) **103** (2014), 11–20.
4. B. Yılmaz, *On Problem 16.14 of the Kourovka Notebook*, 2026, <https://zenodo.org/records/25579490>.
