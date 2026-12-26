# Kourovka Notebook 20.26: Finite p-groups with few automorphisms, compared with powers of the Euler function

**Problem.** Let $`\phi`$ be the Euler totient function. Does there exist a constant $`a > 0`$ such that $`|\mathrm{Aut}(G)| \geq \phi (|G|)^a`$

 a) for every finite group $`G`$?

 b) for every finite nilpotent group $`G`$?

 If such a constant $`a`$ exists, then $`a\le \frac{40}{41}`$ (J. González-Sánchez, A. Jaikin-Zapirain, *Forum Math. Sigma*, **3**, Article ID e7, 11 p., electronic only (2015)). Also cf. Archive 12.77.

**Answer.** (a) No. (b) No. For every $`a>0`$ there is a finite $`p`$-group $`G`$ with $`|\mathrm{Aut}(G)|<\phi(|G|)^a`$.

## What Lean checks

- **Result of the check:** Passed, Lean-checked; statement review: Proves more than asked. This is the wording on the page of [ColdHarvest run 111](https://coldharvest.io/run/111), from the check of 2026-12-24.
- **Main theorem:** `kourovka_20_26` in [Kourovka2026.lean](Kourovka2026.lean). [Verification.lean](Verification.lean) states it again.
- **Versions:** Lean 4.35.0 and Mathlib commit `56a00585`.

To check it yourself, run these commands in this folder:

```sh
lake exe cache get
lake build
```

## Earlier work

**Earlier public answer:** Announced by Y. Gan, B. Omirov and J. Ruan [[1, Theorem 1.3]](#references), who give a construction and defer the completion of the proof to a paper in preparation. See also D. Tuzzolo [[2]](#references), whose title suggests the same answer. We have not been able to read it. Date of the earlier source: November 12, 2026.

## Sources

- **Run:** <https://coldharvest.io/run/111>, with the written proof and the full record of the work.
- **Problem:** [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 20.26.

## Who did what

AI systems found the mathematics and wrote the Lean proof. Chris Ozols built ColdHarvest and directed the work. To our knowledge, no human expert has checked the mathematics.

## References

1. Y. Gan, B. Omirov and J. Ruan, “Lie algebras with only inner derivations and applications to finite $`p`$-groups”, [arXiv:2605.04602v2](https://arxiv.org/abs/2605.04602v2), 2026.
2. D. Tuzzolo, “Finite $`p`$-groups with arbitrarily few automorphisms”, J. Algebra **717** (2027), 94–111, [doi:10.1016/j.jalgebra.2026.12.003](https://doi.org/10.1016/j.jalgebra.2026.12.003).
