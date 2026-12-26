# Kourovka Notebook 10.35: A finitely generated torsion-free linear group that is not residually a torsion-free linear group over the algebraic numbers

**Problem.** Is it true that every finitely generated torsion-free subgroup of $`GL_n(\mathbb{C})`$ is residually in the class of torsion-free subgroups of $`GL_n(\overline{\mathbb{Q}})`$?

**Answer.** No. There is a finitely generated torsion-free subgroup $`\Gamma`$ of $`\mathrm{GL}_8(\mathbb C)`$ with a nontrivial central element that lies in the kernel of every homomorphism from $`\Gamma`$ to $`\mathrm{GL}_d(\overline{\mathbb Q})`$ with torsion-free image, for every $`d\ge1`$.

## What Lean checks

- **Result of the check:** Passed, Lean-checked; statement review: Proves more than asked. This is the wording on the page of [ColdHarvest run 74](https://coldharvest.io/run/74), from the check of 2026-12-23.
- **Main theorem:** `Kourovka1035.answer` in [Kourovka1035.lean](Kourovka1035.lean). [Verification.lean](Verification.lean) states it again.
- **Versions:** Lean 4.35.0 and Mathlib commit `56a00585`.

To check it yourself, run these commands in this folder:

```sh
lake exe cache get
lake build
```

## Earlier work

**Earlier public answer:** O. Khrulev [[1]](#references), with a group of $`4\times4`$ matrices. The matrices in our run are $`8\times8`$. Date of the earlier source: December 15, 2026.

## Sources

- **Run:** <https://coldharvest.io/run/74>, with the written proof and the full record of the work.
- **Problem:** [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 10.35.

## Who did what

AI systems found the mathematics and wrote the Lean proof. Chris Ozols built ColdHarvest and directed the work. To our knowledge, no human expert has checked the mathematics.

## References

1. O. Khrulev, *A torsion-free linear group of degree four and a question of Noskov*, 2026, <https://zenodo.org/records/25243155>.
