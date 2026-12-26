# Kourovka Notebook 14.78: Complements in a lattice of formations between two local formations are local

**Problem.** Suppose that $`\mathfrak{H}\subseteq \mathfrak{F}_{1}\subseteq \mathfrak{M}`$ and $`\mathfrak{ H} \subseteq \mathfrak{F}_{2}\subseteq \mathfrak{M}`$ where $`\mathfrak{H}`$ and $`\mathfrak{M}`$ are local formations of finite groups and $`\mathfrak{F}_{1}`$ is a complement for $`\mathfrak{F}_{2}`$ in the lattice of all formations between $`\mathfrak{H}`$ and $`\mathfrak{M}`$. Is it true that $`\mathfrak{F}_{1}`$ and $`\mathfrak{F}_{2}`$ are local formations? This is true in the case $`\mathfrak{H}=(1)`$.

**Answer.** Yes. If the intersection and the formation join of $`\mathfrak F_1`$ and $`\mathfrak F_2`$ are local formations of finite groups, then both are local.

## What Lean checks

- **Result of the check:** Passed, Lean-checked; statement review: Proves more than asked. This is the wording on the page of [ColdHarvest run 35](https://coldharvest.io/run/35), from the check of 2026-12-17.
- **Main theorem:** `kourovka_14_78_components` in [Kourovka1478.lean](Kourovka1478.lean). [Verification.lean](Verification.lean) states it again.
- **Versions:** Lean 4.35.0 and Mathlib commit `56a00585`.

To check it yourself, run these commands in this folder:

```sh
lake exe cache get
lake build
```

## Earlier work

**Earlier public answer:** A. Henriksson [[1]](#references). Our run is dated December 1, but it became public later. Date of the earlier source: December 7, 2026.

## Sources

- **Run:** <https://coldharvest.io/run/35>, with the written proof and the full record of the work.
- **Problem:** [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 14.78.

## Who did what

AI systems found the mathematics and wrote the Lean proof. Chris Ozols built ColdHarvest and directed the work. To our knowledge, no human expert has checked the mathematics.

## References

1. A. Henriksson, *Complements of formations between two local formations are local: an answer to Kourovka Problem 14.78*, 2026, <https://zenodo.org/records/24910034>.
