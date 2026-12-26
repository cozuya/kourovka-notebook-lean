# Kourovka Notebook 20.103: Torsion in partially commutative soluble groups

**Problem.** Let $`G_\Gamma`$ be a partially commutative soluble group of derived length $`n\ge3`$ with defining graph $`\Gamma`$ (the definition is similar to the case of $`n=2`$, see 17.104). Is $`G_\Gamma`$ a torsion-free group? (Posed by E. I. Timoshenko.)

**Answer.** For a finite graph $`\Gamma`$, let $`A_\Gamma`$ be the right-angled Artin group with defining graph $`\Gamma`$. The quotient of $`A_\Gamma`$ by the $`n`$th term of its derived series is the partially commutative group with defining graph $`\Gamma`$ in the variety of soluble groups of derived length at most $`n`$. We show that for every $`n\ge3`$ there is a finite graph for which this quotient has derived length exactly $`n`$ and contains an element of order two. This answers Problem 20.103 of the Kourovka Notebook, posed by E. I. Timoshenko, in the negative. For $`n=3`$ our graph has 19 vertices, and this case has been checked in Lean 4. The proof was found by AI systems.

## What Lean checks

- **Result of the check:** Passed, Lean-checked; statement review: Proves more than asked. This is the wording on the page of [ColdHarvest run 85](https://coldharvest.io/run/85), from the check of 2026-12-20.
- **Main theorem:** `Kourovka20103.counterexample` in [Kourovka20103.lean](Kourovka20103.lean). [Verification.lean](Verification.lean) states it again.
- **Versions:** Lean 4.35.0 and Mathlib commit `56a00585`.

From the paper (theorem and section numbers are those of the paper):

Theorem 1 has been checked in Lean 4 (version 4.35.0) with Mathlib (commit `56a00585`). The formal statement concerns the explicit graph $`\Gamma`$ on $`19`$ vertices, the group $`A`$ presented by the commutation relations of $`\Gamma`$, and $`G=A/A”'`$. It asserts that two distinct generators commute in $`G`$ if and only if they are adjacent in $`\Gamma`$, that $`G”'=1`$, and that there is an element of $`A”`$ whose image in $`G`$ has order exactly two. The statement has no hypotheses. The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. It follows the same strategy as the proof given here but differs from it in several steps. For example, it uses characters of $`A”`$ instead of the Mayer–Vietoris sequence, and groups of $`{\mathbb F}_2`$-valued functions instead of the ring $`T`$. Theorem 2 for $`n\ge4`$, Section 6 and the remarks in the introduction have not been formalized. The files are available at <https://coldharvest.io/run/85>.

To check it yourself, run these commands in this folder:

```sh
lake exe cache get
lake build
```

## Earlier work

The closest earlier work that we know of is the work of Timoshenko and coauthors on partially commutative metabelian groups, surveyed in [[1]](#references), and the note of Henriksson [[2]](#references) on Problem 19.95, which was also produced with AI. We found no earlier answer to Problem 20.103 in searches through December 24, 2026, but those searches were not exhaustive. The edition of the Kourovka Notebook dated December 14, 2026 lists the problem without a solution. We would be glad to hear of any work that we missed.

## Sources

- **Paper:** *Torsion in partially commutative soluble groups*, in the collection [Proposed answers to problems from the Kourovka Notebook](https://doi.org/10.5281/zenodo.25610631).
- **Run:** <https://coldharvest.io/run/85>, with the written proof and the full record of the work.
- **Problem:** [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 20.103.

## Who did what

AI systems found the mathematics and wrote the Lean proof. Chris Ozols built ColdHarvest and directed the work. To our knowledge, no human expert has checked the mathematics.

## References

1. E. N. Poroshenko and E. I. Timoshenko, *Partially commutative groups and Lie algebras*, Sib. \`Elektron. Mat. Izv. **18** (2021), no. 1, 668–693. [arXiv:2011.10995](https://arxiv.org/abs/2011.10995).
2. A. Henriksson, *Vertex centralizers in partially commutative soluble groups: a counterexample to Kourovka Problem 19.95*, preprint, December 5, 2026, [doi:10.5281/zenodo.24876687](https://doi.org/10.5281/zenodo.24876687).
