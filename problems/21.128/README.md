# Kourovka Notebook 21.128: The Artin groups of types F₄ and H₄ are not commensurable

**Problem.** Let $`A[F_4]`$ and $`A[H_4]`$ denote the Artin groups of spherical types $`F_4`$ and $`H_4`$, respectively. Are these two groups commensurable? This is the most difficult case in the classification of Artin groups of spherical type up to commensurability. (Posed by I. Soroko.)

**Answer.** We prove that no subgroup of finite index in the Artin group of type $`H_4`$ embeds in the Artin group of type $`F_4`$. In particular, the two groups are not commensurable. This answers Problem 21.128 of the Kourovka Notebook, posed by I. Soroko. The proof uses a coloring of group elements by three colors. Such a coloring exists for type $`F_4`$, by an analysis of flats in the dual Garside structure and a small finite computation, and it does not exist for type $`H_4`$. That the two groups are not commensurable has also been proved in Lean 4. The proof was found by AI systems.

## What Lean checks

- **Result of the check:** Passed, Lean-checked; statement review: Matches the problem as stated. This is the wording on the page of [ColdHarvest run 95](https://coldharvest.io/run/95), from the check of 2026-12-24.
- **Main theorem:** `Kourovka21128.artin_F4_H4_not_commensurable` in [Kourovka21128.lean](Kourovka21128.lean). [Verification.lean](Verification.lean) states it again.
- **Versions:** Lean 4.35.0 and Mathlib commit `56a00585`.

From the paper (theorem and section numbers are those of the paper):

The second statement of Theorem 1 has been checked in Lean 4 (version 4.35.0) with Mathlib (commit `56a00585`). The formal statement defines $`A[F_4]`$ and $`A[H_4]`$ as the groups with four generators and the six relations given in the introduction. It asserts that there are no subgroups $`U\le A[F_4]`$ and $`V\le A[H_4]`$ of finite index with $`U\cong V`$. It has no hypotheses. The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`, and all finite computations that it needs are carried out inside Lean. The first statement of Theorem 1 is not stated as a theorem there, but Lemma 4, Proposition 7 and Theorem 8, from which it follows directly, are part of the formal proof.

The argument given here is the one of the formal proof, with some changes. The formal proof does not cite Bessis or the general theory of Garside groups. It constructs the dual structure of $`A[F_4]`$ from explicit tables. The proofs of Lemma 11 and Proposition 17 are organized differently. The formal proof uses a graph that is slightly different from $`\Gamma_2`$, so the version of Lemma 36(vi) stated here has not been checked in Lean, but only as described in Section 11. The remarks about the classification in the introduction have not been formalized. The files are available at <https://coldharvest.io/run/95>.

To check it yourself, run these commands in this folder:

```sh
lake exe cache get
lake build
```

## Earlier work

The closest earlier results that we know of are those of Cumplido and Paris [[1]](#references) and Soroko [[2]](#references), discussed in the introduction. We found no earlier answer to Problem 21.128 in searches through December 24, 2026, but those searches were not exhaustive. The edition of the Kourovka Notebook dated December 14, 2026 lists the problem without a solution. We would be glad to hear of any work that we missed.

## Sources

- **Paper:** “The Artin groups of types $`F_4`$ and $`H_4`$ are not commensurable”, in the collection [Proposed answers to problems from the Kourovka Notebook](https://doi.org/10.5281/zenodo.25610631).
- **Paper on its own:** <https://hexagonmath.org/2612.07384>
- **Run:** <https://coldharvest.io/run/95>, with the written proof and the full record of the work.
- **Problem:** [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 21.128.

## Who did what

AI systems found the mathematics and wrote the Lean proof. Chris Ozols built ColdHarvest and directed the work. To our knowledge, no human expert has checked the mathematics.

## References

1. M. Cumplido and L. Paris, *Commensurability in Artin groups of spherical type*, Rev. Mat. Iberoam. **38** (2022), no. 2, 503–526. [doi:10.4171/rmi/1282](https://doi.org/10.4171/rmi/1282), [arXiv:1904.09461](https://arxiv.org/abs/1904.09461).
2. I. Soroko, “Artin groups of types $`F_4`$ and $`H_4`$ are not commensurable with that of type $`D_4`$”, Topology Appl. **300** (2021), 107770. [doi:10.1016/j.topol.2021.107770](https://doi.org/10.1016/j.topol.2021.107770), [arXiv:2009.10471](https://arxiv.org/abs/2009.10471).
