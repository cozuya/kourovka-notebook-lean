# Kourovka Notebook 5.59: Locally finite groups that are products of a $`p`$-subgroup and a $`q`$-subgroup

**Problem.** Let $`G`$ be a locally finite group which is the product of a $`p`$-subgroup and a $`q`$-subgroup, where $`p`$ and $`q`$ are distinct primes. Is $`G`$ a $`\lbrace p,q\rbrace`$-group? (Posed by B. Hartley.)

**Answer.** We give a negative answer to Problem 5.59 of the Kourovka Notebook, posed by B. Hartley. For any two distinct primes $`p,q`$, every finite group embeds in a countable locally finite group $`G=AB`$ with $`A`$ a $`p`$-group and $`B`$ a $`q`$-group. In particular, $`G`$ can have an element of prime order different from $`p`$ and $`q`$. The theorem has been checked in Lean 4, with a different proof of its main step. The proofs were found by AI systems.

## What Lean checks

- **Result of the check:** Passed, Lean-checked; statement review: Proves more than asked. This is the wording on the page of [ColdHarvest run 168](https://coldharvest.io/run/168), from the check of 2026-12-24.
- **Main theorem:** `kourovka_5_59` in [Kourovka/Problem559.lean](Kourovka/Problem559.lean). [Verification.lean](Verification.lean) states it again.
- **Versions:** Lean 4.35.0 and Mathlib commit `56a00585`.

From the paper (theorem and section numbers are those of the paper):

Theorem 1 has been checked in Lean 4 (version 4.35.0) with Mathlib (commit `56a00585`). The formal statement is for all distinct primes $`p,q`$ and every finite group $`H_0`$, and it has no other hypotheses. It expresses local finiteness by saying that every finite subset of $`G`$ lies in a finite subgroup. The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

The formal proof makes the same reduction to Lemma 2 but proves that lemma in a different way. It uses neither the developability theorem nor Agol's theorem. Instead it constructs a finite set on which $`H`$ acts faithfully, together with two permutations that give the factorization of $`g`$. The construction starts from permutation actions in which the two sides of the required relation give matching local labels, and it enforces equality of the corresponding points in finitely many rounds. Each round enlarges the set by a finite factor. The proofs given in Sections 3–5 have not been formalized, and neither have the affirmative cases described in this paper. The files are available at <https://coldharvest.io/run/168>.

To check it yourself, run these commands in this folder:

```sh
lake exe cache get
lake build
```

## Earlier work

Besides the affirmative cases in Section 1, the answer is affirmative for every radical group $`G`$, that is, when $`G`$ has an ascending normal series with locally nilpotent factors. This follows from a theorem of Höfling [[1, Theorem 4.3]](#references). To apply it, let $`N`$ be a normal subgroup of $`G`$. The images of $`A`$ and $`B`$ in $`G/N`$ intersect trivially since $`p\ne q`$, so $`AN\cap BN=N`$ and $`N`$ is factorized in the sense of that theorem. This gives its condition (f). Its condition (c), for the trivial normal subgroup and the set $`\lbrace p,q\rbrace`$, says that $`AB=G`$ is a $`\lbrace p,q\rbrace`$-group. Franciosi, de Giovanni and Sysak [[2, Lemma 6]](#references) had proved this when at least one factor is hyperabelian.

We found no earlier answer to Problem 5.59 in searches through December 24, 2026, but those searches were not exhaustive. The edition of the Kourovka Notebook dated December 14, 2026 lists the problem without a solution. We would be glad to hear of any work that we missed.

## Sources

- **Paper:** “Locally finite groups that are products of a $`p`$-subgroup and a $`q`$-subgroup”, in the collection [Proposed answers to problems from the Kourovka Notebook](https://doi.org/10.5281/zenodo.25610631).
- **Run:** <https://coldharvest.io/run/168>, with the written proof and the full record of the work.
- **Problem:** [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 5.59.

## Who did what

AI systems found the mathematics and wrote the Lean proof. Chris Ozols built ColdHarvest and directed the work. To our knowledge, no human expert has checked the mathematics.

## References

1. B. Höfling, *Periodic radical products of two locally nilpotent subgroups*, Glasgow Math. J. **40** (1998), no. 2, 241–255. [doi:10.1017/S0017089500032560](https://doi.org/10.1017/S0017089500032560).
2. S. Franciosi, F. de Giovanni and Y. P. Sysak, *An extension of the Kegel–Wielandt theorem to locally finite groups*, Glasgow Math. J. **38** (1996), no. 2, 171–176. [doi:10.1017/S0017089500031402](https://doi.org/10.1017/S0017089500031402).
