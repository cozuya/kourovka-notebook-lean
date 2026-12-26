# Kourovka Notebook 18.35: Separation and discrimination by surjections onto the free metabelian group of rank two

**Problem.** Let $`G`$ be a relatively free group of rank $`2`$ in the variety of metabelian groups. Let $`T`$ be a metabelian group in which the centralizer of every nontrivial element is abelian. If $`T`$ admits a separating family of surjective homomorphisms $`T\to G`$ must it also admit a discriminating family of surjective homomorphisms $`T\to G`$? (Posed by A. Gaglione, D. Spellman.)

**Answer.** Let $`G`$ be the free metabelian group of rank two. We construct a countable metabelian group $`T`$ in which the centralizer of every nontrivial element is abelian, such that every nontrivial element of $`T`$ survives in some surjective homomorphism $`T\to G`$, but every surjective homomorphism $`T\to G`$ kills one of two fixed nontrivial elements. This gives a negative answer to Problem 18.35 of the Kourovka Notebook, posed by A. Gaglione and D. Spellman. The group $`T`$ is not finitely generated, and we show that the answer is positive for finitely generated groups. We also show that any finitely many nontrivial elements of our group $`T`$ survive together in some homomorphism $`T\to G`$ that is not surjective. The negative answer has been checked in Lean 4. The proofs were found by AI systems.

## What Lean checks

- **Result of the check:** Passed, Lean-checked; statement review: Proves more than asked. This is the wording on the page of [ColdHarvest run 112](https://coldharvest.io/run/112), from the check of 2026-12-23.
- **Main theorem:** `Kourovka1835.counterexample` in [Kourovka1835.lean](Kourovka1835.lean). [Verification.lean](Verification.lean) states it again.
- **Versions:** Lean 4.35.0 and Mathlib commit `56a00585`.

From the paper (theorem and section numbers are those of the paper):

Theorem 1 has been checked in Lean 4 (version 4.35.0) with Mathlib (commit `56a00585`). The formal statement says that there are a group $`T`$ and two different nontrivial elements $`b_0,b_1\in T`$ with the following properties. The group $`T`$ is countable, metabelian and not finitely generated, and any two elements of $`T`$ that commute with the same nontrivial element commute with each other. For every group $`G`$ that is free of rank two in the variety of metabelian groups, which is expressed by the universal property, every nontrivial element of $`T`$ survives in some surjective homomorphism $`T\to G`$, every surjective homomorphism $`T\to G`$ kills $`b_0`$ or $`b_1`$, and no set of surjective homomorphisms $`T\to G`$ is discriminating. There are no other hypotheses. The proof uses no axioms besides `propext`, `Classical.choice` and `Quot.sound`. Theorems 2 and 3 have not been formalized. The files are available at <https://coldharvest.io/run/112>.

To check it yourself, run these commands in this folder:

```sh
lake exe cache get
lake build
```

## Earlier work

The closest earlier work that we know of is that of Gaglione, Lipschutz and Spellman [[1; 2; 3]](#references), discussed in the introduction. Theorem 2 is also related to the work of Chapuis [[4]](#references); see Remark 14. We know [[1]](#references) only from its abstract and from the account in [[3]](#references), [[2]](#references) only from its abstract, [[5]](#references) only from its title and from [[6]](#references), and [[7]](#references) only from a review and from [[3]](#references). We found no earlier answer to Problem 18.35 in searches through December 24, 2026, but those searches were not exhaustive. The edition of the Kourovka Notebook dated December 14, 2026 lists the problem without a solution. We would be glad to hear of any work that we missed.

## Sources

- **Paper:** *Separation and discrimination by surjections onto the free metabelian group of rank two*, in the collection [Proposed answers to problems from the Kourovka Notebook](https://doi.org/10.5281/zenodo.25610631).
- **Run:** <https://coldharvest.io/run/112>, with the written proof and the full record of the work.
- **Problem:** [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 18.35.

## Who did what

AI systems found the mathematics and wrote the Lean proof. Chris Ozols built ColdHarvest and directed the work. To our knowledge, no human expert has checked the mathematics.

## References

1. A. M. Gaglione, S. Lipschutz and D. Spellman, *Discrimination and separation in the metabelian variety*, in: Computational and Combinatorial Group Theory and Cryptography, Contemp. Math. **582**, Amer. Math. Soc., Providence, RI, 2012, pp. 129–142. [doi:10.1090/conm/582/11555](https://doi.org/10.1090/conm/582/11555).
2. A. M. Gaglione, S. Lipschutz and D. Spellman, *Baumslag's big powers in metabelian groups*, J. Group Theory **16** (2013), no. 3, 445–460. [doi:10.1515/jgt-2012-0039](https://doi.org/10.1515/jgt-2012-0039).
3. A. M. Gaglione, S. Lipschutz and D. Spellman, “The relatively free groups $`F(N_c\wedge A^2)`$ satisfy noncentral commutative transitivity”, Algebra **2014** (2014), Article ID 379030, 12 pp. [doi:10.1155/2014/379030](https://doi.org/10.1155/2014/379030).
4. O. Chapuis, “$`\forall`$-free metabelian groups”, J. Symbolic Logic **62** (1997), no. 1, 159–174. [doi:10.2307/2275737](https://doi.org/10.2307/2275737).
5. A. M. Gaglione, S. Lipschutz and D. Spellman, *An application of elementary real analysis to a metabelian group admitting integral polynomial exponents*, Groups Complex. Cryptol. **7** (2015), no. 1, 59–68. [doi:10.1515/gcc-2015-0004](https://doi.org/10.1515/gcc-2015-0004).
6. D. Spellman, *A metabelian group admitting integral polynomial exponents*, slides, Groups St Andrews 2013. <https://mathshistory.st-andrews.ac.uk/Groups/2013/slides/spellman.pdf>.
7. V. Remeslennikov and R. Stöhr, *On the quasivariety generated by a non-cyclic free metabelian group*, Algebra Colloq. **11** (2004), no. 2, 191–214.
