# Kourovka Notebook 12.56: Counting groups by presentation length

**Problem.** Let $`\langle X\mid R\rangle`$ be a finite presentation (the words in $`R`$ are assumed cyclically reduced). Define the *length* of the presentation to be the sum of the number of generators and the lengths of the relators. Let $`F(n)`$ be the number of (isomorphism types of) groups that have a presentation of length at most $`n`$. What can one say about the function $`F(n)`$? It can be shown that $`F(n)`$ is not recursive (D. Segal) and it is at least exponential (L. Pyber). (Posed by A. Mann.)

**Answer.** Problem 12.56 of the Kourovka Notebook, posed by A. Mann, asks about the number $`F(n)`$ of isomorphism types of groups with a presentation of length at most $`n`$. We prove that $`F(n)^{1/n}\sim n/(e\log n)`$. More precisely, $`\log F(n)=n(W+1/W-3/2)+O(n^{79/80})`$, where $`We^W=n\sqrt e`$. We also note that $`F`$ is upper semicomputable and has the Turing degree of the halting problem, which follows from known theorems. The proof comes from a run by Bruce Allen. These growth and computability results have been checked in Lean 4. The proofs were found by AI systems.

## What Lean checks

- **Result of the check:** Passed, Lean-checked; statement review: Proves more than asked. This is the wording on the page of [ColdHarvest run 70](https://coldharvest.io/run/70), from the check of 2026-12-24.
- **Main theorem:** `Kourovka1256.growth_and_computability` in [Kourovka1256.lean](Kourovka1256.lean). [Verification.lean](Verification.lean) states it again.
- **Versions:** Lean 4.35.0 and Mathlib commit `56a00585`.

From the paper (theorem and section numbers are those of the paper):

Theorems 1 and 3 and the estimates of Theorem 2 have been checked in Lean 4 (version 4.35.0) with Mathlib (commit `56a00585`). The proof uses no axioms besides `propext`, `Classical.choice` and `Quot.sound`. GPT-6.3 Astra wrote the Lean proof. It takes its own route and uses neither the Adian–Rabin construction nor Whitehead's theorem nor Bass–Serre theory. Claude Opus 5.5 (Anthropic) rebuilt it from its source, checked it with the independent kernel nanoda and compared its definitions with the claims of run 70. The declaration `Kourovka1256.growth_and_computability` has no additional hypotheses. For each natural number $`n`$ it uses all ranks $`r`$ and finite sets of cyclically reduced lists of signed letters on $`r`$ generators with $`r`$ plus the sum of the list lengths at most $`n`$. It asserts that the quotient by isomorphism of the presented groups is finite, that its cardinality is positive, and that this count satisfies all the bounds and limits in Theorem 1. For $`n\ge e^{2000}`$ it asserts existence and uniqueness of $`W>1`$ satisfying the logarithmic equation, the exponential identity, existence of the maximum $`M`$, and both estimates of Theorem 2.

It also asserts noncomputability, the existence of the computable approximation in Theorem 3, and both reductions. The halting function is $`1`$ on encodings of pairs of a partial recursive program and an input on which it halts, and $`0`$ elsewhere. A reduction uses a computable procedure given the input and a finite initial segment of the oracle's values. For each input some segment must give an answer and every answer must be correct. This gives an oracle algorithm by trying successive segments. Conversely, with $`k`$ values one can simulate an oracle algorithm for $`k`$ steps, giving no answer on timeout or a query beyond the segment. A terminating computation succeeds for sufficiently large $`k`$.

The declaration omits the assertions about $`W`$ below $`e^{2000}`$, the bounds starting at $`e^{32}`$ and $`e^{40}`$, the location of the maximizing rank, Proposition 13 and the expansion (13). The intermediate lemmas of this paper are not part of the statement. The files are available at <https://coldharvest.io/run/70>.

To check it yourself, run these commands in this folder:

```sh
lake exe cache get
lake build
```

## Earlier work

The fixed-rank results of [[1; 2; 3]](#references) give the superexponential lower bound explained in the introduction. They give no uniform estimate at ranks of order $`n/\log n`$. In searches through December 24, 2026, we found no earlier source for the asymptotic formula, but those searches were not exhaustive. The edition of the Kourovka Notebook dated December 14, 2026 lists the problem without a solution. We would be glad to hear of any work that we missed.

## Sources

- **Paper:** *Counting groups by presentation length*, in the collection [Proposed answers to problems from the Kourovka Notebook](https://doi.org/10.5281/zenodo.25610631).
- **Run:** <https://coldharvest.io/run/70>, with the written proof and the full record of the work.
- **Problem:** [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 12.56.

## Who did what

AI systems found the mathematics and wrote the Lean proof. The run was carried out by Bruce Allen. Chris Ozols built ColdHarvest and directed the work. To our knowledge, no human expert has checked the mathematics.

## References

1. I. Kapovich, *Small cancellation stability and isomorphism rigidity for generic finitely presented groups*, [arXiv:2608.17238](https://arxiv.org/abs/2608.17238), 2026.
2. I. Kapovich and P. Schupp, “Delzant's $`T`$-invariant, Kolmogorov complexity and one-relator groups”, Comment. Math. Helv. **80** (2005), no. 4, 911–933. [doi:10.4171/CMH/39](https://doi.org/10.4171/CMH/39).
3. I. Kapovich, P. Schupp and V. Shpilrain, *Generic properties of Whitehead's algorithm and isomorphism rigidity of random one-relator groups*, Pacific J. Math. **223** (2006), no. 1, 113–140. [doi:10.2140/pjm.2006.223.113](https://doi.org/10.2140/pjm.2006.223.113).
