# Kourovka Notebook 7.45: A finitely presented group with the quasi-identities of all finite groups

**Problem.** Does the $`Q`$-theory of the class of all finite groups (in the sense of 2.40) coincide with the $`Q`$-theory of a single finitely presented group? (Posed by D. M. Smirnov.)

**Answer.** We construct a finitely presented residually finite group containing a copy of every finite group. Its quasi-identities are exactly those valid in all finite groups. This gives an affirmative answer to Problem 7.45 of the Kourovka Notebook, posed by D. M. Smirnov. The answer has been checked in Lean 4. The proofs were found by AI systems.

## What Lean checks

- **Result of the check:** Passed, Lean-checked; statement review: Proves more than asked. This is the wording on the page of [ColdHarvest run 170](https://coldharvest.io/run/170), from the check of 2026-12-24.
- **Main theorem:** `Kourovka745.kourovka_7_45` in [Kourovka/Problem745.lean](Kourovka/Problem745.lean). [Verification.lean](Verification.lean) states it again.
- **Versions:** Lean 4.35.0 and Mathlib commit `56a00585`.

From the paper (theorem and section numbers are those of the paper):

Theorem 1 and the answer to Problem 7.45 have been checked in Lean 4 (version 4.35.0) with Mathlib (commit `56a00585`). The formal statement has no hypotheses. It specifies the group $`G`$ of Section 2 with its actions. It asserts that $`G`$ is finitely presented and residually finite, that every finite group embeds in $`G`$, and that a quasi-identity is valid in $`G`$ if and only if it is valid in all finite groups. The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

The formal proof follows the same plan but differs in several steps. It does not assume the cited results on matrix rings and $`K_2`$. Instead it proves by elimination on matrices over finite fields of characteristic two that the Steinberg relations suffice. It proves residual finiteness by mapping $`R`$ to finite fields. It proves finite presentability by a criterion that does not produce explicit relations. Thus the presentations in Lemma 5 and Proposition 6 have not been formalized, and neither has the explicit matrix factor in Lemma 3. The files are available at <https://coldharvest.io/run/170>.

To check it yourself, run these commands in this folder:

```sh
lake exe cache get
lake build
```

## Earlier work

B. H. Neumann's construction gives the finitely generated version, as explained in the introduction. We use the account in Levit and Lubotzky [[1]](#references). Baumslag and Miller [[2, Theorem C]](#references) proved that none of the infinite groups in that family is finitely presented. We found no earlier answer to Problem 7.45 in searches through December 24, 2026, but those searches were not exhaustive. The edition of the Kourovka Notebook dated December 14, 2026 lists the problem without a solution. We would be glad to hear of any work that we missed.

## Sources

- **Paper:** *A finitely presented group with the quasi-identities of all finite groups*, in the collection [Proposed answers to problems from the Kourovka Notebook](https://doi.org/10.5281/zenodo.25610631).
- **Run:** <https://coldharvest.io/run/170>, with the written proof and the full record of the work.
- **Problem:** [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 7.45.

## Who did what

AI systems found the mathematics and wrote the Lean proof. Chris Ozols built ColdHarvest and directed the work. To our knowledge, no human expert has checked the mathematics.

## References

1. A. Levit and A. Lubotzky, *Uncountably many permutation stable groups*, Israel J. Math. **251** (2022), no. 2, 657–678. [doi:10.1007/s11856-022-2425-0](https://doi.org/10.1007/s11856-022-2425-0).
2. G. Baumslag and C. F. Miller III, *Reflections on some groups of B. H. Neumann*, J. Group Theory **12** (2009), no. 5, 771–781. [doi:10.1515/JGT.2009.011](https://doi.org/10.1515/JGT.2009.011).
