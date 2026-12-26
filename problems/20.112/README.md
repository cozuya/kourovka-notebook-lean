# Kourovka Notebook 20.112: A nonsaturated formation defined by Sylow normalizers

**Problem.** Let $`\mathfrak{F}`$ be a hereditary saturated formation and let $`\mathrm{w}^{*}\mathfrak{F}`$ denote the class of all finite groups $`G`$ for which $`\pi(G)\subseteq\pi(\mathfrak{F})`$ and the normalizers of all Sylow subgroups of $`G`$ are $`\mathfrak{F}`$-subnormal in $`G`$. It is known that $`\mathrm{w}^{*}\mathfrak{F}`$ is a formation. Must $`\mathrm{w}^{*}\mathfrak{F}`$ be a saturated formation? (Posed by A. F. Vasil'ev, T. I. Vasil'eva.)

**Answer.** We give a negative answer to Problem 20.112 of the Kourovka Notebook, posed by A. F. Vasil'ev and T. I. Vasil'eva. Let $`\mathfrak F`$ be the hereditary saturated formation of finite groups of nilpotent length at most three. We construct a group $`G`$ of order $`11^7\cdot120`$ such that every Sylow normalizer in its Frattini quotient is $`\mathfrak F`$-subnormal in that quotient. In $`G`$ the normalizer of a Sylow $`5`$-subgroup is not $`\mathfrak F`$-subnormal. Thus $`\mathrm w^{*}\mathfrak F`$ need not be saturated. The answer has been checked in Lean 4. The proofs were found by AI systems.

## What Lean checks

- **Result of the check:** Passed, Lean-checked; statement review: Proves more than asked. This is the wording on the page of [ColdHarvest run 173](https://coldharvest.io/run/173), from the check of 2026-12-24.
- **Main theorem:** `Kourovka20112.counterexample` in [Kourovka20112.lean](Kourovka20112.lean). [Verification.lean](Verification.lean) states it again.
- **Versions:** Lean 4.35.0 and Mathlib commit `56a00585`.

From the paper (theorem and section numbers are those of the paper):

Theorem 1 has been checked in Lean 4 (version 4.35.0) with Mathlib (commit `56a00585`). The formal statement has no hypotheses. It asserts that $`\mathfrak{N}^3`$ is a hereditary saturated formation and that $`\mathrm w^{*}\mathfrak{N}^3`$ is not saturated. It also specifies the group $`G`$ of order $`11^7\cdot120`$ by the multiplication given in Section 3, and asserts that $`\Phi(G)=[R,R]`$, that $`G/\Phi(G)\in\mathrm w^{*}\mathfrak{N}^3`$, that $`N_G(C)`$ is not $`\mathfrak{N}^3`$-subnormal in $`G`$, and that $`G\notin\mathrm w^{*}\mathfrak{N}^3`$. There $`\mathfrak F`$-subnormality is defined by maximal chains with $`H_i^\mathfrak{F}\le H_{i-1}`$, the formulation in [[1]](#references). The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. It uses the same group and differs in some steps. In particular, it does not use Lemma 7. Instead it shows that a certain element of $`\Phi(G)`$ outside $`N_G(C)`$ lies in $`Y^\mathfrak{F}`$ for every subgroup $`Y`$ that contains this element and $`N_G(C)`$. Lemma 7 itself has not been formalized. The files are available at <https://coldharvest.io/run/173>.

To check it yourself, run these commands in this folder:

```sh
lake exe cache get
lake build
```

## Earlier work

The results of [[1; 2; 3]](#references) give positive answers in the cases described in the introduction. The formation property stated in the problem is proved in [[2, Theorem 2.4(2)]](#references) and [[3, Theorem 1(2)(e)]](#references). We found no earlier answer to Problem 20.112 in full generality in searches through December 24, 2026, but those searches were not exhaustive. The edition of the Kourovka Notebook dated December 14, 2026 lists the problem without a solution. We would be glad to hear of any work that we missed.

## Sources

- **Paper:** *A nonsaturated formation defined by Sylow normalizers*, in the collection [Proposed answers to problems from the Kourovka Notebook](https://doi.org/10.5281/zenodo.25610631).
- **Run:** <https://coldharvest.io/run/173>, with the written proof and the full record of the work.
- **Problem:** [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 20.112.

## Who did what

AI systems found the mathematics and wrote the Lean proof. Chris Ozols built ColdHarvest and directed the work. To our knowledge, no human expert has checked the mathematics.

## References

1. A. F. Vasil'ev, “Finite groups with strongly $`\mathrm{K}`$-$`\mathfrak F`$-subnormal Sylow subgroups” (Russian), Problems of Physics, Mathematics and Technics (2018), no. 4(37), 66–71. [Math-Net.Ru pfmt606](https://www.mathnet.ru/php/archive.phtml?jrnid=pfmt&option_lang=eng&paperid=606&wshow=paper).
2. A. F. Vasil'ev, T. I. Vasil'eva and A. G. Melchenko, “Finite groups with $`\mathfrak F`$-subnormal normalizers of Sylow subgroups”, [arXiv:1904.06986](https://arxiv.org/abs/1904.06986), 2019.
3. A. F. Vasil'ev, T. I. Vasilyeva and A. G. Koranchuk, *Finite groups with formation subnormal normalizers of Sylow subgroups* (Russian), Mat. Zametki **108** (2020), no. 5, 679–691. [doi:10.4213/mzm12708](https://doi.org/10.4213/mzm12708).
