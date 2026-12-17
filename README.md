# Dense Hamiltonian graphs that are not neighborhood-prime

**A counterexample to Conjecture 19 of Asplund, Fox and Hamm**

Rahul Iyengar, December 2026. *Draft, not peer reviewed.*

Start with the two-page summary, [`summary/summary.pdf`](summary/summary.pdf). The full paper is
[`paper/main.pdf`](paper/main.pdf), and the Lean proof is
[`lean/npl_conj19_full_proof.lean`](lean/npl_conj19_full_proof.lean).

## Summary

A *neighborhood-prime labeling* of a graph G with n vertices is a bijection f : V(G) → {1, …, n}
such that, for every vertex v of degree greater than 1, the labels of the neighbors of v have
greatest common divisor 1. Asplund, Fox and Hamm (arXiv:1804.02473) conjectured that every
Hamiltonian graph with more than n + n/3 edges has such a labeling (their Conjecture 19).

This repository shows that the conjecture is false. For every k ≥ 3 it gives a bipartite
Hamiltonian graph G_k of order n = 4k+2 with n + (n² − 36)/32 edges, which is more than n + n/3,
and proves that G_k has no neighborhood-prime labeling.

The proof is short. In such a labeling, the 2k+1 vertices with odd labels would meet every
neighborhood. But every set of vertices of G_k that meets every neighborhood has at least 2k+2
elements. The complete statement has been verified in the proof assistant Lean 4 with Mathlib.

The repository also contains:

- a remark on Proposition 17 of the same paper: as printed, it fails for n = 10, and its proof
  gives the bound n + n(n−6)/8;
- computer searches suggesting that G_k is extremal for n ≤ 34 (computed, not proved);
- a new conjecture.

## The theorem

For k ≥ 1 and n = 4k+2, G_k is the graph on {0, 1, …, n−1} whose edges are the n edges
{v, v+1 mod n} of the cycle 0, 1, …, n−1 together with the chords

```
{0, 4i+1}         for 1 ≤ i ≤ k−1,
{4i+1, 4j+2}      for 0 ≤ i < j ≤ k−1.
```

**Theorem.** For every k ≥ 3, G_k is Hamiltonian, has order n = 4k+2, has

```
|E(G_k)| = n + (k−1)(k+2)/2 = n + (n² − 36)/32 > n + n/3
```

edges, and is not neighborhood-prime. So Conjecture 19 of Asplund, Fox and Hamm is false for every
order n ≡ 2 (mod 4) with n ≥ 14.

For n ≤ 13 the conjecture holds. This follows from results of Asplund, Fox and Hamm together with a
computer check of the 32 relevant chord sets for n = 10.

The smallest counterexample is G_3: the 14-cycle with the chords {0,5}, {0,9}, {1,6}, {1,10} and
{5,10}. It has 19 > 18.67 edges. For n = 18, G_4 has 27 edges, against 24 for the example in
Figure 6 of Asplund, Fox and Hamm.

*Computed, not proved:* for n = 6, 10, …, 34, the largest number of edges of a Hamiltonian graph of
order n that is not neighborhood-prime is exactly n + (n² − 36)/32. The paper conjectures that this
holds for every n ≡ 2 (mod 4).

## Repository layout

```
README.md
summary/summary.pdf             two-page summary (summary.html is its source)
paper/main.tex, paper/main.pdf  the paper (20 pages), compiled with Tectonic 0.17.0 (XeLaTeX)
paper/checks/                   check scripts p01-p10 for the claims of the paper, with their logs
                                (Section 8 of the paper describes each one)
verify/                         the original computer searches (SAT, MaxSAT, exhaustive search)
                                and their logs, used for Section 7 of the paper
lean/
  npl_conj19_full_proof.lean            definitions and all the proofs
  conjecture_extremal_statement.lean    the NEW CONJECTURE stated in Lean: open, statement only,
                                        not proved (contains `sorry`)
  VERIFICATION.txt                      Lean and Mathlib versions, #print axioms output,
                                        compile time, SHA-256 checksum
  lean-toolchain, lakefile.toml, lake-manifest.json   pinned toolchain (v4.33.1) and Mathlib commit
```

## How to check the Lean proof

1. Install [elan](https://github.com/leanprover/elan), the Lean version manager.
2. In the `lean/` directory, run:

   ```
   lake exe cache get
   lake env lean npl_conj19_full_proof.lean
   ```

   The first command downloads Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474` with its
   prebuilt files (several GB). The second checks the file; it took about 5 minutes on a desktop PC.
   Expected result: no errors, no "declaration uses `sorry`" warning, and 29 style-linter warnings.
3. To see which axioms the main theorems use, append these lines to a *copy* of the file and check
   the copy the same way:

   ```
   #print axioms Gk_not_neighborhoodPrime
   #print axioms Gk_hamiltonian_and_edge_count
   #print axioms npl_conj19_false
   ```

   Each theorem should report `[propext, Classical.choice, Quot.sound]`, the standard axioms of
   Lean and Mathlib. The file declares no axioms and uses neither `sorry` nor `native_decide`.
4. Compare the SHA-256 checksum of `npl_conj19_full_proof.lean` with the one in
   `lean/VERIFICATION.txt`.

The kernel checks the proofs. It does not check that the Lean definitions say what the paper says
they say, so read the definitions (Section 6 of the paper reproduces them) and the statements of
the three main theorems:

| Lean theorem | Statement |
|---|---|
| `Gk_not_neighborhoodPrime` | for k ≥ 2, G_k is not neighborhood-prime |
| `Gk_hamiltonian_and_edge_count` | for k ≥ 3, G_k is Hamiltonian and 2·\|E\| = 2n + (k−1)(k+2) |
| `npl_conj19_false` | for k ≥ 3, some graph on `Fin (4k+2)` is Hamiltonian, has 4n < 3·\|E\| (that is, \|E\| > n + n/3), and is not neighborhood-prime |

The `lakefile.toml` and `lake-manifest.json` in `lean/` pin the toolchain and Mathlib commit used
for the recorded check. That check itself ran inside an existing Lean project with the same versions.

## How to rerun the Python checks

The scripts in `paper/checks/` need only Python 3 (tested with 3.12) and its standard library. Run
each one from `paper/checks/`. Each script rewrites its `.log` file and ends with `ALL OK` if every
check passes.

```
python p01_family.py
python p02_not_np.py               (2-4 minutes)
python p03_reductions.py
python p04_paper_comparison.py
python p06_extremal_recompute.py   (n = 6 to 22; about 3 minutes)
python p05_extremal_logs.py        (reads verify/*.log and the p06 log)
python p07_domination.py
python p08_lean_statement.py       (reads lean/ and the p09 log)
python p10_tex_check.py
```

`p04` compares the quotations in the paper with the arXiv source of Asplund, Fox and Hamm. That
source is not redistributed here; the docstring of `p04` explains how to download it. Without it,
part (1) of `p04` is skipped and the other parts still run.

The scripts in `verify/` need the python-sat package (`pip install python-sat`). Run them from
`verify/`:

```
python check_family.py 8
python check_reductions.py 40
python check_extremal_dfs.py N            for N = 6, 10, 14, 18
python check_extremal_dfs_par.py 22 8     (about 6 minutes with 8 worker processes)
python check_extremal_F.py 10 14 18 22
python check_extremal_cegar.py N          for N = 10, 14, ..., 34 (N = 34 took about 7 minutes)
python check_cegar_cert.py N 3000         for N = 22, 26, 30 (after check_extremal_cegar.py N)
```

These scripts print to the terminal; the `.log` files in `verify/` are their saved output.

## Use of AI

The counterexample and the proofs were found by an AI-assisted theorem-proving pipeline run by the
author (Claude models via the Anthropic API). The Lean proofs were checked by the Lean kernel.

The paper, this summary, the check scripts and this README were written by an AI model from the
pipeline's output. **No human expert has yet verified the proofs, and the author's own review is in
progress.** The Lean check covers the main theorem; read the rest of the paper with that in mind.
Section 9 of the paper describes the use of AI in detail.

## The original paper

J. Asplund, N. B. Fox and A. Hamm, *New perspectives on neighborhood-prime labelings of graphs*,
arXiv:1804.02473 (v1, 6 April 2018). Published in J. Combin. Math. Combin. Comput. 115 (2020),
3–34 (according to zbMATH, Zbl 1466.05191). The numbering and quotations used here follow arXiv v1.

```bibtex
@article{AsplundFoxHamm2020,
  author  = {Asplund, John and Fox, N. Bradley and Hamm, Arran},
  title   = {New perspectives on neighborhood-prime labelings of graphs},
  journal = {J. Combin. Math. Combin. Comput.},
  volume  = {115},
  year    = {2020},
  pages   = {3--34},
  note    = {arXiv:1804.02473}
}
```

## Citing this work

R. Iyengar, *Dense Hamiltonian graphs that are not neighborhood-prime: a counterexample to a
conjecture of Asplund, Fox and Hamm*, draft, December 2026,
https://github.com/rajay5672/npl-conjecture-19.

## License

- Code (Python and shell scripts, Lean files and the Lean project files): [MIT](LICENSE).
- Paper, PDFs, text, data and logs: [CC BY 4.0](LICENSE-CC-BY-4.0.txt).
