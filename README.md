# Sharp strict tails of Rademacher sums by simultaneous induction

**Connor Nichols** · [ORCID](https://orcid.org/0009-0009-0445-5006) · Independent researcher, Boulder, Colorado, USA  
Preprint v2.3 · 23 December 2026 · [Paper](paper/Strict-Tails-v2.3.pdf) · [LaTeX](paper/Strict-Tails-v2.3.tex) · [Release](https://github.com/MostlySubsonic/strict-rademacher-tails/releases/tag/v2.3) · [Offline replay log, v2.2](https://github.com/MostlySubsonic/strict-rademacher-tails/releases/tag/v2.2)

Version 2.3 corrects credits and dates. It changes no theorem, proof or computation. See the [changes](CHANGELOG.md).

For independent uniform signs, how large can the probability of exceeding a threshold be? The paper gives a computer-assisted proof of Hollom–Portier Conjecture 6.1 for **all finite real coefficient lists** of squared norm one. Each list is fixed before the signs are sampled. A tie counts as a loss.

| Threshold $t$ | Sharp upper bound on $\Pr(\sum_i a_i\varepsilon_i>t)$ | Attaining example |
| --- | --- | --- |
| $\sqrt{2}\le t<\sqrt{3}$ | $1/8$ | 3 equal coefficients |
| $\sqrt{3}\le t<2$ | $1/16$ | 4 equal coefficients |
| $2\le t<3/\sqrt{2}$ | $9/256$ | 8 equal coefficients |

The last interval follows from the bound at 2 and the eight-sign witness. The eight rows with exactly one minus sign tie at its right endpoint. The [literature notes](literature.md) give the history, including Lowther's conjectures and examples.

**Verification status.** The proof combines the argument in §§1–6, three published probability results and a finite interval calculation. Lean checks the statement, witnesses and parts of the reduction. The three region hypotheses still require the written proof and external computation. AI systems produced the mathematics, code and drafts under the author's direction. No human mathematical audit or peer review has occurred. Section 7 explains the contributions, checks and limitations.

## Recompute the numerical proof

Start with a clean checkout of tag `v2.3` or extract `Strict-Tails-Source-v2.3.zip` from the release. In the directory containing `proof.py`, use Linux x86-64, CPython 3.12 with pip and GNU g++ with OpenMP. The v2.2 reference run used CPython 3.12.16 and g++ 14.2.0. The only Python dependency is python-flint 0.9.0. These are CPU checks.

~~~sh
sha256sum -c SHA256SUMS
python3 -m pip install --only-binary=:all: --target vendor python-flint==0.9.0
python3 -I -B proof.py --audit
python3 -I -B review/plateau.py
~~~

The installation needs a package index or a local wheel. The manifest covers the distributed files. Keep local dependencies out of the repository. Run checks before rebuilding the PDF or changing files.

A successful audit exits zero and prints `Second sign calculation and angle checks OK` and `PASS`. Each precision pass visits 83,032, 1,711,048 and 921,206 nodes in threshold order. The checker reconstructs the subdivisions, verifies the bounds and runs negative controls. The counts serve as regression checks. The 224-bit pass also checks signed products with a second algorithm. The separate plateau script enumerates all 256 rows of the witness.

The file `paper/Strict-Tails-v2.2.tex` is the unchanged source of the previous version. The proof code is identical to v2.2, and the document check in `repair_checks.py` opens the paper by that name. The current paper is `paper/Strict-Tails-v2.3.tex`.

## Review the argument

- [Checker specification](CHECKER.md) gives the integer and interval rules. The numerical witnesses are [cos2.txt](cos2.txt), [cos3.txt](cos3.txt) and [cos4.txt](cos4.txt).
- [Claim registry](claims.md) maps statements to arguments and computations. [Obstructions](obstruction.md) explains two negative controls.
- [Lean scope](Formalization.md) describes the partial formalization. Start with [Specification.lean](formal/Specification.lean) and [Joint.lean](formal/Joint.lean).
- [Changes](CHANGELOG.md) records the revisions. The optional [trace comparison](review/compare.py) uses historical files and exact dependency hashes. Ordinary verification does not run it.

The full offline replay of v2.2 rebuilt 29 project modules and checked 74 axiom reports. It was not repeated for v2.3, whose Lean files are identical. It used Lean 4.19.0 and Mathlib v4.19.0 in a separate offline archive. To run the Lean portion alone, supply the Lean distribution at `runtime/lean` and compiled Mathlib and dependency trees on the merged import path `runtime/mathlib`, then run `python3 -I -B leancheck.py`. See [dependency notes](THIRD_PARTY.md). The public release contains the sources and recorded output. It omits the compiled runtime and installed libraries.

## Citation and contact

Connor Nichols, *Sharp strict tails of Rademacher sums by simultaneous induction*, preprint v2.3 (2026). [Citation metadata](CITATION.cff) · [Email](mailto:connornichols@pm.me)

The paper builds from one TeX file. In a separate working copy, run `pdflatex -no-shell-escape -halt-on-error Strict-Tails-v2.3.tex` three times in `paper/` with Latin Modern fonts and the packages listed in the preamble.
