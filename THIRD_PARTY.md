# Dependencies and attribution

The release distributes the paper, project sources, verification inputs and reports. It includes no compiler, Python wheel, shared library, Lean runtime or compiled Mathlib tree. Third-party software and fonts remain subject to their own terms. No project-wide license has been selected.

## Numerical checks

The reference platform is Debian 13 on x86-64, with CPython 3.12.16 and GNU g++ 14.2.0. The C++ build uses C++17 and OpenMP. The Python scripts use [python-flint 0.9.0](https://pypi.org/project/python-flint/0.9.0/) for [FLINT](https://flintlib.org/) and Arb interval arithmetic. The private offline environment also includes [GMP](https://gmplib.org/) and [MPFR](https://www.mpfr.org/). Its library versions and license files travel with that environment.

## Partial formalization

The reference build uses the Linux release of [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0) and [Mathlib v4.19.0](https://github.com/leanprover-community/mathlib4/tree/v4.19.0). The [Lake manifest](formal/lake-manifest.json) records Mathlib's dependency revisions. The public Lean driver expects a prepared import tree. Its search path must expose compiled modules such as `runtime/mathlib/Mathlib/Data/Real/Sqrt.olean` and the transitive imports of Mathlib under the same root. The driver rebuilds the project modules from the supplied Lean sources and compares reports exactly. The version and file layout matter for those comparisons.

## Paper

The typeset article uses pdfLaTeX and Latin Modern. The bibliography and [literature ledger](literature.md) identify the mathematical inputs, earlier work and overlapping techniques. See §7 of the paper for the AI-use disclosure and verification scope.
