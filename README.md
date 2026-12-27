# A wire lower bound for directed reachability in depth-three threshold circuits

[Preliminary report, version 0.1.2](report/report.pdf) · [LaTeX source](report/report.tex) · [Proof in Markdown](proofs/PROOF.md) · [Display crosswalk](proofs/CROSSWALK.md)

For every sufficiently large integer $n$, a nonuniform circuit of depth at most three computing directed reachability from vertex $1$ to vertex $n$ on every $n$ by $n$ adjacency matrix needs

$$
W=\Omega\left(\frac{n^{10/3}}{(\log n)^{4/3}}\right)
 =\Omega\left(\frac{N^{5/3}}{(\log N)^{4/3}}\right),\qquad N=n^2 .
$$

The gates are real affine Boolean thresholds with unrestricted weights and fan-in. Each incoming occurrence counts as one wire, including raw skips and repeated uses of a shared gate. The statement concerns exact computation on all inputs. It gives no average-case guarantee, gate lower bound of this order or separation of complexity classes.

The proof places a table between two address trees. Comparing the output scores at two settings of a pivot recovers a selected bit. Two options at each level reach almost all cells while preserving the bottom gates that read the pivot across the entire grid at each setting. This lets one list of middle gates serve all represented addresses. The [pruned-wire alternative](proofs/PROOF.md#eq-2) gives the more precise statement.

## Reading and reproduction

- [Sections 1–9 of the report](report/report.pdf) contain the model, statements and proof. Sections 10–13 give the scope, comparisons, verification status and the AI-use statement.
- The [crosswalk](proofs/CROSSWALK.md) identifies every display and records changes made in the presentation. [Earlier results](PRIORART.md) compares problem statements, depth, weights and cost units.
- The [Lean formalization](lean/README.md) proves the main theorem and the pruned-wire bound.
- The [finite checks](checks/README.md) use only the Python standard library. They cover small graphs, exact rational couplings and negative controls. They cannot certify the asymptotic argument.

From the repository root, run the following with Python 3.9 or newer and a POSIX shell.

```sh
sh checks/run_all.sh
```

The runner compares all output with [expected.txt](checks/expected.txt). Lines beginning with `REJECT` describe intentionally invalid variants. A successful run exits zero. The command uses `python3` or the interpreter named by the `PYTHON` environment variable.

To rebuild the PDF, use a full TeX Live installation with pdfLaTeX and latexmk. The source uses New PX, Source Sans Pro, microtype, titlesec, fancyhdr, xurl and standard LaTeX packages. The references are included in the source.

```sh
cd report
latexmk -norc -pdf -interaction=nonstopmode -halt-on-error -outdir=build report.tex
```

The rebuilt file is `report/build/report.pdf`.

## Status

One independent AI audit checked the depth-three argument display by display. A separate AI check compared the Lean statements with the report and found that they match. No human referee has checked the proof. Novelty remains unknown. We make no priority or record claim. Section 13 of the report gives the AI-use statement.

Lean 4.37.1 with Mathlib verifies the main bound and the [pruned-wire bound](proofs/PROOF.md#eq-2) for all circuits in the stated model, with explicit constants for $n\ge 2^{32789}$. The main declarations `BoolLift.depth_three`, `BoolLift.depth_three_at`, `BoolLift.layer_bound` and `BoolLift.layer_at` depend only on `propext`, `Classical.choice` and `Quot.sound` ([axiom reports](lean/AXIOMS.txt)). The formal proof uses finite probability spaces and a different counting argument, so it does not check every intermediate step of the report. See [lean/README.md](lean/README.md) for the build.

## Citation and licenses

See the [citation metadata](CITATION.cff) and [Zenodo metadata](.zenodo.json). The [license note](LICENSING.md) identifies the terms for the text and the check programs.
