# Wire lower bounds for directed reachability in threshold circuits at every fixed depth

[Preliminary report, version 0.3.1](report/report.pdf) · [LaTeX source](report/report.tex) · [Fixed-depth proof](proofs/fixed-depth/PROOF.md) · [Depth-three proof](proofs/PROOF.md)

Archived on Zenodo as version 0.3.0: [doi:10.5281/zenodo.25697285](https://doi.org/10.5281/zenodo.25697285). Version 0.3.1 changes only the layout of the report (amsart, Latin Modern); its text, proofs and checks are those of version 0.3.0.


Let $N=n^2$ be the number of ordered adjacency bits, including loops. A nonuniform threshold circuit of depth at most $d$ must decide whether vertex $1$ reaches vertex $n$ on every directed graph. A gate accepts a real affine score of zero or more. Fan-in and sharing are unrestricted. The wire count $W$ charges each incoming occurrence, including repeated uses, raw input reads and skips.

At depth one no such circuit exists for $n\ge4$. For each fixed integer $d\ge2$ there are constants $c_d>0$ and finite $n_d$ such that for every $n\ge n_d$,

$$
W\ge c_d \frac{N^{1+\delta_d}}{(\log_2 N)^{p_d}}.
$$

| Depth $d$ | Gain $\delta_d$ | Log power $p_d$ |
|---:|---:|---:|
| 2 | 1 | 1 |
| 3 | 2/3 | 4/3 |
| 4 | 4/13 | 4/13 |
| 5 | 10/69 | 50/69 |
| 6 | 16/233 | 80/233 |
| 7 | 40/1197 | 200/1197 |
| 8 | 64/3881 | 320/3881 |
| 9 | 160/19533 | 800/19533 |
| 10 | 1280/313549 | 6400/313549 |

For every $d\ge5$ put $h=d-3$, $x=2^h$, with $\kappa=4$ for even $h$ and $\kappa=1$ for odd $h$. Then

$$
\delta_d=\frac{50x}{96x^2-40x+\kappa}\sim\frac{25}{6}\,2^{-d},
\qquad p_d=5\delta_d .
$$

The constants and onset may depend on $d$. The theorem gives no uniform onset or bound for growing depth. The bound concerns exact computation and wires. It gives no average-case guarantee or gate bound of the displayed order. It does not meet the [Chen–Tell bootstrapping criterion](PRIORART.md#chen-tell) or separate $\mathrm{TC}^0$ and $\mathrm{NC}^1$.

## Reading the proof

A table of independent bits lies between two address trees. At a represented cell exactly one of two pivot settings accepts. Subtracting the two output scores reveals the table bit. The proof counts how many bits are needed to describe the signals that can affect those differences.

- Sections 1–9 reproduce the depth-three argument of the earlier public report, version 0.1.2. The [pruned-wire alternative](proofs/PROOF.md#eq-2) distinguishes three wire counts. The [depth-three crosswalk](proofs/CROSSWALK.md) retains the original numbered pages.
- Section 10 proves the depth-one obstruction and the [depth-two bound](proofs/fixed-depth/PROOF.md#eq-S2) by choosing a least-read pivot.
- Sections 11–14 use the general restriction argument with one full fold at depth four. A full fold makes every processed gate constant or a signed literal on the remaining cube. This gives [the depth-four bound](proofs/fixed-depth/PROOF.md#eq-P1) of $\Omega(N^{17/13}/(\log_2 N)^{4/13})$.
- Sections 15–19 prove [the bound for every fixed depth at least five](proofs/fixed-depth/PROOF.md#eq-D2). After $d-4$ full folds the last restriction keeps a separate word for choosing the address. The decoder checks the inputs of omitted gates before accepting a word.
- Sections 20–23 give the scope, related work, verification status and AI-use statement. The [fixed-depth crosswalk](proofs/fixed-depth/CROSSWALK.md) lists display sources, changes and dependencies. [Earlier results](PRIORART.md) compares powers on the input lengths of the respective problems.

## Reproduction

Use Python 3.9 or newer and a POSIX shell. From the repository root run

```sh
sh checks/run_all.sh
```

The [finite checks](checks/README.md) use only the standard library. The runner checks subprocess exit codes and compares all output with the [depth-three transcript](checks/expected.txt) and the [additional transcript](checks/fixed-depth/expected.txt). A successful run exits zero. Lines beginning with `REJECT` identify invalid variants. Set `PYTHON` to select an interpreter in place of `python3`.

To rebuild the PDF, use a full TeX Live installation with pdfLaTeX and latexmk. The source uses the amsart class with Latin Modern, microtype, enumitem, xurl, hyperref and standard LaTeX packages. The references are included in the source.

```sh
cd report
latexmk -norc -pdf -interaction=nonstopmode -halt-on-error -outdir=build report.tex
```

The rebuilt file is `report/build/report.pdf`.

## Status

One independent AI audit checked the depth-three proof display by display. A separate AI check compared the Lean statements with the depth-three report and found that they match. One independent blind AI referee report covers all other depths, including the general route used here at depth four. Depths one, two and four and above have paper review only and no machine-checked proof here. No human referee has checked the proofs. Novelty remains unknown.

Lean 4.37.1 with Mathlib verifies only the depth-three bound and the [pruned-wire bound](proofs/PROOF.md#eq-2), with explicit constants for $n\ge 2^{32789}$. The main declarations `BoolLift.depth_three`, `BoolLift.depth_three_at`, `BoolLift.layer_bound` and `BoolLift.layer_at` depend only on `propext`, `Classical.choice` and `Quot.sound` ([axiom reports](lean/AXIOMS.txt)). The formal proof uses finite probability spaces and a different counting argument. It does not check every intermediate step. See [the Lean build instructions](lean/README.md).

## Citation and licenses

See the [citation metadata](CITATION.cff) and [Zenodo metadata](.zenodo.json). The [license note](LICENSING.md) identifies the terms for the [text](LICENSE-report) and the [check programs](LICENSE).
