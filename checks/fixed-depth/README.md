# Checks for the fixed-depth proof

From the repository root use `sh checks/fixed-depth/run_all.sh` for this part, or `sh checks/run_all.sh` for both parts. The runner starts each program in a separate Python interpreter in isolated mode with bytecode writes disabled. It runs serially, uses only the standard library and checks the complete [expected transcript](expected.txt), including newlines. It verifies each exit code separately and requires empty standard error. Set `PYTHON` to choose an interpreter. Use Python 3.9 or newer with assertions enabled.

The tags refer to the [fixed-depth proof](../../proofs/fixed-depth/PROOF.md). The programs check individual identities and finite examples. None supplies a proof for all circuits or an asymptotic estimate.

| Program | Question tested |
|---|---|
| [shallow.py](shallow.py) | Do the length-two paths give equality? Do the prefixes in (S2) distinguish all sixteen two-by-two tables with repeated reads and a raw skip? |
| [mixed.py](mixed.py) | Does the two-cutoff increase dominate half-open interval mass? In (D7) do the piece multipliers hold when word hits move together but are independent of the marks? |
| [transversal.py](transversal.py) | Does avoidance in (R4) suffice for disjoint representatives in the small families? The mixed families use a fixed seed of 721. |
| [choices.py](choices.py) | Check the side-word rank bins, coupling marginals, orientation averaging and common-uniform completion in (Q3)–(Q5) with rational arithmetic. |
| [ports.py](ports.py) | Check all sixteen two-by-two relations through two contractions, then test (G7)–(G8) in a two-mode network. Corrupt a parallel arc, a dormant exit and a color. |
| [record.py](record.py) | Check the cutoff count for (D9), the conditional square identity (E4), the probability of reaching a late node and the support estimate in (E7). |
| [four_vertices.py](four_vertices.py) | Compare a 37-wire depth-five circuit with path search on all four-vertex graphs including loops. A recipient silent at reference is needed at a different word. |
| [decoder.py](decoder.py) | Count surviving crossing slots, compute full-domain prefixes, test all modes and search for a word. Check (D12)–(D14) on a 66-wire circuit with a two-bit table. |
| [rates.py](rates.py) | Compare the simultaneous recurrence, its two scalar coordinates and the rational formula for depths 5 through 10. Check the full fold at depth four, both split margins and log costs. The ordinary column is a comparison using only full folds. |
| [comparators.py](comparators.py) | Recompute the [power comparison](../../PRIORART.md#powers), the log loss in the combined parity calculation and the test at $c=3/2$. |

## Negative controls

The next two commands must each exit 1. The first reverses the score sign for a represented zero. The second takes the first proposed word without checking the inputs of omitted gates.

```sh
python3 -I -B checks/fixed-depth/shallow.py --wrong-sign
python3 -I -B checks/fixed-depth/decoder.py --trust-word
```

Six additional variants must also fail. The runner keeps their assertion witnesses and any preceding output, omitting interpreter-dependent tracebacks.

| Program and option | Failed condition |
|---|---|
| `mixed.py --mark-adaptive` | Choosing a word hit from the first mask mark violates the product estimate. |
| `mixed.py --closed-derivative` | A closed upper endpoint defeats the single half-open interval argument. |
| `transversal.py --count-only` | Many options through the same bottleneck need not give disjoint paths. |
| `choices.py --no-flips` | Forcing all orientations to zero changes the required marginal. |
| `record.py --one-cutoff` | Using only the bins for a single cutoff can lose the simultaneous bound over masks. |
| `record.py --tag-uses-u` | The first record must be a function of the second half alone. |

## Hand checks

The cited review covers the prefix argument in (S2). The following circuit and counts are a separate illustration that the review did not examine. In the depth-two example a first gate tests five ordinary arcs and a mask slot repeated $k+1$ times at zero-based row-major position $k$. Two branches and four queries give eight readers per position and $8,16,24,32$ mask occurrences. The 32 gates use $5\cdot32+80=240$ slots. Their outputs and one raw skip add 33. A prefix length from zero through eight takes four bits. The least-read pivot therefore needs $8\cdot4=32$ bits here. This finite example checks decoding on the projected graphs only. Its small size cannot yield the asymptotic contradiction.

In the four-vertex example the two output scores at word zero are $0,-1$. At word one they are $-1,0$. Ignoring a recipient silent at word zero changes the second difference from one to zero. In the separate decoder example the unchecked choice $(v,w,a,b)=(1,0,1,1)$ instead changes $-9$ to $+2$.

At depth five $(S,B,C)=(15/4,13/4,51/8)$. Using $\lambda=1/8$ would give $(S-B-5\lambda)/2=-1/16$. At depth six $(S,B,C)=(69/8,51/8,205/16)$ and $\lambda=9/20$ would give $S+B-C-5\lambda=-1/16$. The two valid choices are $1/10$ and $7/16$.
