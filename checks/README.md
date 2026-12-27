# Finite checks for directed reachability

Run both suites from the repository root with a POSIX shell and Python 3.9 or newer.

```sh
sh checks/run_all.sh
```

The runner calls [the original depth-three runner](run_depth3.sh) followed by [the fixed-depth runner](fixed-depth/run_all.sh). They compare the complete output of each suite with its own expected transcript. The [fixed-depth notes](fixed-depth/README.md) cover depths one and two, the full restriction, the split construction, the comparisons and eight additional negative controls. See [the additional transcript](fixed-depth/expected.txt) for the witnesses. Neither suite checks the asymptotic proof.

## Depth-three checks

To run just the depth-three suite use

```sh
sh checks/run_depth3.sh
```

This uses a POSIX shell and Python 3.9 or newer. All computation is local and deterministic. The Python code uses only the standard library. The runner uses `python3` by default. Set `PYTHON` to choose another interpreter. The runner starts each file in isolated mode with bytecode writes disabled. Run the files with assertions enabled.

The script compares the complete output, in order, with [expected.txt](expected.txt). It also checks the status of each child process. The last invocation must produce a specific wrong answer and exit 1. The runner itself exits 0 only when all of these checks agree.

## What is checked

| Program | Scope |
|---|---|
| [replay.py](replay.py) | Reconstruct the literal graph, search it in both orientations, count occurrences, test shared recipients, compare a fresh and an adaptive reference, and enumerate two exact rational pair laws. |
| [lemmas.py](lemmas.py) | Check individual two-tail jumps, fixed-half rank orders with ties, short tags, scalar wire allocations and the final count of short messages. |
| [replay.py](replay.py) with `--wrong-sign` | Deliberately reverse the score difference in [(4)](../proofs/PROOF.md#eq-4). At $x=0$ the scores are $0,-1$. Reversal returns one, which must be rejected. |

The following commands reproduce the three runs separately. The first two must succeed. The last must fail with the final line of the expected output.

```sh
python3 -I -B checks/replay.py
python3 -I -B checks/lemmas.py
python3 -I -B checks/replay.py --wrong-sign
```

## Hand checks

Each tree has two leaves and uses a length-two inner product. Each of its two stages has two states and two tests per state, so there are eight test rows and sixteen outcome columns. The test uses width 17 to leave a spare column. Two branches plus terminals give 156 vertices, 72 fixed present arcs and 724 literal occurrences. The remaining $156^2-72-724=23{,}540$ ordered pairs are absent. A four-bit word has odd inner product on six of sixteen assignments, so the four cell multiplicities are $100,60,60,36$.

The graph search ranges over four pivot cells, two extreme settings of the decoys, sixteen data arrays, two pivot values and 256 pairs of words. This gives 65,536 instances per orientation. Exactly half accept. Setting every decoy arc absent and then every decoy arc present brackets all permissible decoy assignments by monotonicity of graph reachability in the actual arcs. This does not require monotonicity of a circuit gate. Transposition exchanges the terminals. With an extra pivot exit both orientations admit an unwanted path.

The fan-out example uses $k=12$ data-bit senders and one pivot reader. All $2^{12}-1=4095$ recipients change at payload value zero. There are $13$ distinct senders but $13\cdot4095=53235$ receiving occurrences. The reference-only example changes away from the reference. A separate gate changes only if a reference integer matches a background sum. Its chance is $1/64$ for an independent uniform reference among 64 possibilities and one for the adaptive choice.

The paired-word examples use four switches, two parents and two bins. For each record class, the joint law of a word and a fair vector is obtained by intersecting the intervals of the sequential coupling. The code conditions on a fair vector and its complement, then mixes the classes with their exact probabilities. It checks both marginals and the number of agreements. At the all-reference query, reusing the same pair across both groups gives 16 word combinations instead of 256.

For the scalar check, the inequality $27BF^2\le4W^3$ is the square of the nonlinear part of [(2a)](../proofs/PROOF.md#eq-2a). The code includes zero costs and unused budget. For the rank check, reversing lexicographic ties breaks monotonicity. For the interval check, at possible sums $-1,0$ the interval $[0,1)$ has positive mass even though the upper tail at one never changes.

## Limits

These are finite consistency tests and counterexamples to weakened hypotheses. Small dimensions, two bins and width 17 were chosen for enumeration. They cannot establish the uniform tail estimates, the asymptotic choice of constants, validity for every circuit, a formal verification result or novelty. No finite count is used to prove the theorem.
