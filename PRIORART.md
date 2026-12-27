# Comparison with earlier results

## Questions and units

The [preliminary report](report/report.pdf) concerns exact directed reachability from vertex 1 to vertex $n$ on every assignment of the $N=n^2$ adjacency bits. A wire is an incoming occurrence. Shared signals are charged at every recipient. A circuit may use arbitrary real affine Boolean thresholds, negative weights, unbounded fan-in and raw input skips. Depth counts gates on a longest path. Logarithms are binary. Throughout the comparisons, $t$ is the number of bits of the other problem unless we specify a data length.

Novelty remains unknown.

## Depth at most three

The report gives $\Omega(N^{5/3}/(\log N)^{4/3})$ wires for all sufficiently large $n$. Its more detailed statement is [the pruned-wire alternative](proofs/PROOF.md#eq-2). The unit change is $N=n^2$ and $\log N=2\log n$. Raw bottom inputs, bottom-to-middle wires and direct middle inputs enter the alternative separately. It gives no lower bound of the same order on the number of gates.

### Parity at depth three

Here $t$ is the number of input bits of parity. Both sources allow arbitrary real threshold weights. The table concerns exact computation on all inputs. It gives no reduction between parity and reachability.

| Source | Parity wire lower bound | Locator |
|---|---|---|
| [Impagliazzo, Paturi and Saks, 1997](https://cseweb.ucsd.edu/~paturi/myPapers/pubs/ImpagliazzoPaturiSaks_1997_siamjc.pdf) | $\Omega(t^{7/6})$ | §6, Corollary 4, p. 703 |
| [Zhou and Li, preprint v3](https://arxiv.org/pdf/2612.00239v3) | $\Omega(t^{61/48}/(\log t)^{15/2})$ | Theorem 5.1 and (3), p. 7, full bound in Table 2, p. 8 |

Impagliazzo, Paturi and Saks count edges and use a strict threshold (§2, p. 695). On a finite set of scores one can move the threshold slightly to preserve the answer under either tie convention. Their restriction theorem assumes layers. Subdividing each skip with identity gates uses at most $d$ edges per original edge at fixed depth $d$ (§6, Theorem 3 and preceding discussion, p. 703). Their power is $1+1/(\nu_d-1)$, where $\nu_1=1$, $\nu_2=3$ and $\nu_{i+2}=2\nu_{i+1}+\nu_i$. Thus $\nu_3=7$.

Zhou and Li allow skips and count wires after merging parallel edges and removing zero weights (§A.1, p. 12). Replacing a raw bit by $(1+x)/2$ for a sign $x$ changes only its coefficient and the bias. Merging can only reduce the cost, so the lower bound also applies when every incoming occurrence is charged. In (3) the excess over power one is the reciprocal of $\Sigma_{d-1}$. For $d=3$ this denominator is $48/13$.

## Other comparisons

### Connectivity and selection

[Karchmer and Wigderson, STOC 1988, §2 and Corollary 4.1, pp. 541 and 545](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/KW88/KW88.pdf) treat undirected two-terminal connectivity with binary monotone Boolean gates. [Johannsen, 9 June 1998 preprint, pp. 1–3 and Corollary 5, p. 6](https://www.ifi.lmu.de/institut/personen/jjohannsen/jj_papers/ipl67.pdf) allows binary real gates nondecreasing in both inputs. The signed threshold model here imposes no such condition.

[Koiran, ECCC TR95-051, equation (1) and Theorem 4, pp. 3–4](https://eccc.weizmann.ac.il/report/1995/051/download/) studies selection from $t$ data bits indexed by $\log_2 t$ bits for $t$ a power of two. His bound counts threshold gates. [Musco, 2017 notes, Theorem 10, p. 3](https://people.cs.umass.edu/~cmusco/personal_site/pdfs/vcTalk.pdf) gives an exposition. The wire cost here charges each use of a shared signal.

### Agreement on other functions

[Chen, Santhanam and Srinivasan, 2018, Theorem 1.1, p. 3](https://theoryofcomputing.org/articles/v014a009/v014a009.pdf) bound uniform agreement of bounded-wire threshold circuits with parity and generalized Andreev. [Hatami, Hoza, Tal and Tell, ECCC TR22-087, abstract and Theorem 1.2, pp. 1 and 4](https://eccc.weizmann.ac.il/report/2022/087/download/) use random projections to bound agreement of depth-$d$ threshold circuits with a particular read-once AND-OR tree of depth $d+1$. The reachability statements concern exact answers on every graph.

## Sources of the proof techniques

- Koiran's equation (1) varies the data while keeping the address space fixed. [Kane and Williams, STOC 2016, §1.1 and proof overview, pp. 634–635](https://cseweb.ucsd.edu/~dakane/depth2LTF.pdf) fix the table of an Andreev lookup to encode a function of its address. Their Theorem 1.1 treats depth two. Theorem 1.3 treats a coded lookup (Definition 6.1, p. 641) at depth three with a majority output. The graph here tests equality to a common pivot, so the data bit can be read from the sign of a score difference.
- [Paturi and Saks, 1994, §4, proof of Lemma 1, pp. 262–263](https://cseweb.ucsd.edu/~paturi/myPapers/pubs/PaturiSaks_1994_ic.pdf) cancel unchanged signals by negating the output weights in one of two copies of a depth-two parity circuit. For inner product modulo two, [Williams, 13 December 2026 manuscript, Appendix B, Proposition B.1, Step 2, p. 17](https://people.csail.mit.edu/rrw/ai-findings/fourier-matrix-rigidity.pdf) fixes the paired bit to one and takes the score at zero minus the score at one. The score order in [(4)](proofs/PROOF.md#eq-4) follows from the graph's acceptance convention.
- [Kane and Williams, STOC 2016, Lemmas 2.1, 1.1 and 3.1, pp. 636–638](https://cseweb.ucsd.edu/~dakane/depth2LTF.pdf) use an interval estimate and leave one random input per equal part to control when a gate becomes constant or depends on at most one input. [Zhou and Li, v3, Algorithm 1, equation (2) and Theorem 4.1, pp. 5–7](https://arxiv.org/pdf/2612.00239v3) draw a shift for each gate and weight scale, clip the resulting coordinates and round independently given the shifts. In their Lemma C.1 (p. 19), direct terms from inputs other than the flipped one cancel. Here each allocation has one shift per participating gate and a squared-amplitude budget per position. The pivot estimate averages its identity. The reference is independent of the relevant decoys.
- The fair-bit estimate uses the antichain argument in [Erdős, 1945, Theorem 1, p. 898](https://www.renyi.hu/~p_erdos/1945-04.pdf). For the permutation proof of Sperner's theorem see [Felsner's lecture notes, 25 April 2025 version, Theorem 12.1, pp. 75–76](https://page.math.tu-berlin.de/~felsner/Lehre/DSI25/Skript-v2025.pdf). [Stanley, 26 February 2006 notes, Lemma 2.1, p. 14, and Proposition 2.4, p. 21](https://www.cis.upenn.edu/~cis6100/sp06stanley.pdf) gives the region recurrence and the general-position count. The report derives the bounds it needs, including degeneracies.
- The paired-word argument controls all queries simultaneously. The depth-three proof uses a short tag of the second halves of the early inner products. The count at one address becomes useful only after simultaneous preservation.
