# Comparison with earlier results

## Questions and units

The [preliminary report](report/report.pdf) concerns exact directed reachability from vertex 1 to vertex $n$ on every assignment of the $N=n^2$ adjacency bits. A wire is an incoming occurrence. Shared signals are charged at every recipient. A circuit may use arbitrary real affine Boolean thresholds, negative weights, unbounded fan-in and raw input skips. Depth counts gates on a longest path. Logarithms are binary. Throughout the comparisons, $t$ is the number of bits of the other problem unless we specify a data length.

Novelty remains unknown.

## The graph bounds

The source of the [depth-three theorem](proofs/PROOF.md#eq-1) and its [pruned-wire alternative](proofs/PROOF.md#eq-2) is the earlier public report *A wire lower bound for directed reachability in depth-three threshold circuits*, version 0.1.2, Theorems 1 and 2, in this repository. Its function, input length and wire convention are the same as here. Version 0.3.0 includes that argument in Sections 1–9. At depth four this report uses one full fold of the general restriction. At every fixed depth $d\ge5$ it uses $d-4$ full folds and a final step that treats word positions separately.

At depth one the equality restriction on four vertices excludes a single gate. For every fixed $d\ge2$ the [main theorem](proofs/fixed-depth/PROOF.md#eq-T1) has gain $\delta_d$ and full log exponent $p_d$ as in the [table](proofs/fixed-depth/PROOF.md#eq-T2) and [closed form](proofs/fixed-depth/PROOF.md#eq-T3). Both constants and the onset may depend on depth.

<a id="powers"></a>

## Powers on different bit lengths

Each entry is the gain $g$ in a wire power $1+g$. The parity columns use $t$ parity bits. The graph column uses $N=n^2$ adjacency bits. This comparison of powers gives no implication between the problems. The table omits log losses, which are specified below for the full bounds.

| $d$ | IPS parity | ScaleShift alone, parity | Zhou–Li Theorem 5.1, parity | Combined parity calculation | Directed reachability |
|---:|---:|---:|---:|---:|---:|
| 2 | 1/2 | 2/3 | 13/19 | 1 | 1 |
| 3 | 1/6 | 4/15 | 13/48 | 1/3 | 2/3 |
| 4 | 1/16 | 8/69 | 2/17 | 1/7 | 4/13 |
| 5 | 1/40 | 16/291 | 52/933 | 1/15 | 10/69 |
| 6 | 1/98 | 32/1197 | 104/3839 | 1/31 | 16/233 |
| 7 | 1/238 | 64/4851 | 16/1197 | 1/63 | 40/1197 |
| 8 | 1/576 | 128/19533 | 416/62663 | 1/127 | 64/3881 |
| 9 | 1/1392 | 256/78387 | 832/251481 | 1/255 | 160/19533 |
| 10 | 1/3362 | 512/314061 | 128/77507 | 1/511 | 1280/313549 |

[Impagliazzo, Paturi and Saks, SIAM Journal on Computing 26 (1997), Theorem 3 and Corollary 4, p. 703](https://cseweb.ucsd.edu/~paturi/myPapers/pubs/ImpagliazzoPaturiSaks_1997_siamjc.pdf#page=11) give the IPS column without a log loss. For $kt$ edges, $k\ge1$, their layered restriction leaves at least $\lfloor t/(4(11k)^{\nu_d-1})\rfloor$ free variables on a constant subcube. Parity cannot leave even one. In the graph problem setting the direct arc to one already makes a constant subcube of dimension $N-1$. The recurrence and the treatment of skips are given below.

[Zhou and Li, *ScaleShift*, arXiv:2612.00239v3, Theorems 4.1 and 5.1, equation (3) and Table 2](https://arxiv.org/pdf/2612.00239v3#page=6) allow arbitrary real weights and skips. Write $s_i,b_i$ as in [(P2)](proofs/fixed-depth/PROOF.md#eq-P2). Eliminating all the way to a single gate gives the standalone power gain $1/s_{d-1}$. Their full theorem uses $\Sigma_{d-1}=(77/130)2^d-1-(12/65)(-1/2)^{d-1}=s_{d-2}+(19/13)b_{d-2}$. For $d\ge3$ the bound is $\Omega(t^{1+1/\Sigma_{d-1}}/(\log t)^{15/2})$. At $d=2$ it is $\Omega(t^{32/19}/(\log t)^{32/19})$. Their theorem has constants independent of $d$. The graph theorem fixes $d$ first.

In their single-step estimate, a gate of fan-in $f\ge2$ at read degree at most $D$ has bounds with powers $q\sqrt D$ and $f q^2\sqrt D$, with additional powers of the logarithm. The theorem assumes at least 16 variables and independent survival at $1/t<q\le1/(80\ln t)$. [Lemma C.2](https://arxiv.org/pdf/2612.00239v3#page=19) accounts for outgoing occurrences and skips. Compare [(F5)](proofs/fixed-depth/PROOF.md#eq-F5) and [(F6)](proofs/fixed-depth/PROOF.md#eq-F6). Our proof closes positions to further allocations, selects row and column products, and keeps paths behind partial matchings. The powers overlap, while the probability laws and graph conditions differ.

### Derivation of the combined parity column

This column is a fixed-depth deduction from two preprints. Neither is cited as stating this combination. Let $S(k)$ be the number of hyperplanes needed to strictly cut every edge of the $k$-cube. [Wang and Zhang, arXiv:2612.20555v1, Theorem 1.1 (2)–(3)](https://arxiv.org/pdf/2612.20555v1#page=2) give $S(k)\ge k/(20\lfloor\log_3 k\rfloor+8)$. Combine this with [Zhou and Li, Lemma C.1](https://arxiv.org/pdf/2612.00239v3#page=19). For a depth-two parity circuit fix one input position and subtract the two output scores. The sign changes on every edge in the remaining $t-1$ bits. Direct skips cancel or add a constant. Only first gates reading that position can account for a change. Use each such gate's two hyperplanes at the two settings, perturbing off ties without changing finite tables. They strictly cut all edges. Summing over positions gives at least $t S(t-1)/2=\Omega(t^2/\log t)$ bottom wires. The argument also works for complemented parity.

For the logarithms put $L=\log_2 t$, $D=W/t\ge1$ and $r=d-2$. At step $i$ of Lemma C.2 let $t_i$ count remaining variables and $A_i=\max(1,10W_{\mathrm{in},i}/t_i)$ be its read scale. Use $t_i\gtrsim tD^{-s_i}L^{-\ell_i}$ and $A_i\lesssim D^{b_i}L^{u_i}$, with constants depending on $d$. Start at $(\ell_0,u_0)=(0,0)$ and update simultaneously by $(\ell+3u/2+8,\ell+u/2+7)$.

We may assume $D\le t^{1/(s_r+b_r)}$, since larger $D$ suffices. Take $q$ a small constant times $A_i^{-3/2}L^{-8}$. For $i<r$ the product $qt_i$ grows polynomially since $s_{i+1}\le s_r<s_r+b_r$. This gives the lower survival and survivor-count hypotheses. The upper bound on $q$ holds for large $t$. The multiple-hit cost divided by $qt_i$ is at most a constant times $L^8 A_i^{3/2}q$, small by choice of the constant. Lemma C.2 retains at least $0.3qt_i$ variables, keeps total wires at most $W$ and bounds the new bottom cost by $O(L^7WA_i^{1/2}q)$. Dividing by the surviving count gives the claimed update.

At depth two the slicing estimate gives $A_r\gtrsim t_r/L$, hence $D^{s_r+b_r}\gtrsim t/L^{\ell_r+u_r+1}$. The sums are $s_r+b_r=2^{r+1}-1$ and $\ell_r+u_r=15(2^r-1)$. This gives $g=1/(2^{d-1}-1)$ with log exponent $(15-13g)/2$. The first three losses are $1,16/3,46/7$. The [arithmetic check](checks/fixed-depth/comparators.py) computes all columns. The graph argument assumes no parity lower bound.

### Direction of a restriction

A two-state chain realizes $t$-bit parity on $2(t+1)$ vertices, swapping states on one and preserving them on zero. Each substituted adjacency bit is a literal or a constant, which can be absorbed without adding a wire or level. Conversely any accepting simple path fixes at most $n-1$ projected literals. A parity certificate must fix all $t$ bits. Thus any such projection has $t\le n-1$, even with repeated and complemented tests. At $t=\Theta(n)$ a parity power $1+g$ becomes $(1+g)/2$ in $N$. For example, $61/48$ becomes $61/96$. Even the combined parity column gives graph power at most one by this approach.

The graph already requires a read of each of $(n-2)(n-3)$ ordered distinct internal pairs. To see this for $u\ne v$, set just $1\to u$ and $v\to n$ present and vary $u\to v$. In the reverse direction a lower bound on the full graph function does not imply the same bound on a restriction. For uniform random adjacency bits, the direct and two-edge paths alone give failure probability at most $(1/2)(3/4)^{n-2}$. This distinguishes the exact question from an average-case one.

<a id="chen-tell"></a>

## The Chen–Tell bootstrapping criterion

[Chen and Tell, ECCC TR18-199, Theorem 2 and Corollary 3](https://eccc.weizmann.ac.il/report/2018/199/download/#page=3) give a sufficient condition for $\mathrm{NC}^1\ne\mathrm{TC}^0$. See also the [ITCS 2020 restatement, Appendix A.1, p. 70:47](https://drops.dagstuhl.de/storage/00lipics/lipics-vol151-itcs2020/LIPIcs.ITCS.2020.70/LIPIcs.ITCS.2020.70.pdf#page=47). Fix one problem $\Pi$ among balanced Boolean formula evaluation, the $S_5$ word problem and width-five directed layered connectivity. For every real $c>1$, there must be infinitely many constant integers $d$ at which depth-$d$ $\mathrm{TC}^0$ circuits require more than $t^{1+c^{-d}}$ wires for $\Pi$, with $t$ that problem's input length. [Definition 12](https://eccc.weizmann.ac.il/report/2018/199/download/#page=12) uses nonuniform unbounded fan-in real linear thresholds and counts wires.

Dense adjacency is a different input family. For instance, [Zhou and Li, Remark C.5](https://arxiv.org/pdf/2612.00239v3#page=23) encode one parity bit by the identity or a fixed transposition in $S_5$ with constant bit overhead. Realizing the compact product as a path query with a linear number of vertices instead incurs a quadratic number of adjacency bits. There is also an independent rate obstruction. The denominator in [(T3)](proofs/fixed-depth/PROOF.md#eq-T3) exceeds $80x^2$ for $d\ge5$, so $\delta_d<5\cdot2^{-d}$. At $c=3/2$ we have $\delta_d/c^{-d}<5(3/4)^d<1$ for every $d\ge6$. Finitely many favorable depths cannot suffice. The bound does not meet the criterion and gives no class separation.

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
- The proof of [simultaneous routing](proofs/fixed-depth/PROOF.md#eq-R4) adapts the independent-transversal argument of [King, arXiv:0911.1741, Lemma 8](https://arxiv.org/pdf/0911.1741#page=4). We minimize the number of representatives meeting a trial option while preserving earlier blocker sets. Here each option is the interior of a path. The avoidance estimate and the [bound after a second deletion](proofs/fixed-depth/PROOF.md#eq-R5) require the graph estimates of Sections 12–13.

## Limits of the comparison

The comparison concerns the precise functions, promises and costs stated above. It is not an exhaustive literature search or an independent check of every external proof. Recent work may be unindexed. Novelty remains unknown.
