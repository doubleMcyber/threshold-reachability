# A wire lower bound for directed reachability in depth-three threshold circuits

This is the mathematical text of the [preliminary report](../report/report.pdf), with the same statement and display numbers. See the [display crosswalk](CROSSWALK.md) for dependencies and [related work](../PRIORART.md) for the comparisons. One independent AI audit checked the depth-three argument. No human referee has checked the proof.

## 1. Model and results

Write $R_n$ for the indicator of a directed path from vertex $1$ to vertex $n$ in a graph on $\{1,\ldots,n\}$. All $N=n^2$ ordered adjacency entries, including loops, are inputs. All logarithms are base two unless written $\ln$. We use $[P]$ for the indicator of a proposition $P$.

A circuit is a finite nonuniform directed acyclic graph with one output. Each gate on Boolean signals $z_i$ returns $[b+\sum_i a_i z_i\ge 0]$, with $b,a_i\in\mathbb R$. There is no restriction on fan-in, fan-out, precision or margin. Raw inputs may enter any gate. Depth counts the largest number of gates on a path. The cost $W$ counts incoming occurrences at all gates, including the output. A signal used by two recipients costs two wires. The bias is free.

**Theorem 1.** There are absolute constants $c_*>0$ and $n_0$ such that for every integer $n\ge n_0$, every such circuit of depth at most three that agrees with $R_n$ on every input satisfies

<a id="eq-1"></a>

$$
W \ge c_*\,\frac{n^{10/3}}{(\log n)^{4/3}}
     = 2^{4/3} c_*\,\frac{N^{5/3}}{(\log N)^{4/3}} .
\tag{1}
$$

For each fixed $0<\delta<1/3$ this implies $W\ge n^{3+\delta}$ for all sufficiently large $n$, with the onset allowed to depend on $\delta$.

**A more precise statement.** Absorb constant gates into their recipients' biases, merge parallel incoming wires by adding their coefficients, and delete zero wires and unused gates. Repeat until stable. Every surviving nonoutput gate with only raw inputs is a *bottom gate*. Call every other nonoutput gate a *middle gate*. A middle gate has a gate predecessor and a successor. The depth bound forces every gate predecessor to be bottom and its only recipient to be the output. Bottom gates may feed the output directly.

In the pruned circuit, let $B$ count raw wires to bottom gates, $F$ bottom-to-middle wires and $M$ raw wires to middle gates. Keep these classes throughout subsequent input substitutions. In particular $B+M+F\le W$ for the original circuit. Each nonoutput gate has an incoming wire in one of these counts. For $n\ge3$ the direct arc and each arc of the path through vertex $2$ are essential, as seen by keeping just the other arcs of the chosen path. A constant or a bare input cannot suffice.

**Theorem 2.** There are absolute constants $c_1,c_2>0$ and $n_1$ such that for every integer $n\ge n_1$ and every depth-at-most-three circuit computing $R_n$ on every input, at least one of the following inequalities holds, with $L=\log n$.

<a id="eq-2"></a>

$$
B\ge c_1\frac{n^{7/2}}{L}
 \qquad\text{or}\qquad
 M+F\left(L+\frac{\sqrt B}{n}\right)\ge c_2\frac{n^4}{L^2}.
\tag{2}
$$

**Deduction of Theorem 1.** Put $T=n^{10/3}/L^{4/3}$. In the first case $W/T\ge c_1 n^{1/6}L^{1/3}$. In the second use $L\ge1$ to get

<a id="eq-2a"></a>

$$
M+F(L+\sqrt B/n)
 \le (W-B)(L+\sqrt B/n)
 \le LW+\frac{2W^{3/2}}{3\sqrt3\,n}.
\tag{2a}
$$

The arithmetic and geometric means of $B,(W-B)/2,(W-B)/2$ give the last inequality, including both endpoints. At least one summand on the right is at least $c_2n^4/(2L^2)$. Hence either $W\ge (c_2/2)n^4/L^3$ or $W\ge(3\sqrt3\,c_2/4)^{2/3}T$. The first of these divided by $T$ tends to infinity. This proves [(1)](#eq-1) since $\log N=2L$.

**Proof plan for Theorem 2.** Encode $m$ independent table bits with one fixed circuit. Choose an initial restriction independently of the table and pay to describe later choices that depend on it. At each address vary one logical bit, the pivot. The affected gates might depend on the address. We preserve all bottom gates reading the pivot across a whole grid at each setting. A single list of middle gates then suffices for all addresses. If both costs in [(2)](#eq-2) are small, the description of the table is too short.

## 2. A table inside a reachability instance

### 2.1 Scale and hypothesis

Set $C_0=2^{16}$ and take $r$ to be the largest power of two at most $n/(32C_0)$. Thus $r=\Theta(n)$. Put $\ell=\log r$, $m=r^2$ and $w=C_0r$. Work with sufficiently large $r$. We will rule out the simultaneous bounds

<a id="eq-3"></a>

$$
B\le c\frac{r^{7/2}}{\ell},
 \qquad
 M+F\left(\ell+\frac{\sqrt B}{r}\right)\le c\frac{r^4}{\ell^2}
\tag{3}
$$

for a small absolute $c>0$. We may take $c\le1$. There are at most $B+M+F$ nonoutput gates, so [(3)](#eq-3) allows $O(\ell)$ bits per gate index. All constants in the estimates below can be taken uniformly for $0<c\le1$.

Use an $r$ by $r$ data array $X$, an $r$ by $r$ pivot array $Y$ and two $w$ by $w$ selector arrays $U,V$. The entries of $X$ are independent fair bits. A cell $d=(d_1,d_2)$ of $Y$ holds the pivot $y$. We compare $y=0$ and $y=1$ with the same setting of every other logical bit. The other cells of $Y$ are *decoys*, bits that can affect circuit scores without changing the graph answer.

### 2.2 Two trees of switches

Use a complete binary tree with $r$ leaves on each side of $X$. Each of its $\ell$ levels of parents forms one group, so there are $2\ell$ groups. A word consists of all the switch bits in a group. Different parents have disjoint switches. At a level with $b$ parents, use these rules.

- At a late level, $b\ge r^{7/8}$, each parent follows one switch bit.
- At an early level, $b<r^{7/8}$, put $k=\lceil r^{15/16}/b\rceil$. Each parent uses two $k$-bit strings $a,t$ and takes child $a\cdot t$ modulo two.

A branching program computes each inner product using two parity states. Start at zero. At stage $i$ test $a_i$ in the current state. A zero advances unchanged. A one leads to a test of $t_i$, whose result is added modulo two to the state before advancing. After the last stage take the child indicated by the state. There are at most $4k$ binary tests per parent. Each bit is tested at most twice, once per state, and each test uses a complementary pair of literals. Since $bk\le r^{15/16}+b$, the early levels of one tree use at most $4\ell(r^{15/16}+r^{7/8})=o(r)$ tests. The late ones use fewer than $r$. For large $r$ there are at most $5r$ tests per side, and the total length of all switch words is $O(r)$.

### 2.3 Placing the tests

Give each left test a distinct row in $U$ and two distinct outcome columns, neither used by another test. Put the two complementary literals in these cells, called *live*. The rectangle of all selected rows times all selected columns has zero in every other cell. Cells outside this rectangle are decoys. Enter the row of the root test. Each outcome column has one fixed link to the next test row or, at a leaf, to a data row. Links between the two test layers run in the opposite direction to the array arcs. An unused row cannot be entered and an unused column has no exit. Thus a successful traversal follows the prescribed tests, even when decoys are present.

Use $V$ for the right tree, reversing all its arcs and links, with its leaves at the data columns. A column can reach the right root exactly when that root would reach the column in the forward program. This follows by reversing a path, even if parity states have several predecessors. We use the forward row and column names for both layouts.

Make two branches, one for each $h\in\{0,1\}$, disjoint apart from the source and sink. In branch $h$ enter row $d_1$ of a two-layer test with arcs $[Y_{ij}=h]$ and allow an exit only at column $d_2$. From there go through a vertex used only by this branch to the left root. Use the two selectors just described with the arcs $[X_{ij}=h]$ between them and link the reversed right root to the sink. Corresponding selector cells in the two branches carry the same values. The copies of $X,Y$ have the indicated opposite polarities. Including the terminals there are at most $8w+8r+4\le n$ vertices. Pad by isolated vertices and leave all unspecified arcs absent. Directed cycles are allowed in the graph.

At each gate merge coefficients on corresponding raw cells before choosing positions, words or links. For either complemented array the two copies give $\alpha_1 z+\alpha_0(1-z)=\alpha_0+(\alpha_1-\alpha_0)z$. The selectors simply add coefficients. The entry, exit and link arcs occupy different ordered pairs and will be constants after placement. Across bottom gates the number of nonzero incidences on the four arrays is at most $B$. Direct middle incidences cost at most $M$. Later substitutions can only reduce these supports.

### 2.4 The score difference

Give each group two whole words, the reference and an alternative. A query $e\in\{0,1\}^{2\ell}$ chooses one of the two at every group. All $m$ combinations are available. Let $x_e$ be the entry of $X$ selected by the logical paths. Some cells may occur several times and others may be missed. The test on $Y$ passes only in branch $h=y$, and that branch succeeds exactly when $x_e=h$. Thus the output is $[x_e=y]$. If $S_y(e)$ is the output score including bias, then

<a id="eq-4"></a>

$$
x_e=[\,S_1(e)-S_0(e)>0\,].
\tag{4}
$$

For a fixed query one score is nonnegative and the other strictly negative. Identical signals cancel with any real output weights. We will transmit the data at the missed cells separately.

## 3. Controlling weighted sums of decoys

### 3.1 A law shared by many gates

Consider a finite collection of decoy bits $D_i$ and a finite set of gates $g$ with coefficients $a_{gi}$. Assign amplitudes $\lambda_{gi}\ge0$, zero at nonincidences, with $\sum_g\lambda_{gi}^2\le1$ for every position $i$. Ignore positions not used as decoys. Take independent $Z_g$ uniform on $[-1,1]$. Given the shifts $Z$, sample the bits independently with

<a id="eq-4a"></a>

$$
\Pr(D_i=1\mid Z)=f\left(\sum_g\operatorname{sgn}(a_{gi})\lambda_{gi}Z_g\right),
 \qquad f(x)=\frac12+\frac{x}{4(1+|x|)} .
\tag{4a}
$$

Take $\operatorname{sgn}(0)=0$. Mixing over the shifts can introduce dependence among the bits.

**Interval estimate.** Fix a gate $g$. Suppose that on a set of decoys $E$ we have $|a_{gi}|\ge v>0$ and $\Lambda=\sum_{i\in E}\lambda_{gi}>0$. If an interval $I$ of length at most a fixed multiple of $v$ is chosen independently of this collection's shifts and bits, then

<a id="eq-5"></a>

$$
\Pr\left(\sum_i a_{gi}D_i\in I\right)\le C/\Lambda .
\tag{5}
$$

The constant may depend on the fixed multiple. The same assertion holds after fixing independent background information in the applicable conditional law.

Reflect the bits at negative coefficients and translate $I$. Discard zero coefficients. Since $f(-x)=1-f(x)$, conditional on the other shifts the new probabilities are $f(c_i+\lambda_{gi}z)$, where $z=Z_g$. The independent centered shifts and the column bound give $\mathbb E c_i^2\le1/3$. For $|z|\le1$ the probability derivatives are at least $\lambda_{gi}/(4(2+|c_i|)^2)$.

Write $T$ for the reflected sum. First take $I=[t-v,t)$. Differentiate the sum of the probabilities of $T\ge t-v$ and $T\ge t$ with respect to $z$. By the product rule each bit contributes its probability derivative times the expected increase of the sum of these two indicators when that bit is forced from zero to one. All contributions are nonnegative. For a specified bit in $E$, fix the other bits. If the sum with bit zero lies in $I$, raising it crosses $t$. If the sum with bit one lies in $I$, lowering it takes the sum strictly below $t-v$. Thus the increase dominates the probability of $I$ for these fixed other bits. Averaging preserves this inequality.

Integrate against $dz/2$ on $[-1,1]$. The sum of the two tails changes by at most two. With $Z_{-g}$ denoting the other shifts, Cauchy's inequality gives

<a id="eq-5a"></a>

$$
\Pr(T\in I\mid Z_{-g})
 \le\frac{4}{\sum_{i\in E}\lambda_{gi}/(2+|c_i|)^2}
 \le\frac{4\sum_{i\in E}\lambda_{gi}(2+|c_i|)^2}{\Lambda^2}.
\tag{5a}
$$

Average using the second moments of the $c_i$ to obtain [(5)](#eq-5). A bounded number of half-open intervals covers the allowed widths, including closed endpoints. No decoy value in this collection has been exposed to choose the interval.

**A second estimate.** If $h$ decoys have magnitude at least $v$, the probability is also $O(1/\sqrt h)$, even for zero amplitudes and with all shifts fixed. In this version the interval may be fixed given the shifts, before sampling the bits. To see it, write a bit with success probability $p\in[1/4,3/4]$ as an equal mixture of a fair bit and one with probability $2p-1/2$. Use independent mixture choices. By variance, fewer than $h/4$ fair components occur with probability at most $4/h$.

Otherwise condition on all remaining bits and reflect negative signs. Among the $h'$ fair bits the subsets whose sums lie in a given half-open interval of width $v$ form an antichain. For the Littlewood-Offord antichain argument see Erdős [Theorem 1, p. 898](https://www.renyi.hu/~p_erdos/1945-04.pdf). For the permutation count see the proof of Sperner's theorem [Theorem 12.1, pp. 75–76](https://page.math.tu-berlin.de/~felsner/Lehre/DSI25/Skript-v2025.pdf). A chain obtained by adding the elements in random permutation order visits a given $j$-set with probability $1/\binom{h'}{j}$ and visits at most one member of the antichain. Thus the fraction of subsets in it is bounded by the central binomial mass. For $h'=2j$ this mass is $\prod_{i=1}^j(1-1/(2i))\le1/\sqrt{j+1}$, by taking logarithms and bounding the harmonic sum from below. The next odd size has no larger central mass. A constant cover again handles endpoints and fixed multiples of $v$.

## 4. Choosing the pivot and the layout

### 4.1 Allocating amplitudes on the pivot array

Put

<a id="eq-5b"></a>

$$
\Delta=32(\ell^2+B/m),\qquad A=m/\Delta .
\tag{5b}
$$

Process bottom gates in a fixed order. A position closes to new assignments when its load, the sum of squared amplitudes there, reaches $1/2$. For a gate with $u$ nonzero coefficients on $Y$, visit its still-open positions in decreasing order of magnitude, with fixed tie breaks. At available rank $h$ assign

<a id="eq-5c"></a>

$$
\lambda_{gi}^2=\min\left\{\frac14,\frac{\sqrt{u/h}}{\Delta}\right\}.
\tag{5c}
$$

The load stays below one. Each gate adds at most $(\sqrt u/\Delta)\sum_{h\le u}h^{-1/2}\le2u/\Delta$ in total. At most $4B/\Delta$ cells close. Exclude them and the at most $B/\Delta$ cells read by more than $\Delta$ bottom gates. At least $m-5B/\Delta\ge27m/32$ cells remain. Draw $d$ uniformly among them. *Every other cell* receives a decoy under [(4a)](#eq-4a), including cells closed or excluded for high readership.

Fix a gate before drawing $d$. At each $d$ where its coefficient is nonzero let $v_d$ be its magnitude and $I_d$ an interval of length $O(v_d)$ chosen independently of the remaining $Y$ shifts and bits conditional on $d$. Write $T_d$ for the gate's remaining $Y$ sum. Then

<a id="eq-6"></a>

$$
\Pr\bigl(d\text{ occurs at the gate and }T_d\in I_d\bigr)
 =O(\sqrt{\Delta}/m).
\tag{6}
$$

This probability includes the choice of $d$. If $d$ is at available rank $h\ge2$, all $h-1$ earlier positions are decoys, even those closed later. Their magnitudes are at least $v_d$ and each amplitude is at least $\min(1/2,(u/h)^{1/4}/\sqrt{\Delta})$. By [(5)](#eq-5) the conditional charge is at most

<a id="eq-6a"></a>

$$
C\left(\frac1h+\frac{\sqrt{\Delta}}{u^{1/4}h^{3/4}}\right).
\tag{6a}
$$

Use one at rank one. For $u>0$, sum over all ranks through $u$ using $\sum_{h\le u}h^{-3/4}\le4u^{1/4}$. This costs $O(\log(2m)+\sqrt\Delta)=O(\sqrt\Delta)$ before division by at least $m/2$ eligible positions. When $u=0$ the cost is zero. The background used to choose the center may have a different law at each $d$. For a gate reading a single position, the conditional probability of changing at that particular pivot can be one.

### 4.2 A separate allocation for the selectors

Given $d$, at most $\Delta$ bottom gates read it. Make a fresh allocation on $U,V$ together, only for these readers. Use the same closing rule and order by magnitude among available positions. Give rank $h$ squared amplitude

<a id="eq-7"></a>

$$
\lambda_{gi}^2=\min\left\{\frac14,\frac{A}{100\ell h}\right\}.
\tag{7}
$$

The harmonic sum through $2w^2$ is at most $4\ell$ for large $r$. The total added per gate is at most $A/25$, so at most $2\Delta A/25=2m/25$ cells close. A closed cell cannot be live, but if it lies outside the programmed rectangles it still receives a decoy. All rankings precede placement.

**Order of choices.** Choose $d$, then the selector allocation and layout using $d$ and no $Y$ values. Use independent shifts and sampling randomness for the two collections of decoys conditional on $d$ and the layout. The $Y$ law depends only on $d$ once the circuit is fixed. Draw one independent uniform reference word per group independently of these variables. The circuit, layout, pivot identity, sampled decoy bits and reference words are shared information independent of $X$. The continuous shifts need not be shared. We will define a list of gates from the environment and $X$ before inspecting any reference word. Alternative words may depend on $X$ and will be transmitted. We will use [(6)](#eq-6) for changes at the reference only.

### 4.3 Placement probabilities

On either side more than $3w/4$ rows have at most $w/4$ closed cells. Otherwise the closure count would be at least $w^2/16>2m/25$. Choose all test rows uniformly without replacement from these eligible rows. In a fixed test order draw the two outcome columns sequentially, each uniformly from unused columns still open in its row. Assign the outcomes in draw order. There are always at least $3w/4-10r\ge w/2$ choices. The two sides use independent layouts given $d$.

Given the rows, at most two draws can make a particular position live. A specified position is live with probability $O(1/r)$. A pair on distinct rows of one side, or on opposite sides, is jointly live with probability $O(1/r^2)$ by the sequential conditional bounds. Two live positions on the same row of one side belong to the same group.

**Rectangle estimate.** For a fixed list of $H\ge1$ *distinct* cells of the combined selectors chosen before placement, uniformly given $d$,

<a id="eq-7a"></a>

$$
\Pr(\text{at least }H/2\text{ listed cells are in the rectangles})
 \le C\exp(-c_0\sqrt H)
\tag{7a}
$$

for absolute $C,c_0>0$. Count the two sides separately. Any $j$ specified rows are included with probability at most $(10r/w)^j$ by assigning them to distinct draws among at most $5r$ per side. Conditional on the rows, the analogous bound for $j$ columns is $(20r/w)^j$. Each draw used in these estimates has at least $w/2$ choices.

A row with $b>\sqrt H$ listed cells has at least $b/4$ of their columns selected with probability at most $2^b(20r/w)^{b/4}$. Since $2(20r/w)^{1/4}<1$, a union over at most $\sqrt H$ heavy rows costs $O(\exp(-c_0\sqrt H))$ after adjusting $c_0$. Otherwise the heavy rows account for at most $H/4$ cells in the rectangles. For lighter rows let $b_i\le\sqrt H$ be their counts and $E_i$ their selection indicators. Expand the product in the indicators with nonnegative coefficients, then use convexity on $[0,1]$ to get

<a id="eq-7b"></a>

$$
\begin{aligned}
 \mathbb E\exp\left(\sum_i b_i E_i/\sqrt H\right)
 &\le\prod_i\left(1+\frac{10r}{w}\bigl(\exp(b_i/\sqrt H)-1\bigr)\right)\\
 &\le\exp\left(\frac{10r}{w}(\exp(1)-1)\sqrt H\right).
\end{aligned}
\tag{7b}
$$

Markov's inequality at $\sum_i b_i E_i\ge H/4$ finishes [(7a)](#eq-7a). The row indicators need not be independent. Every application below uses a prefix of a merged support fixed before placement. Repeating a single cell $H$ times would invalidate the argument.

## 5. Which pivot readers need special treatment?

For fixed layout, data, decoys and pivot setting, write the score of a bottom gate in the concatenated switch word $z$ as

<a id="eq-7c"></a>

$$
b_g(y)+c_g\cdot(z-\tfrac12\mathbf 1).
\tag{7c}
$$

Here $c_g$ contains the merged literal coefficients. Among the readers of $d$, mark $g$ if $c_g\ne0$ and $|b_g(y)|\le\ell^2\|c_g\|_2$ for at least one $y$. Call the marked set $\mathcal H$. Form it before inspecting the reference words. It can depend on $X$ and both collections of decoys.

For one pivot reader, conditional on $d$, $X$ and any $Y$ background, we claim

<a id="eq-8"></a>

$$
\Pr(g\in\mathcal H)\le C\ell^4\left(\frac1r+\frac1{\sqrt{rA}}\right)
\tag{8}
$$

over the layout and selector decoys. Use the available order of [(7)](#eq-7). Positions skipped before $g$ are closed and cannot be live. Put $h_0=\lceil C_1\ell^2\rceil$. A live hit in the first $h_0$ positions costs $O(h_0/r)$, covering shorter lists too. Except on an event of probability at most $r^{-4}$, every prefix of length $h\ge h_0$ contains at least $h/2$ decoys. Indeed, apply [(7a)](#eq-7a) to at most $2w^2$ prefixes, taking $c_0\sqrt{C_1}>7\ln 2$. This bound is per gate.

On the remaining placements, for $h=h_0,2h_0,4h_0,\ldots$ below the list length, consider the ranks following $h$ through $2h$ or the end. Write $v_h$ for the magnitude at rank $h$ and $N_h$ for the number of live entries in the following block. Each switch has at most four live occurrences after tying the branches. By Cauchy's inequality their signed coefficients in this block give a vector of squared norm at most $4v_h^2 N_h$. The sum of the block norms bounds $\|c_g\|_2$. For fixed $y$ the interval in the selector decoy sum needed for a mark can therefore be covered by consecutive pieces of lengths $4\ell^2 v_h\sqrt{N_h}$ over nonempty live blocks. If all are empty the slope is zero. The centers use only placement and nonselector information, with no selector shifts or decoy values.

The prefix decoys have magnitude at least $v_h$ and total amplitude at least a constant times $\min(h,\sqrt{hA/\ell})$ by [(7)](#eq-7). Cover the block's piece with $O(\ell^2\sqrt{N_h})$ intervals of width $v_h$ when $N_h>0$. Applying [(5)](#eq-5) bounds its charge by

<a id="eq-8a"></a>

$$
C\ell^2\sqrt{N_h}\max\left(\frac1h,\sqrt{\frac{\ell}{hA}}\right).
\tag{8a}
$$

Drop the good-placement indicators against this nonnegative bound. The live marginals imply

<a id="eq-8b"></a>

$$
\mathbb E\sqrt{N_h}\le\min(\mathbb E N_h,\sqrt{\mathbb E N_h})
 \le C\min(h/r,\sqrt{h/r}).
\tag{8b}
$$

Use the first estimate against $1/h$ and the second against $\sqrt{\ell/(hA)}$. Sum over $O(\ell)$ blocks and both values of $y$, adding the two exceptional placement costs. This proves [(8)](#eq-8).

Under [(3)](#eq-3), $\Delta=O(r^{3/2})$. Hence

<a id="eq-8c"></a>

$$
\mathbb E|\mathcal H|\le C\ell^4
 \left(\frac{\Delta}{r}+\frac{\Delta^{3/2}}{r^{3/2}}\right)
 =O(r^{3/4}\ell^4).
\tag{8c}
$$

If $|\mathcal H|>r^{13/16}$ we will use a raw encoding. Markov bounds this probability by $O(\ell^4r^{-1/16})=o(1)$.

## 6. Preserving every pivot reader across the grid

Fix the environment before word exposure, including $X$ and $\mathcal H$, with $s=|\mathcal H|\le r^{13/16}$. The reference words are still independent and uniform. For each group of $p$ switches and each marked gate, order the $2^p$ words by increasing contribution to that gate, breaking ties lexicographically. Take $K=r^{12}$. At zero-based rank $i$, record the integer $\lfloor Ki/2^p\rfloor$. The vector $R$ of these bins for one group uses at most

<a id="eq-8d"></a>

$$
B_0=12\ell s\ \text{ bits},\qquad K=r^{12}.
\tag{8d}
$$

The records will guide the choice of alternatives. They are never supplied to the decoder.

We need a joint law of two words per group. Both words must have the same record. Conditional on the record, each separately must be uniform among all words having that record. Different groups use independent pairs in the fixed environment. We first prove that any such coupling, using records with their uniform-word probabilities, preserves all pivot readers across the grid with probability $1-o(1)$, separately at each $y$. The next section constructs a coupling with good coverage as well.

**Unmarked readers.** Mixing over records gives a uniform word for either option. At any one fixed query $e$ the chosen bits are therefore independent and fair. For a reader with nonzero slope $c_g$, the centered score has moment generating function

<a id="eq-8e"></a>

$$
\prod_i\cosh(t c_{gi}/2)\le\exp(t^2\|c_g\|_2^2/8).
\tag{8e}
$$

This follows by comparing the power series for $\cosh x$ and $\exp(x^2/2)$. For an unmarked reader the center has magnitude greater than $\ell^2\|c_g\|_2$ at each $y$. Apply the exponential bound with $|t|=4\ell^2/\|c_g\|_2$. The probability of disagreeing with the sign test at the center is at most $2\exp(-2\ell^4)$. A zero slope gives no variation. A union over at most $2m\Delta$ tests costs $o(1)$.

**Marked readers.** For fixed $e,y$ replace reference groups by the indicated words one at a time. Fix both words in every other group. Acceptance is a suffix in the current group's order for the gate, including an entire tied block at equality. A change requires the reference to lie in the unique bin split by the cutoff, if there is one. The reference is uniform *before conditioning on its own record*. If $2^p\ge K$ the bin has size at most $\lceil2^p/K\rceil$, so this probability is at most $2/K$. Otherwise occupied bins are singletons. The partner lies in the same bin. Independence between groups justifies fixing the others. The union bound is at most $2ms(2\ell)(2/K)=o(1)$.

Thus with probability $1-o(1)$ each pivot reader gives its reference answer for every query at each fixed $y$. Call this event *preservation*. The two answers for different $y$ may differ. The proof neither rounds scores nor assumes that distinct queries are independent.

## 7. Routing almost all addresses

### 7.1 Average bias at a level

In one group with $b$ parents let $Z_i$ be the child bit of parent $i$ under a uniform word. In this section $Z_i$ denotes a child bit, distinct from the earlier decoy shifts. Set $Z_{<i}=(Z_1,\ldots,Z_{i-1})$ and

<a id="eq-8f"></a>

$$
\eta_i=\mathbb E\left|\Pr(Z_i=1\mid R,Z_{<i})-\frac12\right|.
\tag{8f}
$$

We show that $b^{-1}\sum_i\eta_i=o(1/\ell)$ uniformly over the levels and the allowed fixed environments. The estimate is an average over parents and records.

For a finite law $P$ write $H_2(P)=-\sum_x P(x)\log P(x)$, omitting zero terms. Conditional entropy is the corresponding conditional-law average. Factoring a joint probability gives the chain rule. Comparing with the uniform law gives the support-size upper bound, since $\sum_x P(x)\log(P(x)/Q(x))\ge0$ follows from $\ln u\le u-1$ applied to $Q(x)/P(x)$. By the chain rule observing $R$ can lower entropy by at most $B_0$. For binary entropy $h_2$, differentiating twice and using equality and equal first derivatives at $1/2$ gives $1-h_2(p)\ge2(p-1/2)^2$, including endpoints by continuity.

At a late level the child bits are initially independent fair bits. Their conditional entropy deficits sum to $b-H_2(Z\mid R)\le B_0$. The binary inequality and Cauchy's inequality give

<a id="eq-8g"></a>

$$
\frac1b\sum_i\eta_i\le\sqrt{\frac{B_0}{2b}}
 \le\sqrt{6\ell}\,r^{-1/32}=o(1/\ell)
\tag{8g}
$$

because $b\ge r^{7/8}$ and $s\le r^{13/16}$.

### 7.2 A short description of the second halves

At an early level write $U=(U_i)_{i=1}^b$ and $V=(V_i)_{i=1}^b$ for the first and second $k$-bit strings of the inner products, temporarily reusing the selector names. Before observing the record all these strings are independent and uniform. We approximate $R$ using $U$ and a short tag of $V$ alone.

For each marked gate, order all $V$ by their part of the affine contribution, resolving ties lexicographically on the $V$ coordinates in their original order. For any fixed $U$ the full bin is nondecreasing in that order. The $U$ contribution is constant, and in a tie the first differing coordinate still belongs to $V$ even when the two halves interleave. Set $J=r^{24}$. At zero-based rank $j$ take the tag $\lfloor Jj/2^{bk}\rfloor$. Given $U$, use a fixed representative for each gate's tag to estimate its full bin. At most $K-1$ transitions are possible in the bin sequence. A tag containing a transition has probability at most $2/J$ if $2^{bk}\ge J$, and otherwise every occupied tag is a singleton. For the vector $T$ of tags and the resulting estimate $\widehat R$,

<a id="eq-8h"></a>

$$
\log|\operatorname{range} T|\le B_1=24\ell s,
 \qquad \Pr(\widehat R\ne R)\le\varepsilon=2s/r^{12}.
\tag{8h}
$$

This union bound holds for every $U$. The representatives need not be consistent across gates. The estimate need not describe a realizable record.

### 7.3 Predicting a child bit

The best $\{-1,1\}$ prediction of $(-1)^{Z_i}$ given $R,Z_{<i}$ has correlation $2\eta_i$, by taking the sign of the conditional mean. A predictor given $U,T,V_{<i}$ can compute $Z_{<i}$ and simulate this rule with $\widehat R$, extending the rule arbitrarily on impossible transcripts. Its correlation is at least $2\eta_i-2\varepsilon$, since an erroneous estimate can change the product by at most two. We compare correlations in the original law, without conditioning on successful estimation.

Fix $T,V_{<i}$ of positive probability. The conditional law $P$ of $V_i$ is independent of all $U$ bits, which remain uniform since the conditioning uses $V$ alone. Let $D(P)=k-H_2(P)$. Write $\beta$ for the mass of atoms of $P$ greater than $2^{-k/2}$. There are at most $2^{k/2}$ of them. Revealing membership in this set costs at most one bit, so

<a id="eq-8i"></a>

$$
H_2(P)\le1+\beta k/2+(1-\beta)k,
 \qquad \beta\le\frac{2(D(P)+1)}{k}.
\tag{8i}
$$

The heavy contribution to correlation is at most $\beta$. For the remaining subdistribution $p_v$, orthogonality on the binary cube gives

<a id="eq-8j"></a>

$$
\mathbb E_{U_i}\left(\sum_v p_v(-1)^{U_i\cdot v}\right)^2
 =\sum_v p_v^2\le 2^{-k/2}.
\tag{8j}
$$

For different indices flip a coordinate of $U_i$ on which the indices differ to cancel the corresponding cross term. Cauchy's inequality bounds the expected absolute contribution by $2^{-k/4}$. The other $U$ strings give no further information about $V_i$.

The chain rule gives $\sum_i\mathbb E D(P)=bk-H_2(V\mid T)\le B_1$, using the conditional law at each $i$. Combining the predictor bounds yields

<a id="eq-8k"></a>

$$
\frac1b\sum_i 2\eta_i
 \le\frac{2(B_1+b)}{bk}+2^{-k/4}+2\varepsilon=o(1/\ell).
\tag{8k}
$$

Indeed $bk\ge r^{15/16}$, $b<r^{7/8}$ and $k\ge r^{1/16}$. Thus $B_1/(bk)=O(\ell r^{-1/8})$. This is the only inner-product estimate needed.

### 7.4 Pairing the options

Fix a positive-probability record class. Couple the conditional child vector to a fair vector $Q$ using independent uniform numbers on $[0,1]$, one per parent. At $i$ compare the same number with the conditional probability of a one given the record and earlier children, and with $1/2$ for the fair bit. This gives the required child law and a uniform $Q$ conditional on the record. Complete the switch word uniformly among the words having these children in the class. The word is uniform in the class because each set of words with the same children was selected with probability proportional to its size. Averaged over the record, the expected Hamming distance to $Q$ is $\sum_i\eta_i$.

Now draw $Q$ uniformly. Use the conditional word law just obtained at $Q$ for one word and at the bitwise complement of $Q$ for the other, with the same record. Both words are uniform in the class. Whenever their children agree at a coordinate, at least one child differs from its corresponding fair bit. Thus the expected number of agreeing parents, averaged over the record, is at most $2\sum_i\eta_i$. The class probabilities are those of a uniform word. The first marginal is exactly the uniform reference law, so an already drawn reference can be retained by sampling the second word from this finite joint law conditional on the first. Do so independently in each group. This implements the coupling required for preservation.

**Coverage.** A leaf is certainly attainable if the two options disagree at every parent on its path. A path uses only one parent at a level, so one choice of the whole word at that level suffices. A parent in a level of $b$ parents accounts for a fraction $1/b$ of the leaves. By [(8g)](#eq-8g) and [(8k)](#eq-8k) the expected fraction lost is bounded by the sum over $\ell$ levels of $2\sum_i\eta_i/b$, which is $o(1)$ on each side. Every attainable pair is available because the two trees have separate groups. The expected fraction of missed cells is therefore $o(1)$. This calculation precedes any conditioning on preservation.

## 8. Describing the signals that survive

### 8.1 Bottom gates

List all readers of $d$. For every other bottom gate, list it if it touches live cells of at least two groups and can vary over *arbitrary* switch words at the given placement, data and decoys. This test can be applied before exposing the words. It includes choices never used.

Fix one such nonreader with $u$ nonzero selector positions before programming. We claim

<a id="eq-9"></a>

$$
\Pr(\text{the nonreader is listed})=O(u/r^{3/2}).
\tag{9}
$$

Order the $u$ cells in decreasing magnitude before placement, ignoring closures. Fix $d,X$ and the $Y$ background. Given the placement, variation requires the selector decoy sum to lie in an interval of length at most the sum of the live magnitudes. Indeed the range of the live part cannot exceed that sum, even when literals are tied. Cover the interval by consecutive pieces of the individual live lengths. These centers use no selector shifts or decoy values.

For the piece of rank $j$ to contribute, that position and a position of another group must be live. They use distinct rows or opposite sides. The marginal bound and a union over other cells give probability $O(\min(1/r,u/r^2))$. Except with probability at most $r^{-4}$, every prefix of size $j>h_0$ has at least $j/2$ decoys by [(7a)](#eq-7a). Fix the layout and the selector shifts. These decoys have magnitude at least the $j$th magnitude, so the fair-bit estimate bounds the charge for that piece by $O(1/\sqrt j)$. At the smaller ranks charge one. Removing the good-placement indicators against these upper bounds gives, for $u>0$,

<a id="eq-9a"></a>

$$
C\min(1/r,u/r^2)(h_0+\sqrt u)+O(r^{-4})
 \le C' u/r^{3/2}.
\tag{9a}
$$

For $u\le r$ use $h_0+\sqrt u=O(\sqrt r)$ with the second term in the minimum. For $u\ge r$ use $h_0+\sqrt u=O(\sqrt u)$ and $\sqrt u\le u/\sqrt r$ with the first. If $u=0$ listing is impossible. This proves [(9)](#eq-9). Summing, the expected bottom list size is at most $\Delta+O(B/r^{3/2})$.

Once both words per group are known, the only unknown part of a bottom score is the offset contributed by $X$, constant over the $2m$ pairs $(e,y)$. In decreasing order of known contribution, breaking ties consistently, the accepting set is a prefix, including a whole tied block at its boundary. Its length from $0$ to $2m$ and the gate index cost $O(\ell)$ bits. An unlisted gate is independent of $y$ and is constant or depends on just one group's binary option. Its value is then affine in $e$, of the form $t_0+(t_1-t_0)e_i$ for some fixed $t_0,t_1\in\{0,1\}$ once $X$ and the words are fixed. This holds even if the words were chosen using $X$.

### 8.2 Counting middle recipients at a single address

On every trial let $\mathcal I$ consist of the middle gates with a direct pivot wire or with an incoming bottom gate that changes as $y$ flips at the all-reference query. A direct raw wire can select at most one $d$, so it costs at most $2/m$ in expectation. A fixed bottom sender can change only with a nonzero pivot coefficient $a$, when the rest of the score lies between $0$ and $-a$, with appropriate endpoints. As an interval in the remaining $Y$ sum, it has width $|a|$. Its center may depend on $d,X$, the layout, selector decoys and reference words. They are independent of the remaining $Y$ randomness conditional on $d$. Use [(6)](#eq-6) once per receiving occurrence to obtain

<a id="eq-10"></a>

$$
\mathbb E|\mathcal I|\le 2M/m+C F\sqrt\Delta/m.
\tag{10}
$$

This estimate precedes any conditioning on marks, alternatives or success. A single sender may affect many recipients, all of which are charged.

On preservation, a pivot reader that agrees between the two settings at the reference also agrees at every query. Nonreaders cannot change with $y$ at a fixed query. Every middle gate outside $\mathcal I$ therefore cancels in [(4)](#eq-4) throughout the grid. A one-query estimate by itself would not suffice.

### 8.3 Encoding the listed middle gates

For a listed middle gate and fixed $y$, the recorded bottom tables and the direct inputs other than $X$ are known. Direct data terms contribute an unknown constant. Unlisted bottoms contribute unknown affine functions of $e$. Thus with $p=2\ell+1$, a known function $b(e)$ and a parameter $a\in\mathbb R^p$, the $m$ tests have the form

<a id="eq-10a"></a>

$$
b(e)+a\cdot(1,e)\ge0,\qquad e\in\{0,1\}^{2\ell}.
\tag{10a}
$$

There are at most $(m+1)^p$ possible Boolean tables. To see this, increase the constant coordinate slightly for any realized table. A positive amount smaller than every absolute negative score suffices, and any positive amount works if none are negative. The signs are now strict. We can count the regions of the $m$ hyperplanes in the $p$-dimensional parameter space.

For the recurrence and the general-position count see Stanley [Lemma 2.1, p. 14, and Proposition 2.4, p. 21](https://www.cis.upenn.edu/~cis6100/sp06stanley.pdf). The following upper bound also covers degeneracies. A new hyperplane creates one extra region per old region it splits. The regions are convex, so their intersections in the new plane give at most the number of regions of the earlier arrangement restricted to that plane. Coincident or redundant planes cannot increase the maximum. Starting from one region for no planes or dimension zero, induction and the binomial recurrence bound the total by $\sum_{j=0}^p\binom mj$. This is at most $(m+1)^p$ by encoding a subset by its increasing positive indices padded with zeros.

For fixed previous fields, order the possible tables lexicographically. The gate index and both table indices, one per $y$, cost $O(\ell^2)$ bits in total. This counts finite sets. It imposes no algorithm for computing with arbitrary real numbers and no margin bound.

## 9. Decoding and the contradiction

**The message.** The shared information consists of the fixed circuit and the initial choices, including the reference words, independent of $X$. When the mark bound or preservation fails, send a flag and all $m$ bits. This branch costs $o(m)$ in expectation by [(8c)](#eq-8c) and the preservation proof. Otherwise use the other flag and send the following fields.

1. Send the alternative word in every group, $O(r)$ bits in all. The decoder can now compute the two paths at every query.
2. Send the true data bits at all missed cells in lexicographic order. The set of these cells is known from the words. Their expected number on this branch, counted as zero on failure, is $o(m)$ by the coverage argument.
3. Send the bottom list with indices and prefix lengths, then the middle list with indices and the two table identifiers per gate. Use fixed-width counts before the lists and fixed-width fields padded to the stated lengths.

The decoder needs neither the marked set nor any bin or tag. For a represented cell take the first query reaching it. In the output score difference the bias cancels, as do direct raw terms other than the known pivot term. Direct unlisted bottom gates are unchanged. Middle gates outside $\mathcal I$ cancel by preservation. Every remaining difference is given by a transmitted table. Equation [(4)](#eq-4) now recovers the cell. Every valid message determines the entire table for fixed shared information.

**Length.** Bound the nonnegative list charges on the successful branch by their unconditional expectations. From [(9)](#eq-9) and [(10)](#eq-10), including the counts and flag, the message length $D_{\mathrm{msg}}$ satisfies

<a id="eq-10b"></a>

$$
\begin{aligned}
 \mathbb E D_{\mathrm{msg}}
 &\le o(m)+C\ell\left(\Delta+\frac{B}{r^{3/2}}\right)
             +C\ell^2\frac{M+F\sqrt\Delta}{m}\\
 &\le o(m)+C' c m .
\end{aligned}
\tag{10b}
$$

Indeed, [(3)](#eq-3) and [(5b)](#eq-5b) give $\ell\Delta=O(\ell^3+c r^{3/2})=o(m)$, $\ell B/r^{3/2}\le cm$ and $\sqrt\Delta\le\sqrt{32}(\ell+\sqrt B/r)$. The small terms are uniform for $c\le1$. Choose $c$ sufficiently small once and then $r$ sufficiently large so the mean is at most $m/8$.

**Counting.** Fix a realization of the shared choices for which the mean over uniform $X$ and the remaining encoder randomness is at most $m/8$. Markov's inequality gives probability at least $3/4$ of length at most $m/2$. In particular, at least half of the $2^m$ data strings admit some valid message that short. They must have distinct messages. But there are only $2^{\lfloor m/2\rfloor+1}-1<2^{m-1}$ such binary strings for $m\ge4$. This contradicts [(3)](#eq-3). The count requires no prefix condition on the whole code.

**Every large input size.** Put $Q=64C_0$. We have $n/Q<r\le n$ and $\ell\le L$. If the first inequality in [(3)](#eq-3) fails, then $B>cQ^{-7/2}n^{7/2}/L$. If the second fails, then

<a id="eq-10c"></a>

$$
Q\left[M+F(L+\sqrt B/n)\right]
 \ge M+F(\ell+\sqrt B/r)
 >cQ^{-4} n^4/L^2 .
\tag{10c}
$$

Thus $c_1=cQ^{-7/2}$ and $c_2=cQ^{-5}$ work in [(2)](#eq-2) for every sufficiently large integer $n$. This proves Theorem 2 and completes the proof of Theorem 1. □
