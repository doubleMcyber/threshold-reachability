# Wire lower bounds for directed reachability in threshold circuits at every fixed depth

This is the fixed-depth theorem and the mathematical text of Sections 10–20 of the [report](../../report/report.pdf). [Sections 1–9](../PROOF.md) give the depth-three proof from version 0.1.2. The [crosswalk](CROSSWALK.md) maps the displays to sources and lists changes. See [earlier results](../../PRIORART.md) for the comparison of input lengths.

## Main theorem

Let $R_n$ be directed reachability from vertex $1$ to vertex $n$, on all $N=n^2$ ordered adjacency bits including loops. Consider a nonuniform directed acyclic circuit of depth at most $d$ with one output. A gate on Boolean signals returns $[b+\sum_i a_i z_i\ge0]$ for arbitrary real coefficients and bias. Ties accept. Fan-in and sharing are unrestricted. Depth counts gates on a longest path. The wire count $W$ charges every incoming occurrence, including repeated uses, raw input reads and skips, also at the output.

Suppose the circuit computes $R_n$ exactly on every graph. At depth one no such circuit exists for $n\ge4$. For each fixed integer $d\ge2$ there are a constant $c_d>0$ and a finite $n_d$ such that for every integer $n\ge n_d$ every such circuit satisfies

<a id="eq-T1"></a>

$$
 W\ \ge\ c_d\,\frac{N^{1+\delta_d}}{(\log_2 N)^{p_d}}.
\tag{T1}
$$

The first nine pairs are

<a id="eq-T2"></a>

$$
 \begin{array}{c|ccccccccc}
 d & 2 & 3 & 4 & 5 & 6 & 7 & 8 & 9 & 10 \\ \hline
 \rule{0pt}{18pt}\delta_d & 1 & \dfrac23 & \dfrac4{13} & \dfrac{10}{69} & \dfrac{16}{233} & \dfrac{40}{1197} & \dfrac{64}{3881} & \dfrac{160}{19533} & \dfrac{1280}{313549} \\[9pt]
 p_d & 1 & \dfrac43 & \dfrac4{13} & \dfrac{50}{69} & \dfrac{80}{233} & \dfrac{200}{1197} & \dfrac{320}{3881} & \dfrac{800}{19533} & \dfrac{6400}{313549}
 \end{array}
\tag{T2}
$$

For every $d\ge5$ put $h=d-3$, $x=2^h$ and take $\kappa=4$ for even $h$ and $\kappa=1$ for odd $h$. Then

<a id="eq-T3"></a>

$$
 \delta_d=\frac{50x}{96x^2-40x+\kappa}
       \sim \frac{25}{6}\,2^{-d},\qquad p_d=5\delta_d .
\tag{T3}
$$

Both the constant and the onset may depend on $d$. The asymptotic describes the exponents as $d$ increases. It gives no uniform onset or bound for growing depth.

## 10. Depths one and two

### Depth one

On four vertices use just two length-two paths with distinct internal vertices. Give their arcs the respective values $x,y$ and $1-x,1-y$. Isolate any extra vertices, keeping the terminals $1,n$. The answer is equality. An affine score on this square has the same sum on the two diagonals. Accepting equality would make one sum nonnegative and the other strictly negative. A bare input or constant cannot give equality either.

### 10.1 A fixed table and a least-read position

From now on write $L=\log_2 N$. We give the dense layout for depth two. Take $w=\lfloor n/20\rfloor$, let $r$ be the largest power of two at most $2^{-20}w$, and put $m=r^2$, $\ell=\log_2 r$. Use two branches indexed by $b=0,1$, disjoint except at the terminals. In branch $b$ the first matrix has $r$ rows and $r$ columns with arc values $[Y_{ij}=b]$. For a position $d_*$ enter only its row from the source and link only its column to the left root. Put $y=Y_{d_*}$. Between the $r$ left and $r$ right leaves use arcs $[X_{ij}=b]$ for an arbitrary bit table $X$. Reverse the right tree and connect its root to the sink. The logical choices in the two branches agree.

In each full binary tree a level with $b'$ parents gives each parent $k'=\lceil n^{15/16}/b'\rceil$ candidate bits. Split into $k'$ switches by a binary tree with an enable edge into each switch, using a single enable for $k'=1$. The two edges from a switch test a candidate and its complement. Merge by result with binary trees and link each result to its child. Fix one enabled candidate per parent and use that level's query bit there. Use public constants for unselected bits. All leaves can be selected. Reversing the right tree means that exactly the requested right leaf can reach the sink.

Use one $w$ by $w$ matrix per side and branch, sharing corresponding settings between the copies. Give each directed tree edge a distinct row and a distinct column on its side. Link its tail to that row and that column to its head. The entry between them carries the edge value. Set every other unused arc to zero. Thus a complete traversal uses only the prescribed edges. There are at most $2(r-1)+2\ell n^{15/16}\le3r$ candidates across the two trees before copying. For $k'$ candidates the split, switches and two mergers use fewer than $20k'$ vertices and $30k'$ edges including links. With both copies and the leaves, $300r$ vertices and $300r$ edges suffice. We have $300r\le 2^{-10}w$ and $8w+4r+300r+2\le n$ for large $n$. At a query $(i,j)$ the answer is $[X_{ij}=y]$.

### 10.2 The message

Among the $m$ positions of $Y$ choose one with at most $W/m$ incoming occurrences at first-layer gates across its two copies. The position, layout and nonpivot settings are public and independent of $X$. At the output, raw differences are known and every first gate not reading the pivot cancels. For each first gate reading it, the score over the $2m$ tests is a known varying part plus one unknown scalar from the fixed data. In decreasing order of that known part the accepting tests form a prefix, with ties kept together. Its length is an integer from $0$ to $2m$. The circuit already specifies which gates to describe.

The decoder now knows the output-score difference at every cell. By [(4)](../PROOF.md#eq-4) it recovers all $m$ bits. A fixed-length binary message describing all $2^m$ possible tables must therefore satisfy

<a id="eq-S2"></a>

$$
 m\le \left\lceil\log_2(2m+1)\right\rceil\,\frac{W}{m},
 \qquad W=\Omega\left(\frac{N^2}{\log_2 N}\right),
\tag{S2}
$$

since $m=\Theta(N)$. The statement concerns wires. The proof charges a shared signal at every use.

## 11. Restricting one circuit level

### 11.1 The common argument at depth four and above

A restriction fixes some adjacency bits and leaves others available for programming the graph. We call a step a *full fold* when, on the entire remaining cube at fixed data, it makes each gate through the next level a constant or a signed literal. A signed literal is a bit or its complement. At depth four we use one full fold and prove

<a id="eq-P1"></a>

$$
 W=\Omega\left(\frac{N^{17/13}}{(\log_2 N)^{4/13}}\right).
\tag{P1}
$$

For $d\ge5$ we use $d-4$ full folds. The next step treats a selector word separately from the positions that will carry switches and pivots. It can leave arbitrary functions of the word.

Fix $d$. Set $D=(N/L)^{4/13}$ at depth four and $D=(N/L^5)^{\delta_d}$ for $d\ge5$. In both cases the claim is $W=\Omega_d(ND)$. Otherwise, taking successively smaller positive constants and arbitrarily late violations gives a sequence $n\to\infty$ with $W=\rho ND$ and $\rho\to0$. Prune constant and unused gates, remove zero terms and merge parallel inputs at the start. Keep $W$ as the original upper bound. Each remaining gate has an incoming occurrence. Gate and wire identifiers cost $O(L)$ bits since $W$ is polynomial in $N$ on this sequence. A wire identifier specifies a recipient and a slot. Put the output at level $d$, and other gates at their longest-path levels. Empty levels are allowed.

For each fixed table $X$ we seek a short message. The circuit must work for every graph. We can choose a different restriction for each $X$ provided the decoder is common to all tables and we pay for the information it needs. All probability estimates below are uniform in $X$ at fixed $d$. We never take a union bound over $X$.

### 11.2 Densities and read counts

Use the simultaneous recurrence

<a id="eq-P2"></a>

$$
 (s_0,b_0)=(0,1),\qquad
 (s_{i+1},b_{i+1})=(s_i+3b_i/2,\ 1+s_i+b_i/2).
\tag{P2}
$$

For the full folds set

<a id="eq-P3"></a>

$$
 \begin{aligned}
 P_i&=D^{-s_i},& H_i&=D^{b_i},& q_{i+1}&=H_i^{-3/2},\\
 P_{i+1}&=P_i q_{i+1},& H_{i+1}&=D\sqrt{H_i}/P_i .
 \end{aligned}
\tag{P3}
$$

The two quantities $1+s_i+b_i$ and $3b_i-2(1+s_i)$ start at $2$ and $1$ and scale by $2$ and $-1/2$ respectively. Solving gives

<a id="eq-P5"></a>

$$
 1+s_i=\frac{6\cdot2^i-(-1/2)^i}{5},\qquad
 b_i=\frac{4\cdot2^i+(-1/2)^i}{5},\qquad
 s_{i+1}-2s_i=1+\tfrac12(-1/2)^i>0 .
\tag{P5}
$$

In particular the $b_i$ increase strictly, and every $H_i$ eventually exceeds $L^2$.

At cut $i$, just after level $i$, a crossing occurrence enters a later gate from a raw bit or a gate already processed. Let $U_i$ count all nonconstant such occurrences on the current cube before further merging. A skip that remains live across two cuts counts once at each. We apply the same bound $W$ separately at each cut. We will maintain

<a id="eq-P8"></a>

$$
 U_i\le\sqrt{\rho}\,NP_iH_i .
\tag{P8}
$$

This holds at zero since $P_0=1$, $H_0=D$ and eventually $\rho\le1$. From the first cut on, each remaining position will also have at most $H_i$ crossing occurrences.

### 11.3 Closing positions and drawing decoys

A box is a matrix of distinct programmable positions. Missing entries are fixed at zero. Different boxes have disjoint variables. The next tests are affine in the current variables. At each test sum the coefficients of equal variables, putting any constant from complements into the offset and dropping zero coefficients. This merging is for estimating changes at this test only. Settings outside the boxes being sampled can affect offsets but must be independent of the fresh decoy shifts and bits.

Use the law [(4a)](../PROOF.md#eq-4a) on the designated decoys. If their coefficients at gate $g$ have magnitude at least $v>0$ on a subset with total amplitude $\Lambda>0$, then for an independent closed interval $I$ of length $v$,

<a id="eq-F1"></a>

$$
 \Pr\left(\sum_{i\ \mathrm{decoy}} a_{gi}D_i\in I\right)\le 72/\Lambda .
\tag{F1}
$$

Indeed the bound $\mathbb E c_i^2\le1$ in the notation of [(5a)](../PROOF.md#eq-5a) gives $\mathbb E(2+|c_i|)^2\le9$. Use two half-open intervals. This argument applies after conditioning on the history before this experiment.

Fix a read scale $H\ge L^2$. Allocate on the boxes as one list. Process tests in a fixed order. Close a position to future allocations when its cumulative squared load reaches $1/2$. If a test has $s$ nonzero coefficients, rank its still open positions by decreasing magnitude with fixed ties. At rank $j$ set

<a id="eq-F2"></a>

$$
 \lambda_{gi}^2=\min\{1/4,\sqrt{s/j}/H\}.
\tag{F2}
$$

The load stays below one. Each test adds at most $2s/H$, so at most $4\sum s/H$ positions close. Closing a position leaves its earlier amplitudes in force and permits its use as a decoy.

At rank $j\ge2$, if at least half of the preceding $j-1$ positions are decoys, use [(F1)](#eq-F1) at the current magnitude. Earlier amplitudes are at least the current one. This bounds the probability for one interval by

<a id="eq-F3"></a>

$$
 O\left(\frac1j+\frac{\sqrt H}{j^{3/4}s^{1/4}}\right).
\tag{F3}
$$

Charge one at the first rank. The sum is $O(\sqrt H)$ since $s\le N$, $L\le\sqrt H$ and $\sum_{j\le s}j^{-3/4}\le4s^{1/4}$.

### 11.4 Live positions and variation

Select every row and column independently with probability $\alpha=2^{-10}$ in each box. Make all available positions outside the selected products decoys. For any fixed list of $t$ distinct available positions, even with holes from earlier steps,

<a id="eq-F4"></a>

$$
 \Pr(\text{at least }t/2\text{ positions in the products})\le C\exp(-c\sqrt t).
\tag{F4}
$$

On a row with $b>\sqrt t$ positions the chance of selecting at least $b/4$ of their columns is at most $2^b\alpha^{b/4}$. There are fewer than $\sqrt t$ such rows. Outside these exceptions they contribute at most $t/4$. On the other rows use counts $b_i$ and selection indicators $E_i$. Independence and $\exp(x)\le1+(\exp(1)-1)x$ for $0\le x\le1$ give $\mathbb E\exp(\sum b_iE_i/\sqrt t)\le\exp(\alpha(\exp(1)-1)\sqrt t)$. Markov at $t/4$ for the sum proves [(F4)](#eq-F4).

Draw independent Bernoulli marks of probability $q$, independently of the selections. An open marked position in the products is live. Fix the rest inside to zero and draw all decoys by [(4a)](../PROOF.md#eq-4a). The construction in the next section prevents a complete path from using a decoy. For a test of support $s$ let $l$ count its nonzero live coefficients. Let $V$ denote variation on the entire independent live cube. Then

<a id="eq-F5"></a>

$$
 \Pr(V)\le Cq\sqrt H,\qquad
 \mathbb E[l\,\mathbf{1}_{l\ge2}\mathbf{1}_V]\le Cs q^2\sqrt H.
\tag{F5}
$$

Fix placements, marks and offsets before the fresh shifts. The range of the live contribution has length $\sum_{\mathrm{live}}|a_{gi}|$. Variation requires the decoy sum in a corresponding interval, impossible if $l=0$. Cover it by one closed piece per live coefficient of that coefficient's magnitude. The charge for a piece is [(F3)](#eq-F3) or one for rank one or for a deficient prefix. These bounds are independent of the marks even if the centers use them. The expected sum of charges before requiring the marks is $O(\sqrt H)$ by [(F4)](#eq-F4) and convergence of $\sum_j\exp(-c\sqrt j)$. Each piece requires its own mark. For the second bound use $l\le2(l-1)$ when $l\ge2$. The expected multiplier including that mark is at most $2(s-1)q^2$.

### 11.5 From variation to a fold

Set to zero the union of the live supports of varying tests with $l\ge2$. Constant tests stay constant, every varying test on multiple inputs loses its whole support, and a varying one-bit test is a signed literal. Later deletions can only restrict this cube. Let $U$ count marks in the products lost through closure or this deletion, and $R$ count the new nonconstant crossing occurrences. Write $B_*$ for the old count, including the positions in the outside boxes that will become constants. Since $\sum s\le B_*$,

<a id="eq-F6"></a>

$$
 \mathbb E U\le4q B_*/H+C B_*q^2\sqrt H,\qquad
 \mathbb E R\le CWq\sqrt H .
\tag{F6}
$$

A raw or earlier signal skipping the level can survive only if its variable is marked. Each occurrence from a new sender requires variation there, so [(F5)](#eq-F5) applies at every recipient. These estimates use subsets of the original wires and require no independence between senders.

At step $i+1$ take $B_*=U_i$, $H=H_i$, $q=q_{i+1}$. Conditional on the preceding history, [(P3)](#eq-P3), [(P8)](#eq-P8) and $qH_i^{3/2}=1$ give

<a id="eq-P9"></a>

$$
 \mathbb E U\le C\sqrt\rho\, NP_{i+1},\qquad
 \mathbb E R\le C\rho\, NP_{i+1}H_{i+1}.
\tag{P9}
$$

With probability $1-o(1)$, $U\le\rho^{1/4}NP_{i+1}$ and $R\le\sqrt\rho\,NP_{i+1}H_{i+1}$ by Markov. Erase positions with more than $H_{i+1}$ surviving crossing occurrences. This loses at most $R/H_{i+1}$ further marks, still $o(NP_{i+1})$ in total. We obtain [(P8)](#eq-P8) at the next cut, including the stated cap. Erasing unneeded live positions outside the matched sets does not affect their images.

### 11.6 Two pivots at a reference input

At a later cut suppose two disjoint arrays have at least $\kappa_0 M$ positions apiece and $B_*$ occurrences in total cross the cut. Allocate [(F2)](#eq-F2) separately on the arrays for the next tests, with scale $H\ge L^2$. At most $4B_*/H$ positions close. When this is at most $\kappa_0 M/2$, choose one uniform open pivot independently in each array and give them values $1-y,y$. Use fresh decoys on every other position, including closed ones. Conditional on the identities, fix the other reference settings independently of those shifts and draws and keep them identical at the two values of $y$. For each next test,

<a id="eq-F7"></a>

$$
 \Pr(\text{the test changes with }y)\le C_{\kappa_0}\sqrt H/M.
\tag{F7}
$$

Compare $(1,0)$ to $(0,1)$ by two one-bit flips. For each nonzero pivot coefficient a flip requires an interval of its magnitude, and every preceding rank in that array is a decoy. The other pivot is fixed at that flip. Sum [(F3)](#eq-F3) and the first rank over possible identities and divide by the number of eligible choices. This still works with further exclusions from pivot eligibility alone if each array retains $\Omega(M)$ choices and every nonpivot still supplies a decoy. The estimate averages over identities before any preservation event. It need not hold at a fixed identity.

## 12. Keeping paths through successive restrictions

### 12.1 Ports and matchings

Use $3^h+1$ disjoint vertex layers of width $w_0=\lfloor(n-2)/(3^h+1)\rfloor$ and the $3^h$ matrices of forward arcs between consecutive layers. The source and sink are outside. A port is a designated vertex on the boundary of a segment of layers. Outer wiring may contain cycles but has no access to the interior. Use $w_{i+1}=\lfloor\alpha w_i/4\rfloor$, so every $w_i=\Theta_d(n)$. The same argument works with a smaller initial width proportional to $n$ for the separate collections used later.

Here $P_0=1$ and $P_i=\prod_{a=1}^i q_a$ for the actual mark probabilities, including any changed last probability. Assume $nP_i$ grows by a positive power of $N$ for every $i<h$. Divide the first $gT$ ports at either outer end into $T$ fixed blocks of size $g=\lfloor w_h/T\rfloor\ge1$ with $gT=\Theta(n)$. A surviving position from block $a$ to block $b$ is a directed arc $a\to b$ on labels, allowing loops and parallel arcs. Suppose for some constants $\xi,\zeta,c_0>0$,

<a id="eq-G1"></a>

$$
 T\ge N^\xi,\qquad \Delta=g^2TP_h\ge c_0\ln N,\qquad gq_h\le N^{-\zeta}.
\tag{G1}
$$

At step $i$ we allow the loss of $o(NP_i)$ marked positions in the matched products, even with deletions depending on the trial so far. The concentration statements concern the original sequence of draws. If the budgets hold with probability tending to one, we intersect the events afterwards.

After $i$ steps there are $3^{h-i}$ successive boxes with $w_i$ ports at a boundary. Each available pair represents one distinct physical input and its bit is the exact crossing relation through that segment. A missing pair has no crossing. Vertices outside the designated ports cannot participate in a full crossing. This holds initially. Group the boxes into consecutive triples. Prescribe the first $w_{i+1}$ ports at the outer ends. Allocate [(F2)](#eq-F2) jointly on the middle boxes and select their rows and columns as in [(F4)](#eq-F4). Through the left box take a maximal matching from prescribed left ports to selected middle rows. Similarly match selected middle columns to prescribed right ports through the right box. Set exactly the matching entries to one in the two outside boxes. Make all choices before the fresh decoy values and marks.

Perform the fold on the middle boxes and keep surviving positions between matched sets. Set unneeded live positions to zero. At the last step use only the first $gT$ outer ports. Both matchings are partial injections. Every complete traversal needs a matched row and a matched column, even if every decoy is one. The middle entry between them is its only programmable arc. Shared boundaries discard the same ports on both sides. This proves the representation inductively. Interior arcs run forward, so even a walk using outer feedback decomposes into complete crossings. Each may be replaced by its relation or expanded into its original path.

### 12.2 Availability before the last draw

Let $e_i(S,B)$ count available entries between port sets of sizes $s,b$. For $i<h$, with probability tending to one, simultaneously for all sets and boxes,

<a id="eq-G2"></a>

$$
 \begin{aligned}
 e_i(S,B)&=P_i sb+o(NP_i),\\
 e_i(S,B)&\le C_i\bigl(P_i sb+(s+b)\log N\bigr).
 \end{aligned}
\tag{G2}
$$

Both estimates hold initially. With probability tending to one each selected side has at least $\alpha w_i/2$ ports by variance. At least $\alpha w_i/4$ of those remain unmatched. If $a$ prescribed ports are unmatched, the rectangle between the two unmatched sets is empty by maximality. An additive error of $\varepsilon NP_i$ thus implies $a\le\varepsilon N/(\alpha w_i/4)=o(n)$. The images of sets of sizes $s,b$ have sizes between $s-o(n),b-o(n)$ and $s,b$ respectively. Apply [(G2)](#eq-G2) to these images.

Given the history and matchings, the new count before losses is binomial with mean $\mu$ equal to $q_{i+1}$ times the image count. For $i+1<h$, it equals $P_{i+1}sb+o(NP_{i+1})$ in expectation, at most $CNP_{i+1}$ for $C\ge1$. At $|z|\le1$ the log moment (using $\ln$) of the centered count is at most $\mu(\exp z-1-z)\le\mu z^2$, by independence and $1+x\le\exp x$. Take $z=\pm\eta/(2C)$ with $\eta=(nP_{i+1})^{-1/4}$. The two tails at $\eta NP_{i+1}$ cost at most $2\exp(-\eta^2NP_{i+1}/(4C))$. This beats the $4^n$ pairs per box since $nP_{i+1}$ grows by a power.

The mean also satisfies $\mu\le C_i(P_{i+1}sb+(s+b)\log N)$. The uncentered moment at one bounds the probability of exceeding $4(\mu+(s+b)\ln N)$ by $N^{-4(s+b)}$. Sum over at most $n^{s+b}$ pairs of each pair of positive sizes. Empty sets give zero. Losses reduce counts by at most $o(NP_{i+1})$ and preserve the upper estimate. This proves the induction for any fixed number of these steps.

### 12.3 Grouping ports at the last draw

Condition through the last matchings. For label sets $X,Y$ of sizes $x,y$ the images have sizes $gx,gy$ up to losses of $o(n)$ each. Here $X$ is temporarily a label set. By [(G2)](#eq-G2) the mean of the new count satisfies

<a id="eq-G3"></a>

$$
 \mu=\Delta xy/T+o(T\Delta),\qquad
 \mu\le C\bigl(\Delta xy/T+q_hg(x+y)\log N\bigr).
\tag{G3}
$$

Now $T\Delta=\Theta(NP_h)$. Using $\eta=\Delta^{-1/4}$ in the centered estimate gives a tail exponent of order $T\sqrt\Delta$, enough for $4^T$ pairs. After the allowed losses the arc counts satisfy, uniformly,

<a id="eq-G4"></a>

$$
 e(X,Y)=\Delta xy/T+o(T\Delta).
\tag{G4}
$$

We also need a small-set estimate. For any fixed $a>0$ there are constants $\theta>0$, $K>1$ such that, with probability tending to one, for all $x>0$,

<a id="eq-G5"></a>

$$
 y\le\theta T,\quad y\le\Delta x/K
 \quad\Longrightarrow\quad
 \max\{e(X,Y),e(Y,X)\}<a\Delta x .
\tag{G5}
$$

For $y=0$ this holds directly. Otherwise [(G1)](#eq-G1) and [(G3)](#eq-G3) give $\mu/(\Delta x)\le C'(y/T+N^{-\zeta/2})\le2C'(y/T)^\beta$ with $\beta=\min(1,\zeta/2)$, since $T\le N$. For $j=\lceil a\Delta x\rceil$ the chance of at least $j$ marks is at most $(\exp(1)\mu/j)^j$ by a union bound over $j$ trials at a time and $j!\ge(j/\exp(1))^j$ by integrating $\ln$. For small enough $\theta$ this is at most $\exp(-a\beta\Delta x z/2)$ where $z=\ln(T/y)\ge1$. Taking $\ln$ of each set count gives upper bounds $x\ln(\exp(1)T)$ and $y(1+z)\le2\Delta xz/K$. Choose $K>16/(a\beta)$ and decrease $\theta$ until $a\beta c_0\ln(1/\theta)\ge128$. The first cost is then at most $a\beta\Delta xz/8$ for large $N$. The net exponent is at most $-32x\ln N$, summable over $2T^2$ sizes and directions. Erasures only help. Independence is needed for marks on distinct physical pairs, with no uniform matching assumption.

### 12.4 One arc per ordered pair

If $\Delta/T=o(1)$, the mean for each label pair before the last marks satisfies $\mu_{ab}\le C(\Delta/T+2q_hg\log N)=o(1)$ uniformly. Also $\sum\mu_{ab}=O(T\Delta)$. For a binomial count $Z_{ab}$ the expected number of pairs of successes is at most $\mu_{ab}^2/2$. The excess above one is at most that number of pairs, so

<a id="eq-G6"></a>

$$
 \mathbb E\sum_{a,b}(Z_{ab}-1)_+
 \le \tfrac12(\max_{a,b}\mu_{ab})\sum_{a,b}\mu_{ab}=o(T\Delta).
\tag{G6}
$$

Markov with the square root of the relative expectation as relative cutoff gives excess $o(T\Delta)$ with probability tending to one. Earlier deletions can only decrease it. Keep one surviving entry per ordered pair and set any others to zero. This preserves [(G4)](#eq-G4) and [(G5)](#eq-G5).

## 13. Routing several paths at once

### 13.1 A set of terminals chosen before the demands

Partition the labels in advance into a terminal set $T_0$ and a pool of size $k=\lfloor T/2\rfloor$ each. Ignore any extra label. Put $D_0=\Delta k/T$. We will find a set $T^*\subseteq T_0$ missing $o(T)$ terminals, a constant $c_1>0$ and a length bound $B_0=O(\log N/\log\log N)$, constant when $\Delta$ grows by a power. For any one list of directed demands between distinct members of $T^*$,

<a id="eq-R1"></a>

$$
 \left.\begin{aligned}
 \#\text{demands}&\le c_1k/B_0\\
 \text{incident degree per terminal}&\le4
 \end{aligned}\right\}
 \ \Longrightarrow\
 \begin{gathered}
 \text{paths of length at most }B_0\\
 \text{with disjoint nonempty interiors}.
 \end{gathered}
\tag{R1}
$$

All interiors lie in the pool. The paths use no terminal-to-terminal arc. We need only realize one list at a time. The constant $K$ below is local to the routing proof.

For sets of fixed positive fractions of $k$, [(G4)](#eq-G4) gives $(1+o(1))D_0|X||Y|/k$ arcs from $X$ to $Y$. By [(G5)](#eq-G5) with $a=1/64$ and $k/T\ge1/4$ we may choose $0<\theta<1/4$ and $K>1$ so that each directional count between $X\ne\varnothing$ and $Y$ is less than $D_0|X|/16$ whenever

<a id="eq-R2"></a>

$$
 |Y|\le\theta k,\qquad |Y|\le D_0|X|/K .
\tag{R2}
$$

Repeatedly remove a pool vertex of in-degree or out-degree below $D_0/4$ within the remainder. This removes $o(k)$ vertices. Otherwise stop at a small fixed fraction at most $1/4$ of $k$ removals on an offending subsequence. At least half were deficient in the same direction. Their average degree in that direction to the remainder, of size at least $3k/4$, exceeds $D_0/2$ by [(G4)](#eq-G4). Each had degree below $D_0/4$ to a superset, a contradiction. Write $C$ for the remaining core. The same large-set estimate excludes $\Omega(k)$ terminals with fewer than $D_0/4$ arcs in either specified direction to $C$. Discard the terminals failing either test to obtain $T^*$.

### 13.2 Paths avoiding forbidden vertices

Forbid $F\subseteq C$ with $|F|\le\theta k/8$. Prune $C\setminus F$ in both directions at threshold $D_0/8$, leaving $C'$. If $F$ is empty no vertex is lost. Otherwise fewer than $|F|$ additional vertices go. Among a first $|F|$ removals at least half would have lost $D_0/8$ arcs each in one common direction to the union of $F$ and these removals. Its size $2|F|$ satisfies [(R2)](#eq-R2) for that half for large $N$, a contradiction.

If a terminal in $T^*$ now has fewer than $D_0/8$ arcs in one direction to $C'$, it lost at least $D_0/8$ to $C\setminus C'$. By [(R2)](#eq-R2) a nonempty set $X$ of such terminals for that direction has $|X|<K|C\setminus C'|/D_0$. Over both directions,

<a id="eq-R3"></a>

$$
 \#\{\text{exceptional terminals for }F\}\le4K|F|/D_0 .
\tag{R3}
$$

Let $J=1+\lceil\ln T/\ln(D_0/K)\rceil$ for sufficiently large $N$. From a nonexceptional tail take the outgoing neighborhood in $C'$ and repeat within $C'$. While the new set has size at most $\theta k$, it grows by a factor greater than $D_0/K$ by [(R2)](#eq-R2), since each current vertex sends at least $D_0/8$ arcs into it. Within $J$ steps the size must exceed $\theta k$, as $(D_0/K)^J>T$. Run the reversed process from the head. A directed arc joins the large sets by [(G4)](#eq-G4). Erasing cycles leaves a path with nonempty interior in $C'$ because its distinct endpoints are terminals and no direct terminal edge was used. Its length is at most $B_0=2J+1$, which is $o(D_0)$ with the asserted bounds by [(G1)](#eq-G1).

### 13.3 Disjoint interiors

Take $c_1=\theta/32$. For each demand use the interior sets of its short paths through $C$ as options, keeping one path per set and labelling the options by their demand. For every nonempty sublist of $m$ demands and any forbidden set $F$ of at most $2B_0(m-1)$ core vertices, some demand has an option avoiding $F$. Indeed $|F|\le\theta k/8$ and by [(R3)](#eq-R3) the number with an exceptional endpoint is at most

<a id="eq-R4"></a>

$$
 16K|F|/D_0\le32KB_0m/D_0<m .
\tag{R4}
$$

We give the independent-transversal argument for sets, adapting the method in [King, Lemma 8](https://arxiv.org/pdf/0911.1741#page=4). Suppose there is a minimal failing sublist. Choose disjoint representatives for all but one distinguished demand. Expose that demand first. At each step the exposed demands are the distinguished one and those of the earlier blockers. With $m$ demands exposed there are $m-1$ earlier blockers and at most $m-1$ earlier trial options. Their union uses at most $2B_0(m-1)$ vertices. Take a trial option $x_i$ from an exposed demand avoiding this union, possible by [(R4)](#eq-R4).

Among systems of disjoint representatives for all but the distinguished demand keeping the earlier blocker sets exactly, minimize the number meeting $x_i$. The preceding system is feasible. Take the representatives meeting $x_i$ as the new blocker set $Y_i$. Each represents a previously unexposed demand since $x_i$ avoided the earlier blockers. If $Y_i$ were empty, a trial from the distinguished demand would complete the system. Otherwise the trial's demand already has a representative in an earlier $Y_j$. Replace that representative by $x_i$. Disjointness is preserved. Earlier blocker sets before $j$ stay unchanged since neither the removed representative nor $x_i$ met those earlier trials. The number meeting $x_j$ drops by one, contradicting minimality at step $j$. Thus every step exposes a new demand, impossible in a finite list. The disjoint choices give distinct arcs because every arc touches an interior vertex. This proves [(R1)](#eq-R1).

### 13.4 Losing arcs after assigning terminals

We need a second guarantee. Choose $T^*$ and $C$ first. After any further deletion of $E=o(T\Delta/L)$ arcs one can retain [(R1)](#eq-R1), with fixed changes of constants, on a subset $T^{**}\subseteq T^*$ satisfying

<a id="eq-R5"></a>

$$
 |T^*\setminus T^{**}|=O(E/D_0)=o(T/L).
\tag{R5}
$$

Initially enforce [(G5)](#eq-G5) also at $a=1/128$, shrinking $\theta$ and enlarging $K$ as necessary. The upper bound in [(R2)](#eq-R2) becomes $D_0|X|/32$. After the deletions prune $C$ at $D_0/8$. Among any first $m>0$ removals up to $\theta k$, at least $m/2$ are deficient in the same direction. Each lost at least $D_0/8$ arcs to the deletions or the removed set. In that direction each deleted arc is charged at most once. As $m\le D_0(m/2)/K$ for large $N$, losses to the removed set average less than $D_0/32$ over the tested vertices. Hence $(1/8-1/32)D_0 m/2\le E$ and $m\le32E/D_0$. This prevents reaching $\theta k$.

For either direction let $X$ be the old good terminals now deficient at $D_0/8$. The same count gives $|X|\le16E/D_0$ if $m\le D_0|X|/K$, and otherwise $|X|<Km/D_0$. Thus only $O(E/D_0)$ further terminals go. Apply the argument from [(R3)](#eq-R3) onwards with degree scale $D_0/2$. The new quarter threshold is $D_0/8$, the sixteenth bound follows from the strengthened [(R2)](#eq-R2), and [(G4)](#eq-G4) persists at fixed fractions. This proves [(R5)](#eq-R5) without a stronger discrepancy assumption.

## 14. Depth four by one full fold

### 14.1 Sizes and wiring fixed in advance

Apply the general restriction with $h=1$. By [(P2)](#eq-P2) we have $s_1=b_1=3/2$, $b_2=13/4$. Use

<a id="eq-P4"></a>

$$
 D=(N/L)^{4/13},\quad P_1=q_1=D^{-3/2},\quad
 M=NP_1,\quad H=D^{3/2},\quad T=w_1,\quad g=1 .
\tag{P4}
$$

Then $\Delta=\Theta(nD^{-3/2})$ grows by a power, $\Delta/T=q_1$ and [(G1)](#eq-G1) holds. In particular $B_0=O(1)$ in [(R1)](#eq-R1). Use the terminal and pool partition there and take $r$ the largest power of two at most $\min(1,c_1)k/(2000B_0)$. Put $m=r^2$. Since $r=\Theta(n)$ and $H=(N/L)^{6/13}$,

<a id="eq-P6"></a>

$$
 HL^2=o(r),\qquad W\sqrt H/M=\rho D^{13/4}=\rho N/L=o(r^2/L).
\tag{P6}
$$

Connect every end of a label to every start of that label by fixed arcs. Thus a programmable position acts as a directed arc between labels. Reserve disjoint terminal sets in each branch $b=0,1$ for entries, exits, mask tails and mask heads, each of size $\lfloor k/32\rfloor$. Link the source to every entry start and every exit end to the sink. For each of the $r$ leaves on each side of each branch reserve a block of $\lfloor k/(32r)\rfloor$ further terminal labels. For an arbitrary $r$ by $r$ table $X$, give all arcs from ends in left block $i$ to starts in right block $j$ in branch $b$ the value

<a id="eq-P7"></a>

$$
 [X_{ij}=b].
\tag{P7}
$$

These arcs are disjoint from the same-label connections. All other arcs outside the boxes are zero. This fixes all external wiring before drawing decoys.

Use [(P8)](#eq-P8) and [(P9)](#eq-P9) at the first cut together with [(G2)](#eq-G2) through [(G6)](#eq-G6). The losses are $o(M)$ with probability tending to one. Take a successful history and keep one representative per surviving label pair. Fix the good terminals of [(R1)](#eq-R1). Between good mask tails and good mask heads in each branch there are $\Theta(M)$ positions by [(G4)](#eq-G4), since $T\Delta=\Theta(M)$. We have $4U_1/H\le4\sqrt\rho M$. Apply [(F7)](#eq-F7) for level two. Choose the pivot of branch $b$ to carry $[y=b]$. Each pivot has at most $H$ surviving direct occurrences in levels two through four, counting every outgoing occurrence of a first gate that became its signed literal, before new merging.

### 14.2 A word for each leaf

We describe the logical choices before placing their edges. Write $\ell=\log_2 r=\Theta(L)$. The two binary trees will use one word per side. The condition needed for these words is

<a id="eq-Q1"></a>

$$
 H\ge1,\qquad HL^2=o(r).
\tag{Q1}
$$

At a level with $b$ parents in either tree give each parent

<a id="eq-Q2"></a>

$$
 k_b=\lceil r/(b\ell)\rceil\quad\text{candidates}.
\tag{Q2}
$$

Their distinct bits form the word of that side, of length $r\le p<2r$. Each parent independently takes a uniform candidate index and a fair orientation bit. It follows the selected bit exclusive-or the orientation. The two branches share the choices.

Consider a list of at most $2H$ affine tests on the two words, for $y=0,1$. The list and word coefficients are fixed before indices and orientations. Offsets may depend on the choices and $y$, independently of the uniform reference words. Draw one such word per side, independently. We construct $r$ further words per side, one for each desired leaf. With probability tending to one, all listed tests on every pair of further words keep their reference answers for each $y$, all but $o(r)$ words per side select their own leaf, and both arrays together have a description of $o(r^2)$ bits.

For each test order all words of a side by their contribution, breaking ties lexicographically. For a list of length $a$ and $K_0$ bins assign rank $i$ starting at zero to bin $\lfloor K_0 i/a\rfloor$. Use $a=2^p$, $K_0=\lceil N^6\rceil$. Record the reference bins for that side in $R$. Its log range is bounded by $B=2H\log_2 K_0$ and the record function does not use the hidden choices. Construct further words within this record class using independent randomness across sides, each side using only its own reference and choices given the fixed environment.

For each test and query pair replace the left word, then the right. Condition on the indices and orientations and the other side's words. The current side's reference is uniform. A change requires a bin split by a cutoff. There is at most one such bin and its mass is at most $2/K_0$, or zero for singleton bins. Union over two replacements, two pivot values, at most $2H$ tests and $r^2$ pairs costs $o(1)$. This estimate precedes conditioning on the current record.

#### Attaining a leaf

Write $\operatorname{Ent}$ for entropy in bits, with conditional entropy averaged over the conditioning variables. For a uniform $p$-bit word $Z$, fix an order and a subset $S$. Put

<a id="eq-Q3"></a>

$$
 d_i=1-\operatorname{Ent}(Z_i\mid R,Z_{<i}),\qquad
 |S|-\operatorname{Ent}(Z_S\mid R)\le\sum_{i\in S}d_i\le B .
\tag{Q3}
$$

The chain rule gives $\sum_i d_i=\operatorname{Ent}(R)\le B$. Conditioning on fewer earlier bits increases entropy by concavity. For a desired leaf take the $\ell$ selected positions on its prescribed path. Each candidate is selected with probability $1/(bk_b)\le\ell/r$ over a uniform desired leaf and the indices. Hence the mean deficit is at most $B\ell/r=o(1)$.

Given the leaf, indices and record, the required bits on that path are uniform by the orientations. Couple this uniform law $U$ to the conditional law $P$ of $Z_S$ given the record. Match their common masses and pair the disjoint residuals. The mismatch probability is

<a id="eq-Q4"></a>

$$
 \tau=\sum_{v:P(v)>U(v)}(P(v)-U(v)),\qquad
 2\tau^2\le\ell-\operatorname{Ent}(P).
\tag{Q4}
$$

Indeed the deficit equals $\sum P(v)\log_2(P(v)/U(v))$. Grouping into the indicated set and its complement can only lower this sum, since the within-group divergences are nonnegative by $\ln x\le x-1$. The binary divergence as a function of its first probability has value and derivative zero at equality and second derivative at least four. Integrate and use continuity at endpoints. Sample the coupled path bits conditionally on the actual target for each leaf. The same orientations work for this sampling across leaves because only the individual marginals enter the estimate. A match attains its leaf. Cauchy's inequality bounds the expected missed fraction by $\sqrt{B\ell/(2r)}=o(1)$.

#### A common word for coding

Draw $p$ independent fresh uniforms on $[0,1]$. Comparing them to $1/2$ gives a common fair word $V$. Complete each leaf's word in a fixed order off its path using conditional bit probabilities given its record, path bits and earlier completions. Reuse the uniform at each position across leaves. Within a single completion the uniforms used are independent. Given a leaf and indices, averaging over orientations and path sampling makes the completed word uniform in its record class conditional on $R$.

The path costs at most $\ell$ differences from $V$. At other positions the expected disagreement is the mean absolute conditional bias from $1/2$. With path bits first, the chain rule and $1-h_2(t)\ge2(t-1/2)^2$ for binary entropy bound the sum of squared mean biases by $B/2$ after averaging over records. The inequality follows by integrating the second derivative of binary entropy. By Cauchy the expected distance is at most

<a id="eq-Q5"></a>

$$
 \ell+\sqrt{pB/2}=o(r).
\tag{Q5}
$$

Markov gives $j=o(r^2)$ total differences on each side and $o(r)$ missed leaves with probability tending to one. Send $V$, the count and a subset index. The latter fields use at most $O(L)+\log_2\binom{rp}{j}+1=o(r^2)$ bits, since $\binom{rp}{j}\le(\exp(1)rp/j)^j$ for $j>0$. Leaf flags take $O(r)$ bits. Intersect with the cutoff event. Independence between leaves is unnecessary.

### 14.3 Placing the trees

After choosing the pivot identities, request a link from a good entry to the pivot tail in each branch, a link from its head to the left root and a link from the reversed right root to a good exit. A leaf is usable if its corresponding block has a good representative in each branch. Pick one per copy, or omit the final links in both copies if the leaf is unusable. Each omission costs at least $\lfloor k/(32r)\rfloor\ge k/(64r)$ lost terminals. Thus only $o(r)$ leaves per side are omitted.

At a parent with $k'$ candidates split by a binary tree to $k'$ switches. The last edge into each is its enable, with a separate enable for $k'=1$. At each switch two outgoing edges carry its bit and complement. For each result they enter distinct inputs of a binary merger of $k'$ inputs. A one-input merger is one vertex. From each result root request a separate link to each child, except for omitted leaves. Enable only the link to the child specified by the result and orientation. All other tree edges are one. Reverse the right tree completely. Only one index per parent is enabled.

A parent requires fewer than $20k'$ vertices including the entry and $30k'$ edges including links, by the counts for binary trees. The incident demand degree is at most four, including the two incoming links at a child entry. There are at most $4r$ candidates across both sides before duplication. Including both copies and the extra branch links, fewer than $300r$ new terminals and $300r$ demands suffice. Prior reservations use at most $k/4+k/8$ terminals, and $300r<c_1 k/B_0$. Place the new vertices at distinct good terminals.

Use [(R1)](#eq-R1) before the indices or words are chosen. Give the first arc of each path its demand value and every later arc value one. Leave the mask arrays for the pivots and their decoys. Set all other unmentioned positions to zero. A disabled demand cannot be entered partway because the interiors are disjoint pool vertices without external connections. No routed path uses a direct terminal-to-terminal arc.

Only the designated tail of a mask can be reached and only the designated head can continue. The unique arc between them is the pivot by [(G6)](#eq-G6). All other mask entries may be arbitrary. A left traversal reaches its selected leaf or dies. Exactly the selected usable right leaf can lead to the exit by reversal. No control leaves a left leaf or enters a right leaf, and unused labels in those blocks have no entrance on the left or exit on the right. Thus for a represented cell the graph answer is

<a id="eq-P10"></a>

$$
 [X_{ij}=y].
\tag{P10}
$$

### 14.4 Charging every recipient

Write $A,B$ for levels two and three. After the fold every $A$-score is affine on the whole surviving cube. Let $J_y$ be the at most $2H$ tests of $A$ with a nonzero coefficient on either pivot. The list and both words' coefficients are fixed before the index and orientation choices, since their enable and link edges change only offsets. The word argument applies to these tests.

Use fresh mask decoys, independent uniform reference words and independent choices as specified above. Given the identities, the other programming at reference is independent of these new decoys and shifts. Let $J_0$ be the $A$-gates changing with $y$ at reference. Include in $I$ every $B$-gate receiving an output from $J_0$ or a direct pivot-dependent crossing occurrence. Conditional only on the good history before the pivot identities, [(F7)](#eq-F7) gives

<a id="eq-P11"></a>

$$
 \mathbb E|I|
 \le 2H+\sum_{a\in A}\operatorname{fanout}_B(a)\,C_{\kappa_0}\sqrt H/M
 \le 2H+C_{\kappa_0}W\sqrt H/M=o(m/L).
\tag{P11}
$$

Here the fan-out counts occurrences. After preservation, every test in $J_y$ keeps its reference answer across the grid separately at each $y$. All other $A$-gates are independent of $y$. Every $B$-gate outside $I$ therefore has identical inputs at the two settings for each fixed query, even if those inputs vary across queries. An included gate need not change at reference. Intersect the word and layout events with Markov in [(P11)](#eq-P11), taking the square root of the vanishing relative bound as relative threshold. With probability tending to one $|I|=o(m/L)$ and only $o(m)$ cells are missed.

### 14.5 Decoding the table

Send the word arrays and flags from [(Q5)](#eq-Q5), and the missed bits in fixed order. On the $2m$ tests, a varying raw position is a signed column of a word array or a signed $y$. There are $O(r)$ such positions since only the first path arc carries a demand's value. Send every varying occurrence across the first cut by original wire identifier and signed column or pivot. The cap gives $O(rH)$ records, including skips to the output. Every omitted crossing input is constant on these tests.

For every $A$-gate receiving a named occurrence send the length of its accepting prefix in decreasing order of its known varying contribution on these tests. The omitted terms add just one constant, and equal contributions have the same answer. There are $O(rH)$ such gates. All other $A$-outputs are constant. Send the identifiers of $I$ and one prefix length per member by the same procedure, now using all known varying predecessors. Counts precede lists. Each index or length costs $O(L)$ bits. The finite orders are determined by the fixed circuit, so real coefficients need no encoding.

Subtract the known inputs to the output with their original weights between $y=1$ and $y=0$. The omitted terms are constant or cancel at the given query. By [(P10)](#eq-P10) one score is nonnegative and the other strictly negative, giving

<a id="eq-P12"></a>

$$
 X_{ij}=[\,S_1(i,j)-S_0(i,j)>0\,].
\tag{P12}
$$

By [(P6)](#eq-P6) and [(P11)](#eq-P11) the message length is

<a id="eq-P13"></a>

$$
 o(m)+O(r)+O\bigl((1+rH+|I|)L\bigr)=o(m).
\tag{P13}
$$

For every $X$ a successful choice exists for all sufficiently large sizes on the sequence. Even all binary strings of lengths through $\lfloor m/2\rfloor$ number fewer than $2^m$ for large $m$. This contradicts recovery of every table and proves [(P1)](#eq-P1).

## 15. Separating the word from the switches

### 15.1 Two budgets at every depth at least five

Fix $d\ge5$ and let $h=d-3$, $j=h-1$. The first $j$ levels undergo full folds. Call levels $h,h+1,h+2$ respectively $G,J,B'$, followed by the output. At $G$ we want literal behavior on the mask and switch positions $Z$, but only for words in a common class. Gates reading the word alone may remain arbitrary functions. This permits a larger word than the final set of available switch positions.

With the simultaneous recurrence [(P2)](#eq-P2) put

<a id="eq-D1"></a>

$$
 \begin{aligned}
 S&=s_h,\quad B=b_h,\quad C=b_{h+1},\quad F=S+B=2^{d-2}-1,\\
 \lambda&=\tfrac15\min(S-B,F-C),\qquad \delta_d=1/(F-\lambda).
 \end{aligned}
\tag{D1}
$$

For $x=2^h$, $v=(-1/2)^h$ we have $S=(6x-v)/5-1$, $B=(4x+v)/5$, $C=(8x-v/2)/5$. Thus $2B-C=v/2$. In particular $S-B\ge1/2$, $F-C=S-B+v/2>0$, $S<2B$ and $B>2\lambda>0$. The larger of $2B,C$ alternates with $h$. Since $5(F-\lambda)=4F+\max(2B,C)$,

<a id="eq-D1a"></a>

$$
 \delta_d=\frac{5}{4(s_h+b_h)+\max(2b_h,b_{h+1})}
          =\frac{50x}{96x^2-40x+\kappa}.
\tag{D1a}
$$

Here $\kappa=4$ for even $h$ and $1$ for odd $h$. As $1/x=8\cdot2^{-d}$, the leading term is $(25/6)2^{-d}$. We prove

<a id="eq-D2"></a>

$$
 W=\Omega_d\left(\frac{N^{1+\delta_d}}{(\log_2 N)^{5\delta_d}}\right).
\tag{D2}
$$

### 15.2 Scales for the last step

Use $D=(N/L^5)^{\delta_d}$, so $N=D^{F-\lambda}L^5$. Apply [(P3)](#eq-P3) only through cut $j$. Put $A=NP_j$, $H_-=H_j$ and $H=D^B$. Change the final mark probability as follows.

<a id="eq-D3"></a>

$$
 \begin{aligned}
 q&=H_-^{-3/2}/L^2,& P_h&=P_jq=D^{-S}/L^2,\\
 M&=Aq=D^{B-\lambda}L^3,& H&=ND\sqrt{H_-}/A,\\
 ND\sqrt H/M&=D^C L^2,& n/H&=D^{(S-B-\lambda)/2}L^{5/2}.
 \end{aligned}
\tag{D3}
$$

Since $2s_j<S<F-\lambda$, each $nP_i$ through $j$ grows by a power. Thus $n/A$ decays by a power. So do $H/n$ and $M/n$. At depth five there is just one full fold, giving $P_1=D^{-3/2}$ and $H_1=D^{3/2}$, followed by $q=D^{-9/4}/L^2$. All three expressions use this section's $D$. No smaller instance of the depth-four theorem enters the argument.

Take a sufficiently small constant $\gamma>0$ depending only on the fixed depth and the layout capacities below. Write $\lfloor z\rfloor_2$ for the largest power of two at most $z$. Define sizes in order, using each rounded value in subsequent expressions. The last box for $Z$ has $w_h=\Theta_d(n)$ ports per side.

<a id="eq-D4"></a>

$$
 \begin{aligned}
 u&=\gamma n,& K&=\lfloor M/L^2\rfloor_2,& c&=\lfloor D^\lambda\rfloor_2,\\
 R&=K/c,& P&=Kc=\Theta(HL),& t&=\lfloor u/(LP)\rfloor_2,\\
 T_0'&=\lfloor M/L\rfloor,& g&=\lfloor w_h/T_0'\rfloor,& \Delta&=g^2 T_0'P_h=\Theta(L),\\
 m&=(Kt)^2=\Theta(ND^{-2\lambda}/L^2).
 \end{aligned}
\tag{D4}
$$

In particular $K=\Theta(D^{B-\lambda}L)$, $R=\Theta(D^{B-2\lambda}L)$ is integral and $t=\Theta(n/(HL^2))$. All these sizes grow by powers. Also $Pt\le u/L$, $P/u$ decays by a power and $t\le N$. For $Z$ we use $T_0'$ as the number of labels in [(G1)](#eq-G1). Both $\Delta/T_0'$ and $gq=\Theta(L/(nP_j))$ decay by powers. The two inequalities needed for the cost of the word and the recipients are

<a id="eq-D5"></a>

$$
 nH\le ND^{-2\lambda}/L^{5/2},\qquad
 D^{2\lambda+C}\le ND^{-2\lambda}/L^5 .
\tag{D5}
$$

The ratios of right to left sides are $D^{(S-B-5\lambda)/2}$ and $D^{F-C-5\lambda}$. At depth five the choice $\lambda=1/10$ works, whereas using $(F-C)/5=1/8$ gives first exponent $-1/16$. At depth six $\lambda=7/16$ works, whereas using $(S-B)/5=9/20$ gives second exponent $-1/16$. No fixed power of $L$ could compensate for either loss.

## 16. Finding addresses inside one class of words

### 16.1 Early bits and late paths

Use the sizes in [(D4)](#eq-D4). The two sides use disjoint positions in a word $(U,V)$ whose strings are independent and uniform before conditioning. At a node or candidate with two strings of length $k$ measure the bit

<a id="eq-E1"></a>

$$
 z(U_i,V_i)=\sum_{\nu=1}^k U_{i\nu}V_{i\nu}\pmod 2 .
\tag{E1}
$$

On each side an early full binary tree has $R$ leaves. At its level with $b$ parents, give each parent a square of $a_b^2$ candidates where $a_b=\lceil\sqrt{P/b}\rceil$. Measure every candidate. Each side also has $P$ late full binary trees with $t$ leaves, one per $(p,a,f)\in[R]\times[c]\times[c]$, where $[k]=\{1,\ldots,k\}$. Each late parent uses one bit. In each late tree measure only the actual path, of length $\log_2 t$, following the child indicated by [(E1)](#eq-E1).

A level belongs to one side and one kind of tree, counting all $P$ late trees together. At a level with $m'$ candidates or nodes set

<a id="eq-E2"></a>

$$
 k=\left\lceil u/(L m')+100L\right\rceil .
\tag{E2}
$$

Each half of the full word has $O(u)$ bits. Indeed $P\le b a_b^2\le4P$, there are fewer than $Pt$ late parents per side and $O(L)$ levels. Hence $\sum m'=O(PL+Pt)=O(u/L)$ by the polynomial gap in $P/u$. Write $D^*$ for all measurements, using individual early bits and one path per late tree.

### 16.2 A record depending on the second half alone

Let $T$ be any deterministic function of $V$ alone with log range $o(u/L)$. In this section $T$ denotes a record, not a label count. Then

<a id="eq-E3"></a>

$$
 \operatorname{length}(D^*)-\operatorname{Ent}(D^*\mid U,T)=o(P).
\tag{E3}
$$

Order pairs of strings by levels, early before late, and within a late level by tree and then node. For each $i$ let $P_i^*$ be the conditional law of $V_i$ given $T,V_{<i}$, with deficit $d_i=k-\operatorname{Ent}(P_i^*)$ depending on the conditioning. By the chain rule $\sum_i\mathbb E d_i=\operatorname{Ent}(T)=o(u/L)$.

The mass $\beta$ of atoms larger than $2^{-k/2}$ in this law is at most $2(d_i+1)/k$. Encoding membership first bounds the entropy by $1+\beta k/2+(1-\beta)k$. For the remaining masses $p_x$, without renormalizing,

<a id="eq-E4"></a>

$$
 \mathbb E_{U_i}\left(\sum_x p_x(-1)^{U_i\cdot x}\right)^2
 =\sum_x p_x^2\le2^{-k/2}.
\tag{E4}
$$

For different vectors flip a coordinate of $U_i$ on which the vectors differ. The cross term cancels. Cauchy's inequality now gives mean absolute signed bias at most $2(d_i+1)/k+2^{-k/4}$. This also bounds the mean entropy deficit of the bit, since concavity on each side of $1/2$ gives $1-h_2(z)\le|2z-1|$.

#### Why late paths have a smaller cost

Use the chain rule on measurements in level order, emitting one bit of each late path at each level, in tree order. For a lower bound on a conditional entropy we can reveal earlier $V$ strings. Together with $U$ these determine the earlier measurements and the current node. Within that tree and level also reveal the strings preceding the node. Partitioning by the node index shows that the remaining law there is $P_i^*$, because the path to it was determined by earlier levels. The future $U$ strings are independent. The choice of node does not use $U_i$.

At a late level with $b$ nodes per tree, a term is charged only if its tree reaches that node. Conditional on all $V$, its probability over $U$ is exactly $1/b$ whenever all ancestor $V$ strings are nonzero. Each ancestor then takes an independent fair bit. The exceptional probability is at most $(\log_2 t)2^{-100L}$ per node. As $d_i$ depends on $T,V_{<i}$, is at most $k$, and the bit deficit is at most one, the total deficit charged at this level is at most

<a id="eq-E5"></a>

$$
 \frac1b\sum_{i\ \text{at level}}
 \left(\frac{2(\mathbb E d_i+1)}k+2^{-k/4}\right)+o(P/L^2).
\tag{E5}
$$

There are at most $Pt$ exceptional indicators to sum and $t\le N$. At early levels use divisor one since every candidate is measured. With $w=b$ late or $w=1$ early, $m'/w\le4P$, hence $1/(wk)\le4PL/u$. Thus the terms in $\mathbb E d_i$ cost $o(P)$ over all levels. Also $\sum_{\mathrm{levels}}1/k=o(1)$. At $m'\le u/L^3$ use $k\ge L^2$. Larger levels occur only among the last $O(\log L)$ late levels by geometric growth and $Pt\le u/L$. There use $k\ge100L$. The exponential terms are smaller still. This proves [(E3)](#eq-E3).

### 16.3 A second record and two prescribed paths

Allow seeds independent of the word. Let $Y$ be any function of the word and seeds with conditional log range $o(P)$ given $U,T$ and the seeds. By the chain rule,

<a id="eq-E6"></a>

$$
 \operatorname{length}(D^*)-\operatorname{Ent}(D^*\mid U,T,\text{seeds},Y)=o(P).
\tag{E6}
$$

This is an average. The seeds may implement choices depending on $U,T$, for example pivot identities. Equivalently one may pre-sample a finite choice at each possible history. The calculation also works given a fixed pre-word environment specifying $T$.

At each early parent choose a uniform row and column independently and a fair orientation bit. Take the selected candidate bit exclusive-or the orientation. Make these choices independently of the whole word, seeds and records. A desired query consists of independent uniform triples $(p,a,i)$ and $(q,b',j')$ in $[R]\times[c]\times[t]$. It asks for early leaves $p,q$ and endpoints $i,j'$ in late trees $(p,a,b')$ and $(q,b',a)$. Here $q$ in a query is a leaf index. Then

<a id="eq-E7"></a>

$$
 \Pr(\text{no }V'\text{ with the same }T,Y
       \text{ at this }U\text{ attains the query})=o(1).
\tag{E7}
$$

Treat a late path as one coordinate of $D^*$. In a fixed order charge each coordinate its bit capacity less its entropy given $U,T$, seeds, $Y$ and preceding coordinates. These nonnegative charges sum to $o(P)$. The joint conditional deficit of a fixed subset is at most its sum of charges, by using fewer predecessors. Select the candidates on the desired early paths using the hidden indices, and the two prescribed late trees. At an early level each candidate enters with probability $1/(b a_b^2)\le1/P$. Each late tree enters with probability $1/P$. The subset is independent of the records and word. Its expected deficit is $o(1)$.

Conditional on the selection, early leaves and modes, the targets are uniform on the product of the chosen alphabets by the independent orientations and late leaf indices. A law of deficit $d_*$ from the log of its alphabet size misses a fraction at most $1-2^{-d_*}\le d_*$ by the entropy bound by log support. Apply this to each conditional law and average. Each point in the support comes from a word $V'$ with this $U$, the same seeds and both records. Different queries may use different words. Physical losses are counted separately.

## 17. Realizing the split construction on the graph

### 17.1 Which pair of data leaves can meet

Use two branches indexed by $e=0,1$. Each crosses a mask with value $[y=e]$ before a left selector, then a data arc and the reverse of a right selector whose root connects to the sink. The two copies of a measurement receive the same strings. Ordinary links are constant. Word edges test bits of $U,V$ or their complements. Additional links, called switches, will be programmed through $Z$.

At an early parent split by a binary tree to the rows, with a switch into each row. Split within a row to all its tests using constant edges. For [(E1)](#eq-E1) keep two parity states, starting at zero. At each pair of bits branch from each state on the first bit by complementary word edges and then from each resulting vertex on the second bit. Toggle the state exactly when both bits are one. Use distinct intermediate vertices to avoid coincident arcs and binary mergers for transitions to the same state. Only the designated state is reachable at each stage. Send the final states to different result ports. This costs $O(k)$ edges and vertices for length $k$. Give each physical occurrence its own position, with consistent settings.

For each column and result, merge incoming paths from all rows by a binary tree. A switch out of each merger admits just the chosen column for both results. Merge the enabled column outputs by result. Four separate switches, one per result-child pair, implement the identity or transposition. Thus one row, one column and the orientation realize the early step. There are $O(a_b)$ switches and $O(a_b^2 k)$ other edges and vertices per parent. A binary tree on one item may be one vertex.

At early leaf $p$ split to $c$ switches. At mode $a$ enable only switch $a$ at every early leaf. After it split by constants to all $c$ late trees $(p,a,f)$, where $f$ is called the color. A late parent uses one test [(E1)](#eq-E1) with constant child links. Thus the left side exposes one leaf per color. On the reversed right side, with early leaf $q$ and mode $b'$, one leaf per color can lead to the sink. In branch $e$ the data connections are precisely

<a id="eq-G7"></a>

$$
 \begin{gathered}
 \text{left }(p,a,b',i)\ \longrightarrow\ \text{right }(q,b',a,j'),\\
 \text{arc value }[X_{(p,a,i),(q,b',j')}=e].
 \end{gathered}
\tag{G7}
$$

Only left color $b'$ and right color $a$ can meet. There is just one possible pair up to block copies, even for different modes. The table has $(Rct)^2=m$ independent bits. If the required early and late paths are present in both copies, the graph answer is

<a id="eq-G8"></a>

$$
 [X_{(p,a,i),(q,b',j')}=y].
\tag{G8}
$$

Missing switches can only delete paths. Summing $b a_b\le2\sqrt{bP}$ over geometrically growing early levels gives $O(\sqrt{RP})=O(K)$ switches. The modes add $K$ per side and copy. Keep separate classes by level, side, copy and kind (row, column or orientation), and one class per mode array, side and copy. There are $O(L)$ classes. Word edges and ordinary vertices total $O(u)$ by [(E2)](#eq-E2). Use inward and outward binary trees with a separate port per incident link where needed to keep the ordinary incident degree at most four. The extra cost is linear in the original degree. A data leaf has just one ordinary network connection.

### 17.2 Five boxes and their fixed interfaces

Take five disjoint collections, each of $3^j$ consecutive matrices as in the matching construction. Use initial width $\lfloor(n-2)/(5(3^j+1))\rfloor$. After $j$ folds the five boxes will serve as a connector, a word box $Q$ and a triple for $Z$. Prescribe every boundary connection and every data bit before any fold, as follows.

#### Connector

Use one label per boundary port index at cut $j$, linking each end back to its start. Partition labels into terminals and a pool as in [(R1)](#eq-R1). Reserve fixed fractions of terminals for links from the source to starts and from ends to the sink.

#### Word and switch interfaces

For the first $w'$ rows of $Q$ give each a private connector terminal with a fixed arc from the terminal end to the row. Give each of the first $w'$ columns another private terminal with a fixed arc from the column to its start. Take $w'$ a small fixed fraction of the width. Join the three boxes for $Z$ in order by fixed index-preserving arcs from end to start at adjacent boundaries. At the two outer sides prescribe the $T_0'$ blocks of [(D4)](#eq-D4) with fixed end-to-start connections within each label. Give each label a block of $\Theta(n/T_0')$ connector terminals with arcs from every such end to all the label's starts. Use another block with arcs from all the label's ends to all those terminals' starts.

#### Data

For every logical data leaf on each side of each copy reserve a private block of $\Theta(n/(Pt))$ connector terminals. Realize [(G7)](#eq-G7) from every end in its left block to every start in its right block. Keep all allocations disjoint. Use at most a sixteenth of the connector terminals for each of the two $Q$ interfaces, two $Z$ interfaces, source and sink classes and four data classes. Equal blocks rounded down suffice since all except the $Q$ allocations use $o(n)$ blocks. There remain $\Theta(n)$ ordinary terminals. These are all the external arcs. The joins give no access to discarded ports, so they have exactly the effect of consecutive boxes on complete crossings.

### 17.3 The first folds and the word placement

Apply [(P8)](#eq-P8) and [(P9)](#eq-P9) using one allocation over the middle boxes of all five collections at each step, with the replacements within each collection. With probability tending to one, at each of the first $j$ cuts,

<a id="eq-D6"></a>

$$
 U_i\le\sqrt\rho\,NP_iH_i,\qquad
 \text{occurrences per position}\le H_i\quad(1\le i\le j).
\tag{D6}
$$

The loss per step is $O(\rho^{1/4}NP_i)$. Since $nP_j$ grows by a power, [(G2)](#eq-G2) holds also at $j$. Apply [(G3)](#eq-G3) through [(G5)](#eq-G5) at $j$ to the connector with individual labels. Its degree scale grows by a power and $q_j$ is polynomially small. Thus [(R1)](#eq-R1) holds with constant length bound and $o(n)$ excluded terminals. Fix a successful history. All processed gates are constants or signed literals over the entire remaining cube. The scores at $G$ are affine there.

Apply [(F2)](#eq-F2) jointly to $G$ on $Q$ and the middle box for $Z$ at scale $H_-$. At most $4U_j/H_-=O(\sqrt\rho A)$ positions close. Select rows and columns independently as in [(F4)](#eq-F4), using the two outside matchings for $Z$. Conditional on the history through cut $j$ and these selections,

<a id="eq-G9"></a>

$$
 \Pr(\text{a specified position of }Q\text{ carries a word occurrence})\le C u/A .
\tag{G9}
$$

Indeed the selected subsets of the $w'$ rows and columns have sizes $\Omega(n)$ with probability tending to one by variance, still so after excluding bad private terminals. For each word occurrence choose uniformly from remaining available open entries in this product with an unused row and column. For small enough $\gamma$, even removing $O(u)$ rows and columns leaves $\Omega(n)$ rows and columns. By [(G2)](#eq-G2) and the closure bound there are still $\Omega(A)$ entries. Sum $O(1/A)$ over $O(u)$ choices. Abort when size conditions fail, contributing zero to later costs. No placement uses the fresh $Z$ marks. Set the rest of the selected product to zero. Outside it, decoys will have no usable entrance or no continuation.

### 17.4 Assigning switches before the last decoy draw

Mark positions in the middle box of $Z$ independently with probability $q$ from [(D3)](#eq-D3). The expected number of closed marks is $O(\sqrt\rho M)$. In the selected product take open marks as live. In the matched graph simplify parallels using [(G6)](#eq-G6), reserving extra live positions for later fixing to zero. By Markov and [(G3)](#eq-G3) through [(G6)](#eq-G6) the preliminary graph satisfies the initial conditions of [(R5)](#eq-R5) with probability tending to one. Take its initial good terminals and core. Only $o(T_0')$ terminals are excluded.

Use the advance terminal and pool partition for $Z$. Reserve disjoint small positive fractions of terminals as mask entry, exit, tail and head sets in the two branches. For access to the connector retain labels with a good connector terminal in the appropriate block. A failed block costs $\Omega(n/T_0')$ bad connector terminals, excluding only $o(T_0')$ labels. Make the following assignments before the last shifts.

Give each switch a private input set and output set of initial good $Z$ terminals with access. First give each set one terminal, costing $O(K)=o(T_0')$. Divide a remaining fixed fraction equally among the $O(L)$ classes and each share approximately equally among its sets. For a class with $s$ switches this gives $\Omega(T_0'/(Ls))$ terminals per set even after rounding, since $s=O(K)$ and $T_0'/(LK)=\Theta(1)$.

Split the switch's predecessor by a binary tree to one good connector terminal for each member of the input set. Feed its successor by a reversed tree from one good connector terminal per output member. Wire the source through distinct good source-link terminals to the two mask entry sets in the same way, with the two exit sets feeding the left roots. Leave the mask tails and heads without active connector access. Link the right roots to good sink-link terminals.

At a data leaf choose one good terminal in its block if possible. Otherwise omit the connection. A failed block costs $\Omega(n/(Pt))$ bad terminals, so $o(Pt)$ leaves per data class are lost. Use the private terminals at the assigned $Q$ positions for word edges. Put every other ordinary vertex at its own unused good connector terminal.

The ordinary links including these trees need $O(T_0'+u)$ connector demands of incident degree at most four and a corresponding number of vertices. Here $T_0'=o(n)$. At fixed depth the capacities in [(R1)](#eq-R1) for the connector, the supply of ordinary terminals and the capacity for injecting word edges are positive multiples of $n$ independent of $\gamma$. The constants in the $O(u)$ bounds are independent of sufficiently small fixed $\gamma$ by [(E2)](#eq-E2). Thus one $\gamma$ can be fixed before the first fold. Route these demands by [(R1)](#eq-R1), setting their paths to one and all other connector entries to zero.

An unused terminal has no incident programmed connector path. In particular a fixed link from an unused $Q$ column reaches a terminal start with no continuation. A terminal leading to an unused $Z$ start cannot be entered at its end. Unused right leaf terminals have no continuation, and only the designated left leaf terminals or $Q$ rows can be entered. Thus even fixed interfaces on pool labels do not permit a path to escape. All connector programming precedes the final decoy values at $G$.

## 18. Two records for the final restriction

### 18.1 A joint estimate on the full cube

Retain for the estimate all independent live $Z$ positions, including unmatched and extra parallel ones, and every $Q$ occurrence assigned to a word bit. For now even distinct copies of the same bit may vary independently. All other entries inside the products are fixed. Use the common decoy law [(4a)](../PROOF.md#eq-4a) outside the products. The offsets may depend on the layout and marks, independently of these fresh shifts and draws. No logical strings have been chosen.

For a gate at $G$ let $s$ count the merged nonzero coefficients on the two boxes at allocation, and $l$ the nonzero live $Z$ coefficients. Let $\mathcal V$ denote variation on this full live cube. A gate is mixed if it varies there and has both a live $Q$ coefficient and $l\ge1$. Put $q'=u/A$, which is eventually at least $q$ since $M=Aq=o(n)$. With costs zero on abort,

<a id="eq-D7"></a>

$$
 \Pr(\mathcal V)=O(q'\sqrt{H_-}),\qquad
 \mathbb E[(1+l)\mathbf{1}_{\mathrm{mixed}}]=O(sq q'\sqrt{H_-}).
\tag{D7}
$$

As in [(F5)](#eq-F5) cover the variation interval by one piece for each live coefficient. Before requiring hits the expected sum of charges is $O(\sqrt{H_-})$ by [(F3)](#eq-F3) and [(F4)](#eq-F4) jointly on the boxes. Conditional on the selections a $Q$ piece needs a hit of probability $O(q')$ by [(G9)](#eq-G9), and a $Z$ piece needs a mark of probability $q$. This gives the first estimate. For a mixed gate, the $Q$ piece has an additional factor $(1+l)\mathbf{1}_{l\ge1}$ of expectation at most $2sq$, independently of that placement. For a $Z$ piece, given its mark, the extra factor has mean at most $2+sq$ and an independent $Q$ hit is required. Thus its multiplier is at most $q(2+sq)\min(1,O(sq'))=O(sqq')$. The charges are uniform in the centers. No independence among different word positions is used.

Let $E^*$ count every outgoing occurrence from varying $G$-gates to later levels, including skips. Using $\sum s\le U_j$, the outgoing bound $W$, and $H_-^{3/2}q=1/L^2$, we get

<a id="eq-D8"></a>

$$
 \mathbb E\sum_{\mathrm{mixed}}(1+l)=O(\sqrt\rho\,u/L^2),
 \qquad \mathbb E E^*=O(\rho uH).
\tag{D8}
$$

Indeed $U_j\le\sqrt\rho A H_-$ and $ND\sqrt{H_-}/A=H$. With probability tending to one placement succeeds, the sum is at most $\rho^{1/4}u/L^2$ and $E^*\le\sqrt\rho\,uH$. These events depend on neither $U$ nor $V$.

### 18.2 The first record protects every mask setting

Draw the independent uniform strings $U,V$ of [(E1)](#eq-E1). For each mixed gate order all $V$ strings by their contribution to its affine score with a fixed tie break. Because $U$ and $V$ occupy separate word positions, the order does not depend on $U$. Use the rank bins of the side-word argument with $2^l\lceil N^6\rceil$ bins at this gate. The combined record $T$ of $V$ alone has log range $O(\rho^{1/4}u/L)=o(u/L)$ under [(D8)](#eq-D8). For fixed $U$ at most $2^l$ cutoffs matter, one per setting of the nonzero live $Z$ coefficients. For each cutoff the probability of a split bin is at most $2/(2^l\lceil N^6\rceil)$, zero for singleton bins. Union over settings and gates gives, with probability tending to one,

<a id="eq-D9"></a>

$$
 G_g(U,V',Z)=G_g(U,V,Z)
 \quad\text{for all }T(V')=T(V),\ \text{all }Z
\tag{D9}
$$

for every gate $g$ of $G$ with a live $Z$ coefficient, where $G_g$ denotes its output. Nonmixed gates of this kind already satisfy the equality. The common-function property can be tested from $U,T$ alone. Later choices of mask cannot split the class at one of these gates.

#### Deleting multiple live inputs

At the reference word delete every live $Z$ input of each $G$-gate varying on $Z$ with $l\ge2$. Let $U'$ denote this additional loss and $R'$ the surviving crossing occurrences varying with $Z$ just after $G$. We have

<a id="eq-D9a"></a>

$$
 \begin{aligned}
 \mathbb E U'&=O(U_jq^2\sqrt{H_-})=O(\sqrt\rho\,M/L^2),\\
 \mathbb E R'&=O(Wq\sqrt{H_-})=O(\rho MH).
 \end{aligned}
\tag{D9a}
$$

For this expectation fix the word independently before the fresh shifts. The $Z$ pieces alone in the joint rank order have expected total charge $O(\sqrt{H_-})$ before hits. Earlier $Q$ decoys count in this order and $Q$ entries within the product are fixed. A second $Z$ hit uses independent marks. A varying sender on $Z$ costs $O(q\sqrt{H_-})$ per occurrence and an earlier skip needs a mark. This argument precedes conditioning on [(D9)](#eq-D9) or on success in [(D8)](#eq-D8). Thus $U'\le\rho^{1/4}M/L^2$ and $R'\le\sqrt\rho MH$ with probability tending to one, using zero on abort.

Do not impose a cap by deleting more positions here. Now set unused and extra parallel positions to zero. Only the additional losses in [(D9a)](#eq-D9a) can damage the preliminary graph. On [(D9)](#eq-D9) both deletion and the count $R'$ are determined by the preceding environment and $U,T$. Every $G$-gate with a live $Z$ coefficient is now constant or the same signed $Z$ literal throughout this class. The other $G$-gates can be arbitrary functions of the word. The same alternatives apply to crossing raw inputs and earlier literals. Thus every score at $J$ has form

<a id="eq-D10"></a>

$$
 F_a(V')+c_a+\sum_i w_{ai}Z_i,
 \qquad T(V')=T(V),\quad U\ \text{fixed}.
\tag{D10}
$$

The functions and coefficients are fixed before programming $Z$.

### 18.3 Routing after the last losses

The loss in [(D9a)](#eq-D9a) is $o(M/L)=o(T_0'\Delta/L)$. By [(R5)](#eq-R5) it removes only $o(T_0'/L)$ more terminals. By [(G4)](#eq-G4) each array from good mask tails to good mask heads still has $\Theta(M)$ positions. Apply [(F2)](#eq-F2) and [(F7)](#eq-F7) to $J$ using [(D10)](#eq-D10) and scale $H$. At most $4\sqrt\rho M$ positions close. Exclude from pivot eligibility alone those with more than $\rho^{1/4}H$ surviving occurrences, costing at most $\rho^{1/4}M$ more exclusions. Each array still offers $\Omega(M)$ choices. Choose one pivot per branch, retaining all nonpivots for fresh decoys.

Join a retained entry to its pivot tail and its head to a retained exit in each branch. A switch is available if each of its sets contains a retained good terminal. Request a path from one such input to one such output. Leave unavailable switches disconnected. Including mask links these are $O(K)=O(T_0'/L)=o(T_0'/B_0)$ demands with disjoint endpoints since $B_0=O(L/\log L)$. Apply [(R1)](#eq-R1). Program only the first path arc with its switch setting and the rest with ones. Use all ones for mask links. Set every other unmentioned position to zero. Path placement depends on the identities but uses neither fresh mask decoys nor the early indices, orientations or modes.

Each path interior lies in its own pool with no active external access. The only entrance to a mask is its chosen tail and the only continuing head is the chosen one. The pair has a unique arc. The external connector links on other labels either lead to terminals with no continuation or require an unentered terminal. A switch can traverse only its own path. Contracting complete crossings therefore proves [(G8)](#eq-G8), including the right side by tracing backwards from the sink.

If a class of $s$ switches loses $e'$ terminals, its fraction of unavailable switches is $O(Le'/T_0')$ by the set sizes. The classes are disjoint, so the sum of these fractions is $o(1)$ by [(R5)](#eq-R5). For a uniform desired path the parent is uniform. With independent ideal indices the row and column are uniform. Charge both column results and all four orientation links at the parent. On either side the mode and the early leaf select a uniform mode switch, and required late leaves are uniform within their data classes. Thus the expected fraction of queries losing a needed switch or data leaf is $o(1)$. Losses may be adversarial before the hidden choices. Still draw those choices ideally, keeping missing switches absent.

### 18.4 A second record before the hidden choices

Let $J_y$ be the tests at $J$ with a nonzero coefficient on either pivot. There are at most $2\rho^{1/4}H$ by the eligibility cutoff. The list does not use the hidden choices. For each such test order $V'$ within the $T$-class by $F_a(V')$ with fixed ties. Record the reference bin among $\lceil N^6\rceil$ bins. The combined record $Y$ has conditional log range $O(\rho^{1/4}HL)=o(P)$. Neither pivot values nor switch offsets enter the order.

Now draw the independent ideal early indices and orientations. Use all $c^2$ mode pairs. With probability tending to one,

<a id="eq-D11"></a>

$$
 \begin{gathered}
 \text{Every test in }J_y\text{ keeps its reference answer on the }(T,Y)\text{ class}\\
 \text{separately for each }y\text{ and each pair of modes.}
 \end{gathered}
\tag{D11}
$$

Indeed conditional on $U,T$, the seeds, indices and orientations, $V$ is uniform in its $T$-class before exposing $Y$. For at most $2H$ gates and $2c^2$ settings there is one cutoff apiece, with split-bin probability at most $2/\lceil N^6\rceil$. These are the actual switch settings, including omissions.

#### Order of averaging

Fix any successful environment through [(D8)](#eq-D8). The word is still uniform. On $U,T$ failing [(D9)](#eq-D9), the $Z$ budgets or the subsequent graph conditions, use a dummy continuation with constant $Y$. On the other classes use $U,T$ and independent seeds for the routing and mask experiment. This defines records with the required range bounds everywhere. Apply [(E3)](#eq-E3) through [(E7)](#eq-E7) without filtering $U,T$ by success, then average over environments. The dummy cases cost $o(1)$ in the original law by the unconditional failure estimates. They need not be rare in every fixed layout.

By [(E7)](#eq-E7), the physical omission bounds and Markov applied to the missed fraction, with probability tending to one all but $o(m)$ desired queries have a common-class witness $V'$ attaining their paths in both copies. By [(G8)](#eq-G8) both settings of $y$ then use the same address and yield opposite answers.

## 19. Decoding without sending a word per query

### 19.1 One list for all mode pairs

At reference let $I$ include every $B'$-gate receiving a $J$-signal that changes between the two values of $y$ for any mode pair. Also include every $B'$-gate with a direct feeder across the cut after $G$ varying with $y$. The latter costs at most $2H$ occurrences. Hold the reference word fixed. For a fixed mode pair the remaining switch settings are independent of the fresh mask decoys given the pivot identities and preceding history. Average over the identities using [(F7)](#eq-F7) at each $J$-sender. Count every outgoing occurrence to $B'$ and sum over the mode pairs. Then

<a id="eq-D12"></a>

$$
 \begin{aligned}
 \mathbb E|I|&\le2H+O(c^2W\sqrt H/M)\\
             &\le2H+O(\rho D^{2\lambda+C}L^2)=o(m/L).
 \end{aligned}
\tag{D12}
$$

Use zero for failed layouts. The last estimate follows from [(D3)](#eq-D3) through [(D5)](#eq-D5), in particular $nH=O(m/\sqrt L)$. The expectation precedes any conditioning on [(D11)](#eq-D11). By Markov $|I|=o(m/L)$ with probability tending to one. Intersect this event with the previous successes.

For each witnessing word the inputs of every $B'$-gate outside $I$ agree at $y=0,1$ for that query. Indeed $J$-gates outside $J_y$ are independent of $y$ on the class by [(D10)](#eq-D10). The others keep their reference values for that mode pair separately at each $y$ by [(D11)](#eq-D11). Agreement of a recipient's own outputs at reference would give too little information.

### 19.2 What the decoder knows before searching

Only $n,d$, the original circuit and fixed conventions are shared. The decoder will search for a word at each query. To make this possible, encode every potentially varying signal through $J$ on the full domain

<a id="eq-D13"></a>

$$
 (V',a,b',y)\in\{0,1\}^{|V|}\times[c]\times[c]\times\{0,1\}.
\tag{D13}
$$

All other choices, including $U$, indices, orientations, decoys and paths, are fixed. The domain includes words outside the recorded class.

#### Logical paths

Send $U$, the indices and orientations, and the availability of logical switches and data leaves in both branches. The strings, orders and polarities follow the fixed design. These fields cost $O((u+K)L)$ bits since word lengths are $O(u)$, there are $O(K)$ switches and $Pt\le u/L$ leaves per side and copy. The decoder can follow a logical path at any word without knowing the data.

#### Crossing occurrences

Send each potentially varying occurrence at cut $j$ by original wire identifier. Its description is a signed bit of $V'$, a signed $y$, or a signed indicator for a specified mode on one side. This follows on the entire domain from the first $j$ folds. Only the first path arc of a switch can change. Including the pivots and all word edges there are $O(u+K+1)$ such positions in $Q,Z$. By [(D6)](#eq-D6) they cost $O((u+K+1)H_-)$ occurrence records, including skips.

#### Gates through the next two levels

For every $G$-gate receiving a named occurrence send a flag indicating whether it varies on [(D13)](#eq-D13). Describe each varying one. Its recipients and slots are known from the circuit. Every such sender varies on the larger cube of [(D7)](#eq-D7), hence all its uses together with the other varying senders' uses number at most $E^*\le\sqrt\rho\,uH$. Describe every $J$-gate receiving such a use or an earlier named skip. Use the original gate order so the identities are known. Omitted $G,J$ outputs are constant on [(D13)](#eq-D13).

For a gate receiving $z$ named occurrences, its score is a known sum on the signals plus one unknown scalar. Order all $2^z$ Boolean tuples by decreasing known sum, even those never realized. Accepting tuples form a prefix with equal contributions treated alike. The prefix length costs at most $z+1$ bits. Thus we have described the gate everywhere in [(D13)](#eq-D13) independently of the length of $V'$. Decode $G$ before $J$. The order uses only the given circuit and requires no representation of real numbers.

### 19.3 Testing a word outside the class

Send the identifiers of $I$. For each requested cell the two modes are prescribed. In a fixed order search all words $V'$ for one meeting both requirements. First, the logical paths must be present in both copies and reach the requested addresses. Second, every known input to every $B'$-gate outside $I$ must be identical at the two values of $y$. Its unknown inputs are constant. Neither test uses any table at $B'$ or any unrevealed data.

The actual common-class witnesses pass both tests for all but $o(m)$ cells. The first qualifying word may be outside the class. At that word the path test still gives [(G8)](#eq-G8) and the input test guarantees the required cancellations directly. On failure transmit the true data bit in the known order of failures.

On the resulting list of at most $2m$ tests, send one accepting prefix length per gate of $I$. The varying inputs are known, including skips, and the omitted earlier outputs are constant. The list was determined before these lengths were needed. Every omitted output term cancels at each successful query, so the score difference is known. Equation [(P12)](#eq-P12) recovers the bit even if the accepting score is zero.

### 19.4 Length and quantifiers

Send counts before lists. Each identifier and count costs $O(L)$ bits. Every gate described by tuples receives at least one named input, so the sum of its $z+1$ costs over these gates is at most twice the named incidence count. A shared $G$ output is charged at each receiver but its occurrences require no new identifiers. Including the flags, missed data and prefixes, the total length is

<a id="eq-D14"></a>

$$
 o(m)+O\left(L\bigl((u+K+1)H_-+|I|+1\bigr)+\sqrt\rho\,uH\right)=o(m).
\tag{D14}
$$

Indeed $H_-/H$ decays by a power by [(P5)](#eq-P5), $K=o(u)$ and $nH=O(m/\sqrt L)$ by [(D5)](#eq-D5). The counting contradiction following [(P13)](#eq-P13) applies to this one decoder, with no restriction on its running time. This proves [(D2)](#eq-D2).

For each fixed $d$ the geometric constants and then the capacity fraction are fixed independently of $X$. All positive power gaps used above then hold for large enough $n$. Floors of the growing quantities lose at most a fixed factor. The number of restriction and routing steps is fixed. On a violating sequence we can take $\rho$ small enough and $n$ large enough for the estimates and the counting contradiction, uniformly at each fixed table. Excluding every such sequence gives $c_d>0$ and a finite $n_d$ valid for all $n\ge n_d$. This argument does not provide a numerical onset.

## 20. Scope and the bootstrapping criterion

The lower bounds count incoming wire occurrences. They give no gate bound of the same orders. In particular, at depth three [(2)](../PROOF.md#eq-2) gives an alternative for the pruned counts. It does not force $B$ alone to have the order in [(1)](../PROOF.md#eq-1). Sharing is unrestricted. Counting distinct senders in [(10)](../PROOF.md#eq-10), [(P11)](#eq-P11) or [(D12)](#eq-D12) could miss recipients with different cutoffs.

The circuit must be correct on every graph, including those used to construct the addresses. No average-case guarantee follows. For example, on uniform adjacency bits the probability of no path is at most $(1/2)(3/4)^{n-2}$ just by considering the direct and two-edge paths. Neither a uniform onset nor a lower bound at growing depth is asserted.

### Chen–Tell

Fix one problem $\Pi$ among balanced Boolean formula evaluation, the $S_5$ word problem and width-five directed layered connectivity. Write $m$ for that problem's own input length. A sufficient condition of Chen and Tell [Theorem 2 and Corollary 3](https://eccc.weizmann.ac.il/report/2018/199/download/#page=3), also stated in [Appendix A.1, p. 70:47](https://drops.dagstuhl.de/storage/00lipics/lipics-vol151-itcs2020/LIPIcs.ITCS.2020.70/LIPIcs.ITCS.2020.70.pdf#page=47), is that for every real $c>1$, for infinitely many constant integer depths $d$, depth-$d$ $\mathrm{TC}^0$ circuits require more than $m^{1+c^{-d}}$ wires to solve $\Pi$. This would imply $\mathrm{NC}^1\ne\mathrm{TC}^0$.

The gain here does not meet that criterion. Dense adjacency with one decision output is a different problem from those compact inputs. A lower bound on the whole graph function does not transfer back to a restriction. Even on the required inputs the exponents would be insufficient. For $d\ge5$ the denominator in [(T3)](#eq-T3) exceeds $80x^2$, so $\delta_d<5\cdot2^{-d}$. At $c=3/2$,

<a id="eq-C1"></a>

$$
 \frac{\delta_d}{c^{-d}}<5(3/4)^d<1\qquad(d\ge6).
\tag{C1}
$$

Finitely many depths cannot satisfy this quantifier. This report proves no separation of $\mathrm{TC}^0$ and $\mathrm{NC}^1$.
