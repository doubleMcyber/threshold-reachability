# Depth-three display crosswalk

The [report](../report/report.pdf) and [Markdown proof](PROOF.md) use the same 34 display tags. Tags (1) through (10) retain the numbers in the audited proof. Lettered tags identify its unnumbered displays or intermediate steps, including calculations made explicit in the audit. The links go to the corresponding formula in the readable proof. The page numbers refer to the accompanying PDF.

The source locators use the section numbers and line numbers of the 257-line text examined in the independent AI audit. The descriptive names identify the statements without requiring that earlier edition. Audit A covers the graph, B the probability law, C the allocation and placement, D the bias bounds, E the coupling, F the lists and decoding, and G the length and size transfer. The scalar comparison concerns the deduction of (1) from (2).

| Report and proof | PDF page | Audited statement or calculation | Audit | Dependencies and checks |
|---|---:|---|---|---|
| [(1)](PROOF.md#eq-1) | 1 | Statement (1), lines 7–12 | G, scalar comparison | Use (2) and (2a), then $\log N=2\log n$. The conversion makes the factor $2^{4/3}$ explicit. |
| [(2)](PROOF.md#eq-2) | 2 | Statement (2), lines 14–25 | A, G | Prune first and classify the surviving wires. Failure of (3) and the transfer in (10c) give the alternatives. |
| [(2a)](PROOF.md#eq-2a) | 2 | Scalar deduction following (2), line 25 | Audit dependency table, (1), and verdict on (1) | The audit sharpens the scalar estimate using $B+M+F\le W$ and the arithmetic-geometric mean inequality. |
| [(3)](PROOF.md#eq-3) | 2 | §1 (3), lines 31–35 | A, G | Take the largest power of two at most the specified cutoff and suppose both costs small for contradiction. This also bounds the index lengths. |
| [(4)](PROOF.md#eq-4) | 3 | §1 (4), lines 37–56 | A | The two branches use the same words. Exactly one accepts. The rejected score is strictly negative even if the accepted score vanishes. |
| [(4a)](PROOF.md#eq-4a) | 4 | §2 decoy law, lines 60–64 | B | Squared amplitudes sum to at most one per cell. Condition on all shifts for the product law. |
| [(5)](PROOF.md#eq-5) | 4 | §2 (5), lines 66–72 | B | Reflect signs, differentiate both tails under (4a), use (5a), and cover closed endpoints. The interval is fixed independently of this collection. |
| [(5a)](PROOF.md#eq-5a) | 4 | §2 integrated derivative, lines 70–72 | B, conditional interval display | Integrate with density $1/2$ given all other shifts. Weighted Cauchy bounds the reciprocal before averaging. |
| [(5b)](PROOF.md#eq-5b) | 5 | §3 allocation parameters, lines 78–80 | C | Set the two scales using the pruned bottom cost and the table length. |
| [(5c)](PROOF.md#eq-5c) | 5 | §3 first squared amplitude, lines 82–86 | C | Rank open positions by decreasing magnitude at the gate. The total load added there is at most $2u/\Delta$. |
| [(6)](PROOF.md#eq-6) | 5 | §3 (6), lines 86–92 | C | Sum (6a) over admissible ranks of one fixed gate, include rank one and average over the eligible pivot. |
| [(6a)](PROOF.md#eq-6a) | 5 | §3 rank estimate, line 92 | C, rank display | Use (5) on earlier available positions, including any closed later. This is a conditional cost for rank at least two. |
| [(7)](PROOF.md#eq-7) | 6 | §3 (7), lines 94–100 | C | Use fresh selector shifts after choosing the pivot. Only its readers participate. The harmonic sum controls closures. |
| [(7a)](PROOF.md#eq-7a) | 6 | §4 rectangle tail, lines 104–114 | C | Fix distinct cells before placement. Combine the heavy-row union bound with (7b) and Markov. |
| [(7b)](PROOF.md#eq-7b) | 7 | §4 exponential moment, lines 108–114 | C | Expand in selection indicators and use joint inclusion bounds. Independent row indicators are unnecessary. |
| [(7c)](PROOF.md#eq-7c) | 7 | §5 centered score, lines 118–122 | C | Evaluate the affine score at the vector of halves after merging live literals. Mark before exposing words. |
| [(8)](PROOF.md#eq-8) | 7 | §5 (8), lines 124–134 | C | Use (7a) on prefixes and sum (8a) with (8b), charging initial live hits and bad layouts separately. |
| [(8a)](PROOF.md#eq-8a) | 7 | §5 block charge, lines 130–132 | C | Four literal occurrences per switch bound the norm. Prefix decoys and (7) give the amplitude for (5). |
| [(8b)](PROOF.md#eq-8b) | 7 | §5 expected square root, line 134 | C, live-count display | Use integrality and concavity separately, then the marginal live bound. |
| [(8c)](PROOF.md#eq-8c) | 8 | §5 expected marks, lines 136–140 | C | Sum (8) over at most $\Delta$ readers. Apply (3) and (5b) before Markov. |
| [(8d)](PROOF.md#eq-8d) | 8 | §6 rank record, lines 144–148 | D | There are $s$ ranks, each put into one of $r^{12}$ bins. The decoder receives no record. |
| [(8e)](PROOF.md#eq-8e) | 8 | §6 centered moment, line 158 | E | At one fixed grid point each group word is uniform after mixing records. The product uses independence across groups. |
| [(8f)](PROOF.md#eq-8f) | 9 | §7 average bias, lines 164–168 | D | Condition on the entire record and the preceding child bits. Average the absolute deviation over these variables. |
| [(8g)](PROOF.md#eq-8g) | 9 | §7 late levels, lines 170–176 | D | The fair child vector loses at most (8d) bits of entropy. Binary entropy and Cauchy give the bound. |
| [(8h)](PROOF.md#eq-8h) | 9 | §7 early tag and error, lines 178–182 | D | For fixed first halves the bin is nondecreasing in the second-half order. Count split tags without conditioning on a fixed tag. |
| [(8i)](PROOF.md#eq-8i) | 10 | §7 heavy mass, lines 184–188 | D | Condition only on the tag and the second-half prefix. Membership in the heavy set costs one bit. |
| [(8j)](PROOF.md#eq-8j) | 10 | §7 second moment, lines 190–194 | D | The first halves remain independent and uniform under this conditioning. Flip one differing coordinate to cancel cross terms. |
| [(8k)](PROOF.md#eq-8k) | 10 | §7 early mean, lines 196–200 | D | Combine (8h)–(8j), the predictor comparison before conditioning on correctness, and the chain rule for deficits. |
| [(9)](PROOF.md#eq-9) | 11 | §9 (9), lines 212–224 | F | A nonreader needs two live groups and possible variation over arbitrary switch words. Sum (9a) over gate supports for the list bound. |
| [(9a)](PROOF.md#eq-9a) | 11 | §9 rank sum, lines 218–224 | F | Use (7a) on the full merged support, the joint live probability and the fair-subset bound conditional on shifts. |
| [(10)](PROOF.md#eq-10) | 12 | §10 (10), lines 230–234 | F | Apply (6) at the original reference once per bottom-to-middle occurrence, plus the direct pivot charge. Preservation is used only afterward. |
| [(10a)](PROOF.md#eq-10a) | 12 | §10 middle tables, lines 236–242 | F | After transmitting words and bottom prefixes the unknown contribution is affine in the query. A positive intercept perturbation reduces ties to strict sign regions. |
| [(10b)](PROOF.md#eq-10b) | 13 | §11 expected length, lines 246–255 | G | Count every data-dependent field. Use unconditional nonnegative charges from (9) and (10) and the loss estimate before conditioning on preservation. |
| [(10c)](PROOF.md#eq-10c) | 13 | §11 scale transfer, line 255 | G, final display | The explicit factor $Q=64C_0$ controls both the power-of-two choice and the denominator in the fan-out term. |

## Steps between displays

- The second interval bound in §3 is the fair-mixture and antichain proof at source line 74, audit B. It still applies conditional on all shifts. It is used in (9a), whereas (8a) uses (5).
- Preservation in §6 corresponds to lines 150–160 and audit E. A cutoff can split one bin when the other groups are fixed. Conditioning on the current record would invalidate the probability estimate.
- The coupling and coverage in §7.4 correspond to lines 202–208 and audit E. The two word marginals, the independent sampling across groups and the expected coverage are established before testing preservation. Only one parent per level is required along any path.
- The prefix representation in §8.1 and the region count in §8.3 follow lines 226 and 236–242, audit F. They count tables, with no finite precision assumption. The decoding and final counting step use lines 246–255, audits F and G.

## Changes beyond typography and phrasing

1. The two original assertions have separate theorem labels. Display (1) writes the absolute constant and the exact factor $2^{4/3}$ for the unit change. The report uses the audit's sharper inequality (2a) in place of the looser scalar estimate. It spells out the uniform choice of constants at (10c).
2. The report states that the lists in (7a) have distinct cells. All uses are ordered prefixes of merged supports. Repeating one cell would leave its inclusion probability unchanged as the nominal list length grows. The report makes the averaging in (6) and the independence of the interval centers explicit.
3. The presentation includes the audit's numerical bounds $1/3$ for the second moment of the other shifts, $27m/32$ for eligible cells, $c_0\sqrt{C_1}>7\ln 2$ for the prefix union bound, the explicit late-level estimate in (8g), and the $3/4$ probability before the final counting step. It specifies how to handle impossible estimated records and how to encode signs at ties.
4. The audit warns against counting distinct senders in place of receiving occurrences. The report adds the literature comparison, verification notes and the AI-use statement. References to alternative arguments that are unnecessary for the proof have been removed.

The hypotheses and conclusions of the two numbered theorems are unchanged. None of the finite checks is a premise of either theorem.
