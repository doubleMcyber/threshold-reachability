# Fixed-depth display crosswalk

The [report](../../report/report.pdf) and [proof](PROOF.md) share the 67 tags below. The [depth-three crosswalk](../CROSSWALK.md) covers the 34 earlier displays in Sections 1–9. Page numbers are printed page labels, with Roman numerals for the opening pages. The two line columns give exact locations in [report.tex](../../report/report.tex) and [the Markdown proof](PROOF.md).

The source column identifies the reviewed texts by basename and line. In that column PROOF.md is the general restriction argument, distinct from either Markdown proof in this edition. SHALLOW.md covers the small depths. FOLD.md, GEOMETRY.md, ROUTING.md, ADDRESS.md and CHOICES.md supply the restriction and address lemmas. SPLIT.md uses FABRIC.md and FIBER.md for the physical graph and the entropy argument. RESULT.md and VERDICT.md denote the statement and derivations of the independent blind review. PRIORART.md denotes its comparison. These are source locators. All arguments used here are given in the report.

The report specializes the full restriction to depth four and uses the split restriction for every fixed depth at least five. The depth-three proof comes from version 0.1.2. The common notation uses $p_d$ for the full log exponent. Equation numbers with a P prefix refer to the general proof. Numbering gaps reflect specialization and regrouping.

## Main theorem

| Tag | Page | TeX line | Proof line | Source and lines | Dependencies | Change |
|---|---:|---:|---:|---|---|---|
| [(T1)](PROOF.md#eq-T1) | i | 70 | 11 | `RESULT.md` 11–20 | Combine (S2), (1), (P1) and (D2). The depth-one obstruction precedes (S2). | Spells out the cost at the output and the order of quantifiers. |
| [(T2)](PROOF.md#eq-T2) | i | 74 | 20 | `RESULT.md` 22–32 | Use the earlier theorem (1) at depth three. Substitute each remaining depth in (S2), (P1) or (T3). | Transposes the table. The displayed log power includes the full loss. |
| [(T3)](PROOF.md#eq-T3) | i | 82 | 33 | `RESULT.md` 34–43 and `VERDICT.md` 111–124, 168–174 | Diagonalize (P2) and use both inequalities in (D5). See (D1) and (D1a). | Moves the recurrence form of the gain to its derivation. The asymptotic concerns a sequence of exponents. |

## Section 10. Depths one and two

| Tag | Page | TeX line | Proof line | Source and lines | Dependencies | Change |
|---|---:|---:|---:|---|---|---|
| [(S2)](PROOF.md#eq-S2) | 14 | 507 | 63 | `SHALLOW.md` 10–14, 18–67 and `VERDICT.md` 816–831 | Two literal paths exclude depth one. A fixed dense layout and the public least-read pivot leave at most $W/m$ first-gate prefixes. Use (4). | Labels the depth-two counting inequality and bound together. Uses S2 here for depth two, independently of the source's alternate depth-three notation. |

## Section 11. Restricting one circuit level

| Tag | Page | TeX line | Proof line | Source and lines | Dependencies | Change |
|---|---:|---:|---:|---|---|---|
| [(P1)](PROOF.md#eq-P1) | 15 | 518 | 79 | `PROOF.md` 10–28, 63–66 and `VERDICT.md` 125–133 | Specialize the full restriction to $h=1$. Use (P6), (P11) and (P13). | Writes the total power explicitly. The general proof at one fold supplies this case. |
| [(P2)](PROOF.md#eq-P2) | 15 | 530 | 96 | `PROOF.md` 16–19, 45–56 and `VERDICT.md` 111–124 | The coordinates $1+s+b$ and $3b-2(1+s)$ scale by $2$ and $-1/2$. | Separates the common recurrence from the choice of final step. |
| [(P3)](PROOF.md#eq-P3) | 15 | 535 | 106 | `PROOF.md` 39–48 and `SPLIT.md` 27–32 | Use (P2) with the appropriate $D$ and the old $P_i$ in the update for $H_{i+1}$. | Reserves the last split rate for (D3). |
| [(P5)](PROOF.md#eq-P5) | 15 | 542 | 118 | `PROOF.md` 54–61 and `VERDICT.md` 111–124 | Solve the two scalar recurrences after (P2). | Includes the strict growth test for the earlier densities. |
| [(P8)](PROOF.md#eq-P8) | 15 | 550 | 131 | `PROOF.md` 109–137 and `FOLD.md` 110–136 | Initially $U_0\le W$. Induct using (P9) and erase high-exposure positions. | Places the invariant before the single-step estimates. There is no cap at cut zero. |
| [(F1)](PROOF.md#eq-F1) | 16 | 560 | 146 | `FOLD.md` 12–44 and `VERDICT.md` 192–211 | Use the reflected two-tail calculation (4a), (5), (5a). Average the reciprocal bound before exposing any decoy bits. | Gives the explicit constant for a closed interval using the earlier proof. |
| [(F2)](PROOF.md#eq-F2) | 16 | 566 | 157 | `FOLD.md` 46–57 | Use the open-position allocation and sum $j^{-1/2}$ up to $s$. | Uses a general scale $H$ and merged support $s$. |
| [(F3)](PROOF.md#eq-F3) | 16 | 572 | 168 | `FOLD.md` 58–65 | Apply (F1) using at least half the preceding ranks and (F2). Sum the harmonic and three-quarter powers. | Uses the same conditional bound before requiring a mark. |
| [(F4)](PROOF.md#eq-F4) | 16 | 580 | 181 | `FOLD.md` 67–85 | Name rows and columns by box. A heavy row requires many selected columns. Bound the weighted sum on light rows by its exponential moment. | Includes the moment estimate in the text. |
| [(F5)](PROOF.md#eq-F5) | 17 | 586 | 192 | `FOLD.md` 87–108 and `VERDICT.md` 231–250 | Cover the variation interval by one piece for each live coefficient. Apply (F3) and (F4) before requiring marks. A second hit costs another independent mark. | Separates the support estimate from every outgoing use. |
| [(F6)](PROOF.md#eq-F6) | 17 | 595 | 206 | `FOLD.md` 110–136 and `VERDICT.md` 231–274 | Apply (F2), (F5), then charge each crossing skip and each new sender occurrence separately. A cap costs at most $R/H'$ more erasures. | Renames the old crossing count $B_*$ to distinguish it from an exponent. |
| [(P9)](PROOF.md#eq-P9) | 17 | 602 | 218 | `PROOF.md` 117–145 and `VERDICT.md` 255–274 | Insert (P8) into (F6), then use (P3). Markov and the cap give the next cut. | Distinguishes local losses $U$ from the total $U_i$. |
| [(F7)](PROOF.md#eq-F7) | 17 | 611 | 232 | `FOLD.md` 138–158 and `VERDICT.md` 275–285 | Compare through two one-bit flips. Sum (F3) over ranks before dividing by the number of eligible positions in each array. | Uses $\kappa_0$ for a size constant. The same argument allows additional exclusions only from pivot eligibility. |

## Section 12. Keeping paths through successive restrictions

| Tag | Page | TeX line | Proof line | Source and lines | Dependencies | Change |
|---|---:|---:|---:|---|---|---|
| [(G1)](PROOF.md#eq-G1) | 18 | 623 | 249 | `GEOMETRY.md` 11–31 and `VERDICT.md` 119–124 | Use a fixed number of layers, $gT=\Theta(n)$ and polynomial growth of earlier $nP_i$. | Renames the positive growth exponent $\xi$ to avoid the split parameter. $P_i$ always uses the actual marks. |
| [(G2)](PROOF.md#eq-G2) | 18 | 635 | 266 | `GEOMETRY.md` 68–103 and `VERDICT.md` 289–314 | Use the two estimates on matched images before marking. A binomial moment and union bounds give the next estimates. Erasures respect both. | Gives the error relative to $NP_i$ even for small sets. |
| [(G3)](PROOF.md#eq-G3) | 19 | 650 | 286 | `GEOMETRY.md` 105–115 and `VERDICT.md` 316–323 | Apply both parts of (G2) to the images and multiply by $q_h$. | Keeps the small-set error involving $gq_h$. |
| [(G4)](PROOF.md#eq-G4) | 19 | 655 | 296 | `GEOMETRY.md` 115–121 | Apply the additive estimate of (G3), the centered moment and the loss budget. | Explicitly identifies the tail scale. |
| [(G5)](PROOF.md#eq-G5) | 19 | 659 | 305 | `GEOMETRY.md` 123–141 and `VERDICT.md` 316–336 | Use (G1) and the upper mean in (G3). The binomial factorial bound pays for both subset choices and both directions. | Writes the two size conditions as an implication. |
| [(G6)](PROOF.md#eq-G6) | 19 | 669 | 320 | `GEOMETRY.md` 143–160 | Apply (G3) to singletons and all labels. Use the second factorial moment and Markov. | One representative suffices even if earlier erasures are adaptive. |

## Section 13. Routing several paths at once

| Tag | Page | TeX line | Proof line | Source and lines | Dependencies | Change |
|---|---:|---:|---:|---|---|---|
| [(R1)](PROOF.md#eq-R1) | 20 | 680 | 336 | `ROUTING.md` 8–18, 52–65, 104–105 | Use (R2) and (R3) for paths avoiding a forbidden set, then (R4) for disjoint choices. | Lists the numerical promises. Paths have nonempty disjoint interiors and use no direct terminal arc. |
| [(R2)](PROOF.md#eq-R2) | 20 | 694 | 355 | `ROUTING.md` 18–27 | Use (G5) and $k/T\ge1/4$. Degrees count arcs and set sizes count vertices. | No change. |
| [(R3)](PROOF.md#eq-R3) | 20 | 704 | 370 | `ROUTING.md` 29–50 and `VERDICT.md` 337–350 | Prune at a quarter and then an eighth of $D_0$. Apply (R2) to removals and to exceptional terminals in each direction. | Identifies the exceptional endpoints relative to $F$. |
| [(R4)](PROOF.md#eq-R4) | 21 | 712 | 383 | `ROUTING.md` 63–105 and `VERDICT.md` 352–369 | Use degree four and (R3). The avoidance argument minimizes blockers while keeping all earlier blocker sets fixed. | Specifies demand labels on options and gives the full transversal argument. |
| [(R5)](PROOF.md#eq-R5) | 21 | 722 | 398 | `ROUTING.md` 107–137 and `VERDICT.md` 370–381 | Strengthen (R2) using (G5) at $1/128$. Prune the old core after the new losses. Repeat (R3) and (R4) at half scale. | Names the retained subset $T^{**}$. Counts losses from the original assignment. |

## Section 14. Depth four by one full fold

| Tag | Page | TeX line | Proof line | Source and lines | Dependencies | Change |
|---|---:|---:|---:|---|---|---|
| [(P4)](PROOF.md#eq-P4) | 21 | 734 | 415 | `PROOF.md` 41–52, 63–66 and `VERDICT.md` 125–133 | Use (P2), (P3) with $h=1$ and one port per label. | Specializes to depth four. No grouped-label rate for larger depths is used here. |
| [(P6)](PROOF.md#eq-P6) | 22 | 739 | 425 | `PROOF.md` 58–66, 73–79, 94–96 and `VERDICT.md` 125–133 | Use (P4), $W=\rho ND$ and (R1) at polynomial degree. | Displays the depth-four identity with $N/L$. |
| [(P7)](PROOF.md#eq-P7) | 22 | 743 | 434 | `PROOF.md` 81–107 and `VERDICT.md` 436–455 | Use distinct left and right blocks in each branch and reverse the direction relative to programmable positions. | Suppresses block subscripts in the display. Counts independent cells only. |
| [(Q1)](PROOF.md#eq-Q1) | 22 | 753 | 449 | `CHOICES.md` 3–9 | Use (P6) and $r=\Theta(n)$. | Specializes the side-word lemma to this choice of $r$. |
| [(Q2)](PROOF.md#eq-Q2) | 22 | 757 | 458 | `CHOICES.md` 9–21 | Sum over the $\ell$ levels using $\sum b=r-1$. | Here $b$ counts parents. |
| [(Q3)](PROOF.md#eq-Q3) | 23 | 770 | 477 | `CHOICES.md` 53–71 and `ADDRESS.md` 56–77 | The entropy chain rule bounds a prescribed subset by its full-prefix deficits. Sample along desired paths before reading any word. | Includes the subset inequality on the same line as the coordinate definition. |
| [(Q4)](PROOF.md#eq-Q4) | 23 | 777 | 489 | `CHOICES.md` 73–93 and `VERDICT.md` 415–421 | Use diagonal mass and group relative entropy into the positive-excess set and its complement. | Uses the same orientation choices across all desired leaves. |
| [(Q5)](PROOF.md#eq-Q5) | 23 | 787 | 505 | `CHOICES.md` 95–125, `ADDRESS.md` 58–71 and `VERDICT.md` 423–434 | Use (Q3) with path bits first and common uniforms for completion. Count a sparse set of differences. | Gives the distance bound before the subset code. |
| [(P10)](PROOF.md#eq-P10) | 24 | 803 | 526 | `PROOF.md` 154–204 and `VERDICT.md` 436–455 | Use (P7), (Q2), (R1) and (G6). One active mask and one compatible pair of leaves remain. | Describes the unique representative and unusable leaves explicitly. |
| [(P11)](PROOF.md#eq-P11) | 24 | 812 | 539 | `PROOF.md` 206–240 and `VERDICT.md` 457–466 | Use the surviving cap from (P9) and (F7) per outgoing slot, then (P6). All recipients count even if silent at reference. | Specializes levels to two and three. The cap is on surviving direct occurrences before merging. |
| [(P12)](PROOF.md#eq-P12) | 25 | 826 | 558 | `PROOF.md` 273–281 and `VERDICT.md` 468–481 | Apply (P10) with all omitted contributions cancelling separately at each query. Compare (4). | Keeps the strict sign of the score difference even at an accepting tie. |
| [(P13)](PROOF.md#eq-P13) | 25 | 830 | 567 | `PROOF.md` 242–272, 283–291 and `VERDICT.md` 468–481 | Apply (Q5), the first-cut cap, prefix coding, (P6), (P11) and (P12). | Includes the leaf flags and list counts. All messages use the same decoder. |

## Section 15. Separating the word from the switches

| Tag | Page | TeX line | Proof line | Source and lines | Dependencies | Change |
|---|---:|---:|---:|---|---|---|
| [(D1)](PROOF.md#eq-D1) | 25 | 842 | 584 | `SPLIT.md` 9–20 and `VERDICT.md` 111–124, 143–159 | Use (P5) and take the smaller of the two permissible margins from (D5). | Uses $\delta_d$ for the source's $e_d$. |
| [(D1a)](PROOF.md#eq-D1a) | 25 | 849 | 596 | `RESULT.md` 34–43 and `VERDICT.md` 111–124, 168–174 | Substitute (P5) in (D1) and use $2B-C=(-1/2)^h/2$. | Shows explicitly how the two budget choices give the closed form of (T3). |
| [(D2)](PROOF.md#eq-D2) | 26 | 854 | 606 | `SPLIT.md` 11–25, 345–355 and `RESULT.md` 17–38 | Use (D1), (D3) and the contradiction (D14). | Writes the full log exponent in the final notation. |
| [(D3)](PROOF.md#eq-D3) | 26 | 861 | 617 | `SPLIT.md` 27–38 and `VERDICT.md` 143–166 | Use (P2), (P3), (P5) and the last mark rate with its extra $L^2$ divisor. | Shows the changed $P_h$ explicitly. $H_-$ denotes the previous cap. |
| [(D4)](PROOF.md#eq-D4) | 26 | 871 | 632 | `SPLIT.md` 40–53 and `VERDICT.md` 150–166 | Combine (D3) with rounding down, then use $gT_0'=\Theta(n)$ for (G1). | Replaces approximate rounding notation by explicit floors, with $T_0'$ the label count. |
| [(D5)](PROOF.md#eq-D5) | 26 | 880 | 646 | `SPLIT.md` 53–57 and `VERDICT.md` 143–159, 185–188 | The two ratios come from (D1) and (D3). Each exponent is nonnegative by the minimum in (D1). | Adds a hand check at both parities. |

## Section 16. Finding addresses inside one class of words

| Tag | Page | TeX line | Proof line | Source and lines | Dependencies | Change |
|---|---:|---:|---:|---|---|---|
| [(E1)](PROOF.md#eq-E1) | 26 | 891 | 662 | `FIBER.md` 11–30 | Use disjoint strings in the early and late trees. Both branches later read the same strings. | Uses the term measurement for the inner product modulo two. |
| [(E2)](PROOF.md#eq-E2) | 27 | 897 | 673 | `FIBER.md` 31–40 and `VERDICT.md` 673–679 | Use $P\le b a_b^2\le4P$, $Pt\le u/L$ and the polynomial gap $P/u$. | States the bound for both halves of the word. |
| [(E3)](PROOF.md#eq-E3) | 27 | 905 | 686 | `FIBER.md` 42–55, 98–104 and `VERDICT.md` 680–711 | Apply the chain rule to the strings and use (E4), (E5) with the lengths in (E2). | Separates the initial record from the later, conditional one. |
| [(E4)](PROOF.md#eq-E4) | 27 | 911 | 697 | `FIBER.md` 56–66 | Reveal only the earlier second strings and $T$. Pair off-diagonal terms by a flip of a uniform first-string coordinate. | Explicit that the light masses are unnormalized. |
| [(E5)](PROOF.md#eq-E5) | 27 | 921 | 713 | `FIBER.md` 68–104 and `VERDICT.md` 680–711 | Reveal in level and tree order. Average the reach indicator over earlier $U$ given all $V$. Bound the exception separately. | Records the factor $1/b$ for late paths. Early levels use one instead. |
| [(E6)](PROOF.md#eq-E6) | 28 | 930 | 727 | `FIBER.md` 106–120 and `VERDICT.md` 712–723 | Add independent seeds and charge at most the conditional log range of the second record to (E3). | Retains the averaged conditional-entropy statement. |
| [(E7)](PROOF.md#eq-E7) | 28 | 936 | 738 | `FIBER.md` 122–155 and `VERDICT.md` 712–742 | Charge a fixed subset by earlier conditional deficits from (E6). Select desired paths independently. Uniform targets and support size give the miss probability. | Expresses the expected missed fraction as a probability for a uniform desired query. |

## Section 17. Realizing the split construction on the graph

| Tag | Page | TeX line | Proof line | Source and lines | Dependencies | Change |
|---|---:|---:|---:|---|---|---|
| [(G7)](PROOF.md#eq-G7) | 29 | 955 | 762 | `FABRIC.md` 10–59 and `VERDICT.md` 484–503 | Use (E1), (E2) in both copies. Link a leaf only to one whose mode and color exchange roles. | Gives the arc and its value on separate lines to keep both addresses visible. |
| [(G8)](PROOF.md#eq-G8) | 29 | 962 | 774 | `FABRIC.md` 59–68, 262–271 and `VERDICT.md` 495–503, 548–556 | Use (G7), the reversed right tree, one active pivot and the isolation of all unused interfaces. | Makes the physical path condition explicit. Other omissions cannot create a second pair. |
| [(D6)](PROOF.md#eq-D6) | 30 | 983 | 803 | `SPLIT.md` 59–82, `FABRIC.md` 86–135 and `VERDICT.md` 505–525 | Run (P8), (P9) jointly and apply (G2) also at $j$. For the connector apply (G3) through (G5) with one port per label. | Makes the per-position cap and its starting cut explicit. |
| [(G9)](PROOF.md#eq-G9) | 30 | 990 | 815 | `FABRIC.md` 150–177, `SPLIT.md` 84–104 and `VERDICT.md` 516–525 | Use (G2) uniformly after removing $O(u)$ rows and columns and all closed positions. Union over placements. | Uses zero contribution on aborted placements. The choices are independent of the fresh marks in $Z$. |

## Section 18. Two records for the final restriction

| Tag | Page | TeX line | Proof line | Source and lines | Dependencies | Change |
|---|---:|---:|---:|---|---|---|
| [(D7)](PROOF.md#eq-D7) | 31 | 1018 | 848 | `SPLIT.md` 98–129 and `VERDICT.md` 573–603 | Use the full independent cube, the charges of (F3) through (F5), and (G9) independently of the marks in $Z$. | Names the variation event $\mathcal V$. Keeps the multiplier $1+l$. |
| [(D8)](PROOF.md#eq-D8) | 32 | 1025 | 860 | `SPLIT.md` 131–139 and `VERDICT.md` 573–603 | Use (D6) for input supports and $W$ separately for outgoing occurrences. Substitute (D3) in (D7). | Identifies the success thresholds before sampling the word. |
| [(D9)](PROOF.md#eq-D9) | 32 | 1034 | 874 | `SPLIT.md` 141–161 and `VERDICT.md` 604–620 | Charge $2^l$ cutoffs in bins refined by that factor, using the mixed sum in (D8). Nonmixed gates with a live mask coefficient need no record. | Expresses equality of functions over the entire independent mask cube. The first record depends only on $V$. |
| [(D9a)](PROOF.md#eq-D9a) | 32 | 1042 | 888 | `SPLIT.md` 163–188 and `VERDICT.md` 618–634 | Apply (F5) and (F6) to the $Z$ pieces in the joint rank order at an independent reference. Use (D3) and (D6). | Labels the two unconditional estimates together, keeping the $L^2$ saving and no extra cap deletion. |
| [(D10)](PROOF.md#eq-D10) | 33 | 1051 | 902 | `SPLIT.md` 184–195 and `VERDICT.md` 628–644 | Transport the reference deletions by (D9). Use the surviving count in (D9a) only for mask occurrences. | Makes the class restriction part of the formula. No literal claim for arbitrary word functions. |
| [(D11)](PROOF.md#eq-D11) | 33 | 1072 | 928 | `SPLIT.md` 197–229 and `VERDICT.md` 636–649 | Use (D10), the eligibility cutoff and rank bins inside the first record. Union over both pivot values and every mode pair. | Spells out the second record and its timing. Success includes actual settings with missing switches. |

## Section 19. Decoding without sending a word per query

| Tag | Page | TeX line | Proof line | Source and lines | Dependencies | Change |
|---|---:|---:|---:|---|---|---|
| [(D12)](PROOF.md#eq-D12) | 34 | 1090 | 952 | `SPLIT.md` 245–272 and `VERDICT.md` 745–769 | Use (D10) and (F7) before conditioning on (D11), once per recipient and mode pair. Apply (D3) through (D5). | Shows both the direct and reference terms. Counts receivers even when their outputs agree at reference. |
| [(D13)](PROOF.md#eq-D13) | 34 | 1103 | 970 | `SPLIT.md` 274–323 and `VERDICT.md` 770–798 | The first $j$ folds are valid on the full cube. (D6) bounds named earlier slots and (D8) bounds all uses of varying $G$-signals. | Emphasizes that the domain includes words outside both records. The two mode coordinates are independent. |
| [(D14)](PROOF.md#eq-D14) | 35 | 1130 | 1005 | `SPLIT.md` 324–355 and `VERDICT.md` 770–812 | Use (D6), (D8), (D12), (D13), (G8) and (P12). Search before sending the short prefixes, then apply the counting argument of (P13). | Separates costs with identifiers from the $G$ fan-out cost. Restates the fixed-depth onset argument. |

## Section 20. Scope and the bootstrapping criterion

| Tag | Page | TeX line | Proof line | Source and lines | Dependencies | Change |
|---|---:|---:|---:|---|---|---|
| [(C1)](PROOF.md#eq-C1) | 36 | 1147 | 1028 | `PRIORART.md` 255–295 and `RESULT.md` 84–87 | Insert (T3) and bound its denominator by $80x^2$ from below. Use the quantifiers of Chen and Tell, Corollary 3. | Labels the failed rate comparison at a single $c$. This is independent of the input-family obstruction. |

## Steps between displays

- The depth-one diagonal argument and the public layout for depth two use SHALLOW.md lines 10–67. No part of its alternate depth-three proof replaces the earlier report.
- Triple matchings are partial injections fixed before the marks (GEOMETRY.md lines 33–66). The available-arc estimates concern the original independent draws, intersected with the deletion budgets afterwards.
- The depth-four tree placement uses PROOF.md lines 154–204. Its cap counts surviving direct slots at the cut (FOLD.md lines 110–136).
- The five sets of layers and the fixed connector interfaces use FABRIC.md lines 86–148. Switch bundles and the sum of the fractions lost from each class use lines 179–271. The sharper late loss (R5) applies after assignment.
- The order of averaging in Section 18 follows SPLIT.md lines 231–243 and VERDICT.md lines 649–669. Dummy classes are charged in the original law. The decoder uses SPLIT.md lines 274–355 and VERDICT.md lines 770–812.
- The fixed-depth quantifiers and the existence of an onset use VERDICT.md lines 69–109. There is no growing-depth conclusion.

## Other presentations

The [README](../../README.md) repeats (T1) at lines 9–11, (T2) as a table with one row per depth at lines 13–23, and (T3) at lines 25–30. These use RESULT.md lines 11–43. The [comparison of powers](../../PRIORART.md#powers) at lines 21–31 reproduces the numbers in PRIORART.md lines 40–50 of the review, with the columns labelled by problem and source. Its depth-three comparison at lines 71–74 comes from version 0.1.2.
