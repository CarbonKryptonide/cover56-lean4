# The covering number C(56, 29, 3)

[![Verification](https://github.com/CarbonKryptonide/cover56-lean4/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/CarbonKryptonide/cover56-lean4/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24588166.svg)](https://doi.org/10.5281/zenodo.24588166)

```math
C(56,29,3)=14.
```

A $(56,29,3)$ covering is a family of 29-element subsets of a 56-point set such that every triple lies in a block. [Cover56.lean](Cover56.lean) states the upper and lower bounds for indexed families. The lower-bound argument passes to the ordinary family of distinct blocks, so repeated blocks cannot evade it.

## Reproduce the verification

Install [Elan](https://github.com/leanprover/elan) and Python 3.10 or later. The project pins Lean and Mathlib 4.19.0. From the project root run

```sh
python3 -B verify_all.py
lake exe cache get
lake build
lake env lean Cover56.lean
```

The Python replay verifies the two explicit coverings and checks the complete finite case analysis using integers and rational numbers. The Lean development checks the structural arguments from the covering hypotheses. The CI workflow checks the two theorem dependency lists and scans all tracked Lean sources for forbidden declarations and tactics.

## Exact audit

### Upper bound and degree floor

Partition the points into eight parts of size seven indexed by the binary vector space $`\mathbb{F}_2^3`$. Its 14 affine planes produce unions of size 28. Pad each union by one point, and check all 27,720 triples in the resulting distinct blocks.

For a pair covering on 55 points by blocks of size 28, every point lies in at least two blocks. Five blocks have fewer than 165 incidences, so some point has degree two. Its two blocks cover the ground set and have two exclusive parts of size 27. The remaining three blocks cover at most 588 of the 729 pairs between the parts, a contradiction. The six pairwise unions of parts of sizes 14, 14, 14, and 13, padded to 28, give the link upper bound. The Python replay checks all 1,485 pairs. Deleting a point from its containing blocks therefore gives the degree floor six. If $L$ is the set of degree-six points and $\eta$ the sum of excesses above degree seven among other points, 13 blocks give $`|L|=15+\eta`$.

### Excluding pairs that share just two blocks

Fix a pair sharing precisely two blocks. Its supporting blocks cover all points and partition the remaining points into exclusive parts of size 27. Let $u,w$ count blocks containing exactly the first or second endpoint. Both are at least four. Each such block contributes at most 196 cross incidences. A block containing neither endpoint contributes at most 210. A cross-pair with multiplicity two is the intersection of one block from each endpoint-only class. Thus the number of these cross-pairs is at most $uw$.

For at most twelve blocks the resulting capacity is at most 2004, below the required 2187. For thirteen blocks the six unordered initial choices are $(4,4),(4,5),(4,6),(4,7),(5,5),(5,6)$. The choices $(4,7)$ and $(5,6)$ fail the initial bound. A saturated pair is a pair sharing exactly two blocks. A second saturated partner of either endpoint would force a loss of 169 cross incidences in one supporting block. The maximum initial slack is 27, so all saturated pairs form a matching.

Each block in one endpoint-only class meets the blocks of the other class in at least 56 total points. An intersection assigned to a saturated cross-pair has size two, and the other intersections have size at most 28. If that block is assigned $k$ saturated cross-pairs, then $56\le2k+28(u-k)$, so $`k\le\lfloor28(u-2)/26\rfloor`$. Applying the bound in both orientations leaves $(4,4)$ and $(4,5)$, with loss budgets 19 and 7.

Another saturated pair wholly within one exclusive part forces a loss of 156 in a neither block. Thus every other saturated pair crosses the exclusive parts. Applying this fact with each saturated pair as the base also rules out a block supporting two such pairs. There are at most four saturated cross-pairs and hence at most five saturated pairs globally. The remaining loss budgets are 15 and 1.

One of the at least 15 degree-six points has no saturated partner. Its five blocks other than its initial supporting block contribute at least 81 opposite-part incidences. For a block contributing $a$ such incidences, the two integer loss inequalities are

```math
196-a(28-a)\ge 4(a-16)+4,\qquad
210-a(29-a)\ge 4(a-16)+2.
```

At most three of its five blocks contain neither endpoint, so the loss is at least 18. This excludes both residual branches.

### Low-row rank and affine capacity

With all distinct pairs sharing at least three blocks, let $R$ be the incidence matrix of degree-six points, $E$ the symmetric matrix of their off-diagonal pair excesses over three, and $\delta$ the vector of excesses with high points. Every low row has weighted excess exactly three, including its entry of $\delta$. Put $A=3I+E$. The Gram matrix and its signless quadratic form satisfy

```math
RR^{\mathsf{T}}=A+3J,\qquad
z^{\mathsf{T}}Az=\sum_{x\lt y} E_{xy}(z_x+z_y)^2+\sum_x\delta_x z_x^2.
```

Each nonzero kernel component uses at least two zero-deficit vertices. Kernel vectors are orthogonal to the all-ones vector, so the rank bound is $`|L|+p\le 2\,\mathrm{rank}\,R`$, where $p$ counts positive deficits. At most twelve blocks would give at least 44 low points, exceeding twice the rank bound of twelve. This excludes deduplication to twelve or fewer blocks.

For thirteen blocks, put $`u=13-\mathrm{rank}\,R`$. Centering the rows preserves their rank and annihilates the all-ones vector, giving $`u\ge1`$ and $`p+2u+\eta\le11`$. Let $F$ be the high points of degree seven that meet every low row in exactly three blocks. Charging each omitted high point to degree excess or pair excess gives $`|F|\ge41-2\eta-3p`$. Their incidence rows lie in an affine space of dimension at most $u-1$. A set of $g$ equal degree-seven rows satisfies $`3(56-g)\le7(29-g)`$, so $g\le8$.

In dimension at most two, a block covering an affine basis covers the whole set. In dimension three with no common block, there are exactly four possible supports. To see this, choose four affine basis rows and, for each omitted row, a block through the other three. Restricting a binary affine combination to those block columns forces each of its affine coefficients to be zero or one. Their sum is one, so the combination is a basis row. The finite audit leaves the following cases.

| Corank | Degree excess and positive deficit count | Number of normal high points |
| --- | --- | --- |
| 3 | (0,4), (0,5), (1,4), (2,3), (3,2) | 29, 26–29, 27–29, 28–29, 29, respectively |
| 4 | (0,3) | 32 |
| 5 | (0,0), (0,1), (1,0) | 41, 38–40, 39, respectively |

### Corank three and four

In corank three at least 26 points use four distinct supports, as one support can occur at most eight times. In affine coordinates their distinct supports are the four corners of the square. Each column is constant or has two ones, and opposite corners share only the $c$ constant-one columns. Their pair multiplicity gives $3\le c\le7$. The four equal support sizes give $c-1$ constant-zero columns. Every low row uses equally many constant-zero and constant-one columns, as it meets every corner in exactly three places. The constant-zero columns require at least $`(c-1)(29-(41-\eta-|F|))\ge28`$ low incidences, while the constant-one columns allow at most $`c(29-|F|)\le21`$.

In corank four the rank budget is tight and yields nine distinct low supports with intersections three. The 32 normal high points give four supports of size eight each. One such fibre has exactly three units of external pair excess per point, so meeting a different eight-point fibre in more than three blocks is impossible. Choose nine low and four high supports. Their row Gram matrix is $`G=\mathrm{diag}(d-3)+3J`$, with nine entries of $d$ equal to six and four equal to seven. It is positive definite, so the rows form a basis. Solving the rational system $Ga=d$ gives the all-ones vector squared length $`d^{\mathsf{T}}a=166/13`$. Its squared length is 13.

### Corank five

When $\eta=p=0$, each of the 15 low rows has zero deficit and weighted low excess three. The total excess 45 is odd, whereas the symmetric zero-diagonal excess matrix has even total entry sum.

Otherwise the rank budget is tight. Every zero-deficit row is in a pair of equal supports, and positive-deficit rows have singleton supports. With $(\eta,p)=(1,0)$ there are eight twins and one exceptional degree-eight point. With $(\eta,p)=(0,1)$ there are seven twins and one low singleton with deficit three, shared among one to three exceptional high points. In both cases the eight distinct low supports have Gram matrix $3I+3J$. Write $`t_i`$ for their column sums. Their first two moments are 48 and 216.

For the $n$ normal high rows, subtract the fixed center $`g_i=(15-t_i)/21`$. Their centered matrix $Z$ lies in the four-dimensional common perpendicular of the low supports and the all-ones vector. The squared norm of $g$ is $27/7$. The nonnegative matrix $`HH^{\mathsf{T}}-3J`$ has row sums at most 35, since a degree-seven point has 203 total pair incidences including itself and meets all other points in at least three blocks. Moreover $`ZZ^{\mathsf{T}}=HH^{\mathsf{T}}-3J-(6/7)J`$. Thus the Gram operator is bounded above by 35 and its trace is $22n/7$. The number of normal rows is 39 in the degree-eight case and $41-r$ for $r=1,2,3$ singleton-deficit exceptions. In every case $22n/7>105$, so the Gram operator has rank four. The perpendicular projector has diagonal $`q(t_i)`$, and the variance on a column of normal total $`a_i`$ is $`V_i`$.

```math
q(t)=\frac{t^2-9t+36}{63},\qquad
V_i=(1-2g_i)a_i+n g_i^2,\qquad
(22n/7-105)q(t_i)\le V_i\le 35q(t_i).
```

The lower bound follows from the trace of the positive semidefinite difference between 35 times the projector and the Gram operator. Here $`a_i=29-2t_i+s_i-d_i`$, where $`s_i`$ indicates the low singleton and $`d_i`$ counts exceptional high incidences. The exact script checks every admissible singleton bit and exceptional column count. It also checks empirical-mean centering independently. The squared norm of the normal column totals is 5869 in the degree-eight case. In the singleton-deficit case it is $6481-309r+2M$, where $M$ is the sum of the pair intersections among the $r$ exceptional rows. The verifier enumerates the possible intersections in each case.

The two moments leave $(1,3^9,6,7,7)$ and $(2,2,3^8,6,6,8)$, with $(0,3^8,6^4)$ possible only for three exceptional high points. A normal row $f$ has weighted sum $`\sum_i(t_i-3)f_i=3`$. The first multiset forces its $t=1$ entry to be zero, contradicting its column total. The second makes the two $t=2$ entries coincide with the $t=8$ entry by reduction modulo three, contradicting their different column totals. The third gives three exceptions with unit excess at the singleton. An exceptional row then has weighted sum 25, but every $`t_i`$ is a multiple of three.

## Attribution

The structural Lean foundations follow Rob Gardiner's MIT-licensed [covering-design development](https://github.com/renidrag/covering/tree/d9886e4709b3987974e6920d98cb4df5345ef922) at v1.2.0, via the Lean 4.19.0 port in [cover58-lean4](https://github.com/CarbonKryptonide/cover58-lean4). The notices for both are preserved in [LICENSE](LICENSE). The exact numerical audit and formalization were developed with AI assistance.

## 中文摘要

本文证明覆盖数 $C(56,29,3)=14$。将 56 个点等分为八组，用二元仿射空间的 14 个平面构造上界。下界先排除只被两个区组覆盖的点对，再用关联矩阵的秩、仿射空间和精确协方差界排除 13 个区组。Python 使用整数和有理数复核所有有限分支，Lean 4.19.0 检查两个定理。
