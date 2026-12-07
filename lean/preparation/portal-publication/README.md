# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum internal arc count of an ornament (Aceska–Lort–Ripperger–Wilcher, Question 1.11)

## Original statement

    For each positive site count $s$ and ornament order $k$, determine the fewest internal arcs among all $s$-site ornaments on $k$ vertices, and identify the pairs for which no such ornament exists. A proposed finite computation enumerates orientations on the labeled ornament vertices and base orders up to $k(k+1)+1$. Prove that it returns the exact minimum for every feasible pair and reports nonexistence for every infeasible pair.

## Source or original work

    Roza Aceska, McKailyn Lort, Allison Ripperger and Zach Wilcher (2026), Questions of minimality for DDMOGs and cycle ornaments, Question 1.11, arXiv:2611.10196v1.

## Definitions and assumptions

    Use Definitions 1.4–1.5 with shift zero. The base is any finite oriented DDMOG with bijective labels $1,\ldots,n$. The ornament is a finite simple oriented graph with $k$ vertices, bijectively labeled $n+1,\ldots,n+k$. At an ornament vertex, weight is the incoming label sum minus the outgoing label sum. A nonzero weight $w$ must satisfy $|w|\le n$ and forces one arc to the base vertex with label $|w|$, directed out of the ornament when $w>0$ and into it when $w<0$. Zero weight gives no cross arc. At each attachment node the incoming and outgoing ornament label sums must agree. There are exactly $s$ such base vertices, and only arcs internal to the ornament are counted. The base order is unrestricted in the definition of feasibility.
