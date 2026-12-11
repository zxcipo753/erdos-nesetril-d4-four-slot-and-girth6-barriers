# Four-Slot Orientations, Girth-Six Four-Clique Geometry, and Structural Barriers for Strong Edge-Coloring of Quartic Graphs

Peiwei Wu and Qian Peng, December 11, 2026.

[Read the note](erdos-nesetril-d4-four-slot-and-girth6-barriers.pdf) | [LaTeX source](paper/main.tex) | [Verification script](verification/verify_pure_stdlib.py)

This research note records structural theorems and exact obstructions for three decomposition frameworks aimed at the Erdős–Nešetřil conjecture for quartic graphs ($\chi'_s(G) \le 20$): four-column two-outgoing-slot orientations ($4 \times 5$), five-matching decompositions ($5 \times 4$), and two-factor decompositions ($2 \times 10$) at girth at least six. The overarching conjecture $\chi'_s(G) \le 20$ remains open.

## Summary of proved results and obstructions

- **Four-Column Two-Outgoing-Slot Orientation Theorem (zero girth assumption):** Every feasible four-slot assignment of a simple quartic graph decomposes $E(G)$ into four star forests $F_1, F_2, F_3, F_4$ whose conflict graphs $J[F_i]$ each admit an explicit orientation $T_i$ with maximum indegree $d^-(T_i) \le 4$ (and $d^- \le 3$ when no defect edges occur). We also show that every $6$-regular graph (including $K_7$) arises as a matching column in a bipartite quartic graph, and that $C_5[I_2]$ is triangle-free and $3$-colorable with $\chi'_s = 20$.
- **Exact Vizing-Repair Cut Criterion and $18$-Vertex Class-$2$ Obstruction $G_{18}$:** A fixed Vizing $5$-edge-coloring repair extends to a four-slot assignment if and only if prescriptions agree on every edge and $p^-(S) \le |\delta(S)|/2$ for all $S \subseteq V(G)$. The explicit $18$-vertex Class-$2$ graph $G_{18}$ defeats both a fixed Vizing repair and disjoint two-column factor palettes, yet admits an explicit unrestricted four-slot assignment with $d^-(T_i) \le 4$ and $5$-colorable columns.
- **Factor-Cycle Multigraph Feasibility:** Whenever $\Gamma(F, B)$ contains vertex-disjoint cycles covering all odd factor cycles (including all common-length $2$-factorizations and unions of two edge-disjoint Hamilton cycles), $G$ admits a feasible four-slot assignment.
- **Five-Matching Simultaneous-Kempe Inequality:** Any proper $5$-edge-coloring minimizing the count $h$ of equal-missing-color edges satisfies $4h \le 2n + L_= - L_{\ne} - \sum_{i<j}\nu_{ij}$.
- **Girth-Six Four-Clique Classification and Exact Neighborhood Identity:** For every $2$-factor $F$ of a quartic graph of girth at least six, $K_F = J[F]$ is $12$-regular, $K_5$-free, its $K_4$'s are precisely the geometric cliques $Q_{xy}$ ($xy \in B$), distinct $K_4$'s share at most $2$ vertices, every $z \in V(K_F)$ belongs to exactly $4$ geometric $K_4$'s, and $|E(K_F[N(z)])| = 15 + |E_G(U_z, V_z)| \le 26$ (equal to $15$ at girth $\ge 7$), yielding $\chi(K_F) \le 11$ and an independent-transversal reduction to $10$.
- **Arbitrary-Girth Cayley Obstructions and Depth-$5$ Tree Lock:** Truncated free associative algebra Cayley graphs over $\mathbb{F}_p$ yield odd-order Class-$2$ quartic graphs of arbitrarily large girth defeating both full-graph $K_4$-transversals and two-triangle-free splits while having $\chi(K_F) \le 5$ and $\chi'_s(G) \le 10$. A certified $364$-vertex depth-$5$ tree witness locks a geometric $K_4$ against all local $1$-moves and adjacent $2$-swaps in the $(3,3,4)$ partition.

## Reproduce the verification

Run from the repository root using Python 3.8 or later (pure standard library, zero `assert` statements, identical deterministic output under `-I -B` and `-O -I -B`):

```sh
OMP_NUM_THREADS=1 python3 -I -B verification/verify_pure_stdlib.py
OMP_NUM_THREADS=1 python3 -O -I -B verification/verify_pure_stdlib.py
```

## Build the manuscript

```sh
shasum -a 256 -c SHA256SUMS.txt
SOURCE_DATE_EPOCH=1796947200 tectonic paper/main.tex
cmp paper/main.pdf erdos-nesetril-d4-four-slot-and-girth6-barriers.pdf
```

## Authors and licenses

- Peiwei Wu. [ORCID](https://orcid.org/0009-0008-3096-1669)
- Qian Peng, corresponding author, qianpeng@student.unimelb.edu.au. [ORCID](https://orcid.org/0009-0009-2486-2485)

The manuscript, LaTeX source, and documentation are licensed under CC BY 4.0. The Python verification script is licensed under the MIT license. [License text](LICENSE) | [Citation metadata](CITATION.cff)
