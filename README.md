# Verified Mathematical Research

Lean proofs for questions in spectral graph theory and finite-scale growth. The statements below identify the precise matrix, graph or group hypotheses used by the proofs.

## Spectral centrality

* **Resolvent versus exponential interlacings.** For two vertices of a finite simple undirected graph with adjacency matrix $A$, take any $k$ distinct admissible positive $\\alpha$ at which the two diagonal entries of $(I-\\alpha A)^{-1}$ agree. Their diagonal entries of $\\exp(tA)$ then agree at $k$ distinct positive times. The main entry point is `GraphClocks.graph_centrality_comparison`. The matrix proof in `GraphClocks.matrix_zeros_force_distinct_zeros` also handles specified resolvent multiplicities. This gives the comparison asked in Deniskin and Benzi's Problem 4. [Problem statement and definition of interlacing](https://arxiv.org/abs/2111.06944)
* **Directed examples.** A loopless 80-vertex digraph has an adjacency matrix that is not diagonalizable over the complex numbers. For its specified vertices the exponential diagonal difference is exactly $2t^2(1-t)$. At $t=1$ the diagonal entries agree while the two length-two closed-walk counts differ. A second example has difference $t^3(t-4)/24$ and a collision at $t=4$ with unequal length-three counts. The endpoints are `AlgebraicCentrality.conjectureCounterexample`, `AlgebraicCentrality.noComplexDiagonalization` and `KautzThree.actual_collision_at_four`. [Vertex distinction with subgraph centrality](https://arxiv.org/abs/2007.08956)
* **Directed word-ball growth.** Let $v(N)$ count products of at most $N$ elements of a finite subset $A$ of a group, and let $b(r)$ also allow the inverses in $A^{-1}$. For $r>0$ the theorem `DirectedBall.two_scale` proves $v(N)\\ge\\min\\{b(r)/2,(1+1/(2r))^N\\}$. The exact finite-scale exponential-to-square-root-exponential consequence is `DirectedBall.exponential_to_square_root`.

## Reproduce the proofs

With Python 3 and Elan installed, run these commands from this directory:

```sh
lake exe cache get
python3 scripts/verify.py
```

The exact Lean version and Mathlib revision are pinned by `lean-toolchain` and `lake-manifest.json`. The verifier builds all modules, compiles their sources with warnings treated as errors, replays them with `leanchecker`, then checks the independently written target types and their transitive axioms. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The recorded output is in `verification/terminal.log`.

The MIT license applies to the materials distributed in this repository. Dependencies retain their own licenses.
