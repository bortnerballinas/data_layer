# Verified Mathematical Research

Lean proofs for questions in spectral graph theory, finite-scale growth, quantum measurements and probabilistic automata. The statements below identify the precise matrix, graph or group hypotheses used by the proofs.

## Spectral centrality

* **Resolvent versus exponential interlacings.** For two vertices of a finite simple undirected graph with adjacency matrix $A$, take any $k$ distinct admissible positive $\alpha$ at which the two diagonal entries of $(I-\alpha A)^{-1}$ agree. Their diagonal entries of $\exp(tA)$ then agree at $k$ distinct positive times. The main entry point is `GraphClocks.graph_centrality_comparison`. The matrix proof in `GraphClocks.matrix_zeros_force_distinct_zeros` also handles specified resolvent multiplicities. This gives the comparison asked in Deniskin and Benzi's Problem 4. The proof applies the sign-variation principle for Laplace transforms to the spectral exponential sum. See also [Bhaskar and Song, Theorem 4](https://pmc.ncbi.nlm.nih.gov/articles/PMC5175586/). [Problem statement and definition of interlacing](https://arxiv.org/abs/2111.06944)
* **Directed examples.** A loopless 80-vertex digraph has an adjacency matrix that is not diagonalizable over the complex numbers. For its specified vertices the exponential diagonal difference is exactly $2t^2(1-t)$. At $t=1$ the diagonal entries agree while the two length-two closed-walk counts differ. A second example has difference $t^3(t-4)/24$ and a collision at $t=4$ with unequal length-three counts. The endpoints are `AlgebraicCentrality.conjectureCounterexample`, `AlgebraicCentrality.noComplexDiagonalization` and `KautzThree.actual_collision_at_four`. [Vertex distinction with subgraph centrality](https://arxiv.org/abs/2007.08956)
* **Directed word-ball growth.** Let $v(N)$ count products of at most $N$ elements of a finite subset $A$ of a group, and let $b(r)$ also allow the inverses in $A^{-1}$. For $r>0$ the theorem `DirectedBall.two_scale` proves $v(N)\ge\min\{b(r)/2,(1+1/(2r))^N\}$. The exact finite-scale exponential-to-square-root-exponential consequence is `DirectedBall.exponential_to_square_root`.

## Quantum measurements and word probabilities

For each positive dimension $d$, take the word law on $d^2$ symbols with initial probability $1/d^2$, repeat probability $1/d$, and transition probability $1/(d(d+1))$ to each other symbol. This law has a normalized $d$-dimensional instrument realization if and only if a SIC (a symmetric informationally complete set of rank-one projectors) exists in that dimension. The equivalence also holds for a stationary instrument. Already the probabilities of the words of length at most two force the SIC projectors and the probabilities of every longer word. See `R47SICWords.short_words_force_all_words` and `R47SICWords.all_words_iff_sic` in `LeanMathResearch/SICWords.lean`. Existence of SICs in arbitrary dimensions remains open.

## Probabilistic automata and nonnegative factorizations

From a nonnegative rational matrix $M$, the construction builds a rational automaton whose transitions are substochastic for each input letter. For every $k$, its word function has a real substochastic realization with at most $k+2$ states if and only if $M$ has a width-$k$ factorization by two nonnegative real matrices. The equivalence quantifies over every input word. The encoding has a polynomial bound on its binary output length, and equality of two word functions has a finite-dimensional matrix certificate. Main declarations include `KWBudget.dyadic_input_reduction`, `PfaBits.complete_binary_size` and `KWCertificate.equal_languages_iff_certificate`. These formal statements cover the semantic reduction, encoded output size and finite-certificate criteria. Chistikov et al. already give the +2 construction for labelled Markov chains and explicitly discuss nonnegative-matrix-factorization hardness for reactive automata after Corollary 5.2. This development proves the displayed all-word reactive formulation directly. [SODA 2017, Proposition 5.1 and Corollary 5.2](https://archive.model.in.tum.de/um/bibdb/kiefer/17CKMSW-SODA.pdf#page=13)

## Reproduce the proofs

With Python 3 and Elan installed, run these commands from this directory:

```sh
lake exe cache get
python3 scripts/verify.py
```

The exact Lean version and Mathlib revision are pinned by `lean-toolchain` and `lake-manifest.json`. The verifier builds all modules, compiles their sources with warnings treated as errors, replays them with `leanchecker`, then checks the independently written target types and their transitive axioms. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The recorded output is in `verification/terminal.log`.

The MIT license applies to the materials distributed in this repository. Dependencies retain their own licenses.
