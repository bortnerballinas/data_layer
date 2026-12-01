# Verified Mathematical Research

Lean proofs in spectral graph theory, finite-scale group growth, quantum measurements, probabilistic automata, positive realization and arithmetic. The statements below identify the precise matrix, graph or group hypotheses used by the proofs.

## Spectral centrality

* **Resolvent versus exponential interlacings.** For two vertices of a finite simple undirected graph with adjacency matrix $A$, take any $k$ distinct admissible positive $\alpha$ at which the two diagonal entries of $(I-\alpha A)^{-1}$ agree. Their diagonal entries of $\exp(tA)$ then agree at $k$ distinct positive times. The main entry point is `GraphClocks.graph_centrality_comparison`. The matrix proof in `GraphClocks.matrix_zeros_force_distinct_zeros` also handles specified resolvent multiplicities. This gives the comparison asked in Deniskin and Benzi's Problem 4. The proof applies the sign-variation principle for Laplace transforms to the spectral exponential sum. See also [Bhaskar and Song, Theorem 4](https://pmc.ncbi.nlm.nih.gov/articles/PMC5175586/). [Problem statement and definition of interlacing](https://arxiv.org/abs/2111.06944)
* **Directed examples.** A loopless 80-vertex digraph has an adjacency matrix that is not diagonalizable over the complex numbers. For its specified vertices the exponential diagonal difference is exactly $2t^2(1-t)$. At $t=1$ the diagonal entries agree while the two length-two closed-walk counts differ. A second example has difference $t^3(t-4)/24$ and a collision at $t=4$ with unequal length-three counts. The endpoints are `AlgebraicCentrality.conjectureCounterexample`, `AlgebraicCentrality.noComplexDiagonalization` and `KautzThree.actual_collision_at_four`. [Vertex distinction with subgraph centrality](https://arxiv.org/abs/2007.08956)
* **Directed word-ball growth.** Let $v(N)$ count products of at most $N$ elements of a finite subset $A$ of a group, and let $b(r)$ also allow the inverses in $A^{-1}$. For $r>0$ the theorem `DirectedBall.two_scale` proves $v(N)\ge\min\{b(r)/2,(1+1/(2r))^N\}$. The exact finite-scale exponential-to-square-root-exponential consequence is `DirectedBall.exponential_to_square_root`.

For positively weighted digraphs, `DirectedClocks.counterexample` gives a negative answer to Deniskin and Benzi's Problem 3 as stated for directed graphs. On two disjoint four-cycles with respective forward/backward arc weights $(3,1)$ and $(4,0)$ (zero means an absent arc), two vertices have different closed-walk counts. Their exponential centrality difference is $(\cos(2t)-\cos(4t))/2$. The theorem establishes infinitely many positive equality times and strict order reversals at two explicit sequences of times. [Problem 3](https://arxiv.org/abs/2111.06944)

## Polynomial growth of positive semigroups

For a finite generating set $A$ in a group, let $b(r)$ count words of length at most $r$ in $A$ and its inverses, and let $v(n)$ use only $A$. For positive integers $C,d$, if $b(Cn)\ge n^d$ at every integer scale, then $v(12 C 3^d n)\ge n^d$ at every scale. The proof counts the boundary of the actual finite sets of positive words. An additional endpoint removes the change of radius: if $n^d\le L b(n)$ throughout, some fixed $K$ satisfies $n^d\le K v(n)$ throughout. See `DirectedPolynomial.polynomial_lower_transfer` and `DirectedPolynomial.same_degree_lower_bound`. The underlying symmetric-group isoperimetric principle is classical. The transfer uses the equality of the boundary counts for each generator and its inverse to control the next positive word ball. [Coulhon and Saloff-Coste (1993)](https://doi.org/10.4171/RMI/138)

For a finitely generated cancellative semigroup of polynomial growth, Grigorchuk’s 1988 theorem supplies its virtually nilpotent group of left fractions and the matching growth degree. The group’s symmetric balls have a polynomial lower bound of that degree. Applying the formal transfer theorem gives the lower bound $c n^d$ requested in Problem 4 of Grigorchuk’s 2026 preprint. If the semigroup convention excludes the empty word, the counts differ by at most one. The fraction-group and virtually nilpotent group theorems are literature inputs to this corollary. [Proof](paper/directed-polynomial-growth.md) [Grigorchuk, Cancellative semigroups of power growth (1988)](https://www.mathnet.ru/eng/mzm4364) · [Problem 4, pp. 6–7](https://arxiv.org/pdf/2611.16279#page=7)

## Quantum measurements and word probabilities

For each positive dimension $d$, take the word law on $d^2$ symbols with initial probability $1/d^2$, repeat probability $1/d$, and transition probability $1/(d(d+1))$ to each other symbol. This law has a normalized $d$-dimensional instrument realization if and only if a SIC (a symmetric informationally complete set of rank-one projectors) exists in that dimension. The equivalence also holds for a stationary instrument. Already the probabilities of the words of length at most two force the SIC projectors and the probabilities of every longer word. See `R47SICWords.short_words_force_all_words` and `R47SICWords.all_words_iff_sic` in `LeanMathResearch/SICWords.lean`. Existence of SICs in arbitrary dimensions remains open.

## Probabilistic automata and nonnegative factorizations

From a nonnegative rational matrix $M$, the construction builds a rational automaton whose transitions are substochastic for each input letter. For every $k$, its word function has a real substochastic realization with at most $k+2$ states if and only if $M$ has a width-$k$ factorization by two nonnegative real matrices. The equivalence quantifies over every input word. The encoding has a polynomial bound on its binary output length, and equality of two word functions has a finite-dimensional matrix certificate. Main declarations include `KWBudget.dyadic_input_reduction`, `PfaBits.complete_binary_size` and `KWCertificate.equal_languages_iff_certificate`. These formal statements cover the semantic reduction, encoded output size and finite-certificate criteria. Chistikov et al. already give the +2 construction for labelled Markov chains and explicitly discuss nonnegative-matrix-factorization hardness for reactive automata after Corollary 5.2. This development proves the displayed all-word reactive formulation directly. [SODA 2017, Proposition 5.1 and Corollary 5.2](https://archive.model.in.tum.de/um/bibdb/kiefer/17CKMSW-SODA.pdf#page=13)

## Positive realization of a two-pole response

Let $M$ be a nonnegative column-stochastic real matrix, $v$ a strictly positive column probability vector, $O$ the all-ones row, and $0<\mu,\lambda<1$. For the sequence

$$H_t=(1-\mu)\mu^t\left(MvO+\lambda^t(M-MvO)\right),\qquad t=0,1,2,\ldots,$$

the minimum dimension among all real state-space realizations $CA^tB=H_t$ is the ordinary rank of $M$. Requiring all three system matrices to be entrywise nonnegative gives minimum dimension equal to the nonnegative rank of $M$. The theorem quantifies over the full response sequence and attains both minima. See `TwoPoleOrders.minimum_orders`.

The explicit column-normalized squared-distance matrices on $2^K+2$ integer points produce responses with fixed decay rates $1/2$ and $1/4$. Each has a three-state real realization and a finite positive realization, and every positive realization needs more than $K$ states. The numbers of inputs and outputs grow with $K$. See `TwoPoleSeparation.exceeds_every_budget`.

## A marked quartic trace lattice

For a specified rank-four integral trace form and marked vectors, `MarkedComplement.classification` computes the entire transporter: it consists of two explicit integer matrices. Exactly one satisfies the mixed mod-5 intertwining equation, and neither equals the pure Frobenius matrix modulo 5. A second pair has an unmarked integral isometry. For each $h\ge1$ it has an integer matrix satisfying both the isometry and vector equations modulo $5^h$ together with the same prescribed Frobenius residue modulo 5. No global integral isometry for this pair has that residue. See `MarkedComplement.marked_local_global_failure`.

The local congruences admit a more specific construction. There is one fixed integral transport $A$ such that, for every $h\ge1$, a matrix $U$ preserves the form and fixes the source vector modulo $5^h$, and $AU^2$ has the prescribed Frobenius residue modulo 5. The certificate clears a denominator prime to 5 in the rational stabilizer. The corresponding global marked integral transport still does not exist. See `SquareMark.square_certificate` and `SquareMark.same_square_class_failure`.

## Reproduce the proofs

This release has a dedicated branch with its own root commit. To get the proof tree directly:

```sh
git clone --single-branch --branch verified-mathematical-research https://github.com/bortnerballinas/data_layer.git Verified-Mathematical-Research
cd Verified-Mathematical-Research
```

With Python 3 and Elan installed, run:

```sh
lake exe cache get
python3 scripts/verify.py
```

The exact Lean version and Mathlib revision are pinned by `lean-toolchain` and `lake-manifest.json`. The verifier builds all modules, compiles their sources with warnings treated as errors, replays them with `leanchecker`, then checks the independently written target types and their transitive axioms. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The recorded output is in `verification/terminal.log`.

The MIT license applies to the materials distributed in this repository. Dependencies retain their own licenses.
