# Polynomial growth of positive words in a group

Let $A$ be a finite subset of a group. Define $v(n)$ as the number of products of at most $n$ elements of $A$, including the empty product. Define $b(n)$ by allowing letters of $A^{-1}$ as well.

**Theorem.** For every positive integer $d$, a lower bound $b(n)\ge c n^d$ for all $n\ge1$, with $c>0$, implies $v(n)\ge c' n^d$ for all $n\ge1$, with $c'>0$. More explicitly, if $C\ge1$ is an integer and $b(Cn)\ge n^d$ for all $n$, then
$$
v(12 C 3^d n)\ge n^d\qquad(n\ge0).
$$
The theorem applies to any group and does not assume that every element has a positive-word representation.

**Proof.** Write $F$ for the positive ball of radius $j$. For any group element $g$, write $e(g)=|g F\setminus F|$. Then $e(g^{-1})=e(g)$, and $e(gh)\le e(g)+e(h)$. For $s\in A$, the set $sF\setminus F$ lies in the next positive shell, so $e(s)\le v(j+1)-v(j)$. If $b(r)\ge2v(j)$, count pairs of elements in $F$. Each pair determines just one left displacement, giving
$$
\sum_{g\in B(r)}|g F\cap F|\le |F|^2.
$$
Some $g\in B(r)$ therefore has $e(g)\ge |F|/2$. Its word of length at most $r$ gives
$$
v(j)\le 2r\,[v(j+1)-v(j)].
$$
This is the inverse-volume isoperimetric argument of Coulhon and Saloff-Coste applied to the positive word ball. [Coulhon and Saloff-Coste (1993)](https://doi.org/10.4171/RMI/138)

For the explicit statement put $D=12C3^d$. Radii zero and one start a strong induction on $n$. For $n\ge2$ put $k=\lfloor n/2\rfloor$, so $k\ge1, n\le3k, n-k\ge k$. Suppose $v(Dn)<n^d$. Throughout the interval from $Dk$ to $Dn$ we may use the same $r=2Cn$, since $b(r)\ge(2n)^d\ge2n^d$. Each of the $D(n-k)$ increments satisfies $2r\Delta v\ge v(Dk)\ge k^d$. Their sum gives
$$
2r\,[v(Dn)-v(Dk)]\ge D(n-k)k^d\ge Dk^{d+1}\ge 2r n^d.
$$
The last inequality uses $n\le3k$. This contradicts $v(Dn)<n^d$. For a pointwise constant choose $C\ge1$ with $c C^d\ge1$ and take $k=\lfloor n/D\rfloor$. If $n\ge D$, then $k\ge1$, $n\le2Dk$, and $v(n)\ge k^d\ge(n/(2D))^d$. If $n<D$, the empty word suffices.

**Application to Grigorchuk's Problem 4.** Suppose $S$ is a finitely generated cancellative semigroup with finite limiting exponent $d=\lim_{n\to\infty}\log v(n)/\log n$ as in display (2.1) of the 2026 paper. In particular $v(n)\ll n^{d+1}$. Grigorchuk's theorem for cancellative semigroups of polynomial growth, recalled immediately before Problem 4, supplies the embedding of $S$ into its virtually nilpotent group of left quotients. It identifies $d$ with the Bass–Guivarc'h degree of that group. The symmetric balls in the group therefore satisfy $c n^d\le b(n)\le C_1 n^d$. A positive word gives the same element whether read in $S$ or in its group of left quotients. Applying the theorem gives the requested uniform lower bound. The upper bound follows from $v(n)\le b(n)$. A convention excluding the empty word changes a ball by at most one. Finite groups give the constant-degree case directly. The constant-factor lower bound had already been identified as missing after Theorem 8.7 in Grigorchuk’s earlier survey. The additional question about a limiting ratio requires more than the two-sided estimates established here. [Earlier survey, §8, p. 20](https://arxiv.org/pdf/1111.0512v4#page=20) · [Original question and cited polynomial structure theorem, pp. 6–7](https://arxiv.org/pdf/2611.16279#page=7)

The full comparison of positive and symmetric balls is in `DirectedPolynomial.same_degree_lower_bound`. The application uses Grigorchuk's 1988 polynomial structure theorem and the Bass–Guivarc'h estimate as published results. These external theorems are not part of the Lean module. No assumption of residual finiteness enters the comparison. General intermediate-growth and exponential-fraction-group questions are separate.
