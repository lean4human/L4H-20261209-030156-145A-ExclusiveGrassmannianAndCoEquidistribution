# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Aceska–Kaczanowski Conjecture 43 on exclusive Grassmannian pairs and co-equidistribution

## Original statement

    Let $F=(f_i)_{i=1}^k$ be a frame of $\mathbb{F}^n$, where $\mathbb{F}$ is $\mathbb{R}$ or $\mathbb{C}$, and let $G=(g_i)_{i=1}^k$ be a dual frame of $F$. Define the coherence of the pair by
    $$\mu(F,G)=\max_{i\ne j}|\langle f_i,g_j\rangle|.$$
    The pair is **exclusive Grassmannian** if $G$ is the unique dual of $F$ attaining the smallest $\mu(F,H)$ over all duals $H$ of $F$. The pair is **co-equidistributed** if for every two column indices $j,\ell$ there exists a permutation $\pi$ of $\{1,\dots,k\}$ such that
    $$|\langle f_i,g_j\rangle|=|\langle f_{\pi(i)},g_\ell\rangle| \qquad (1\le i\le k).$$
    Conjecture 43 asserts that $(F,G)$ is an exclusive Grassmannian pair if and only if it is co-equidistributed.

## Source or original work

    Roza Aceska and McKenna Kaczanowski, Cross-Frame Potential, arXiv:2205.05613v3 (September 2022). Section 4.2, Conjecture 43, p. 17. The definitions are on pp. 3 and 12–16.

## Definitions and assumptions

    The frame families are finite and indexed, with $k\ge n$. Duality means that both reconstruction identities in Definition 3 hold. In orthonormal coordinates the equation $FG^*=I_n$ gives one identity, and its adjoint gives the other. These identities imply that both families span. The maximum over an empty set of off-diagonal indices is taken to be $0$. Co-equidistribution compares entire columns of magnitudes, including diagonal entries. Each competing dual is over the same scalar field as $F$.
