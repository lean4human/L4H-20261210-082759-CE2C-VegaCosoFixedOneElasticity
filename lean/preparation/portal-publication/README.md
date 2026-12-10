# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Finite Elasticity of the One-Fixed-Point Skeleton Monoid (Vega Coso)

## Original statement

    Let $M_1$ be the reduced multiplicative monoid of nonempty spectral duality skeletons with exactly one fixed point. By Proposition 4.21, its elements may be identified with finite formal sums $P=\sum_{t\in\mathbb{R}} c_t X^t$ with $c_t\in\mathbb{N}$, $c_{-t}=c_t$ for every $t$, and $P(1)=\sum_t c_t$ odd. Multiplication is given by $X^s X^t=X^{s+t}$ and coefficient convolution. The unit is $1$. An atom is a nonunit that cannot be written as the product of two nonunits in $M_1$.
    
    For each nonunit $P$, let $\mathsf{L}(P)$ be the set of lengths of its factorizations into atoms. This is a nonempty finite set of positive integers. The elasticity of $P$ is $\max\mathsf{L}(P)/\min\mathsf{L}(P)$.
    
    Is the elasticity of $M_1$ finite? Equivalently, is there a real number $R$ such that for every $P\in M_1$ and every pair of nonempty factorizations of $P$ into atoms of lengths $m$ and $n$, one has $n\le Rm$?

## Source or original work

    Juan Antonio Vega Coso, The semiring of spectral duality skeletons: cancellation, characters and factorization, arXiv:2610.23684v2 (2 November 2026), DOI 10.48550/arXiv.2610.23684. §7, item 3, p. 33, “The submonoid f = 1.” The question is also stated in Remark 4.23, p. 25.

## Definitions and assumptions

    The coefficients have finite support in the full additive group $\mathbb{R}$, including for factors used to test atomhood. The fixed-point counts multiply, so every divisor of an element with one fixed point also has one fixed point. Proposition 4.1 therefore supplies existence and bounded lengths of atomic factorizations for each nonunit of $M_1$.
