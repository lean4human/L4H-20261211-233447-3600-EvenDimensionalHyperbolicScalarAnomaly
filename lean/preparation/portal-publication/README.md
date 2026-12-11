# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The free scalar anomaly on even-dimensional hyperbolic space

## Original statement

    For every even integer dimension $d\ge 2$, let $A[H^d]$ be the bulk conformal anomaly coefficient of a conformally coupled free scalar field on hyperbolic space with Dirichlet boundary condition. Let $A[S^d]$ be the bulk conformal anomaly coefficient of the same field on the round sphere in the same zeta regularization. Prove the identity.
    
    $$A[H^d]=\tfrac12 A[S^d].$$

## Source or original work

    Tatsuma Nishioka and Yoshiki Sato, Free energy and defect C-theorem in free scalar theory, Journal of High Energy Physics, May 2021, article 074. Section Four dot One dot Two, equation Four dot Twenty-five, on printed page Twenty-six.

## Definitions and assumptions

    Write $d=2m$ with $m\ge 1$. Define the coefficients $\beta_{k,2m}$ by the polynomial identity below. The product for $m=1$ is the empty product and equals $1$.
    
    $$\sum_{k=0}^{m-1}\beta_{k,2m}x^k = \prod_{j=0}^{m-2}\left(x+\left(j+\tfrac12\right)^2\right).$$
    
    Here $B_n(x)$ is the Bernoulli polynomial, $B_n=B_n(0)$ with $B_1=-\tfrac12$, and $\delta_{m,1}$ is the Kronecker delta. The anomaly coefficient is the coefficient of $-\log(\Lambda R)$ in the renormalized free energy, where $\Lambda$ is the ultraviolet cutoff of the zeta regularization and $R$ is the radius. The source gives the following exact expressions for the two coefficients.
    
    $$\begin{aligned}
    A[S^{2m}] &= \frac{(-1)^m}{(2m-1)!}\sum_{k=0}^{m-1}\frac{(-1)^k\beta_{k,2m}}{k+1}\left[B_{2k+2}\left(\tfrac12\right)+(2k+1)2^{-2k-2}\right]+\frac{\delta_{m,1}}{2},\\
    A[H^{2m}] &= \frac{(-1)^m}{2(2m-1)!}\sum_{k=0}^{m-1}\frac{(-1)^{k+1}\beta_{k,2m}}{k+1}\left[2^{-2k-2}+(1-2^{-2k-1})B_{2k+2}\right].
    \end{aligned}$$
