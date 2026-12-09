# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cobucci–Tavakoli conjecture on the ten-setting Greenberger–Horne–Zeilinger (GHZ) witness in odd dimensions

## Original statement

    Define the basis vectors and the list of nine basis-index triples from (V1) by
    $$
    |e_l^{(j)}\rangle=\frac{1}{\sqrt d}\sum_{m=0}^{d-1}\omega^{m(l+jm)}|m\rangle.
    $$
    
    $$
    \begin{aligned}
    L_d=[&(0,0,0),(1,1,d-2),(d-1,d-1,2),\\
         &(0,1,d-1),(1,0,d-1),(0,d-1,1),\\
         &(1,d-1,0),(d-1,0,1),(d-1,1,0)].
    \end{aligned}
    $$
    For the degenerate case $d=1$, the expression $d-2$ is taken as zero, which has the same phase as any integer in that dimension. Define the witness operator of (V2) by
    $$
    \begin{aligned}
    \mathcal W_d={}&3\sum_{l=0}^{d-1}(|l\rangle\langle l|)^{\otimes3}\\
    &+\sum_{(j_1,j_2,j_3)\in L_d}
     \sum_{\substack{0\le l_1,l_2,l_3<d\\l_1+l_2+l_3\equiv0\pmod d}}
     \bigotimes_{k=1}^3 |e_{l_k}^{(j_k)}\rangle\langle e_{l_k}^{(j_k)}|.
    \end{aligned}
    $$
    Use the GHZ vector, fidelity and witness expectation
    $$
    |\mathrm{ghz}_{3,d}\rangle=\frac{1}{\sqrt d}\sum_{l=0}^{d-1}|l,l,l\rangle.
    $$
    
    $$
    F_{\mathrm{ghz}}(\rho)=\langle\mathrm{ghz}_{3,d}|\rho|\mathrm{ghz}_{3,d}\rangle.
    $$
    
    $$
    W_d(\rho)=\operatorname{tr}(\mathcal W_d\rho).
    $$
    Define the genuine multipartite entanglement dimension $D_{\mathrm{GME}}(\rho)$ as the least natural number $r$ for which there are decompositions
    $$
    \rho=\sum_{k=1}^3q_k\sigma_k,\qquad q_k\ge0,\quad\sum_{k=1}^3q_k=1,
    $$
    
    $$
    \sigma_k=\sum_{a=1}^{m_k}p_{ka}|\psi_{ka}\rangle\langle\psi_{ka}|,\qquad
    p_{ka}\ge0,\quad\sum_{a=1}^{m_k}p_{ka}=1.
    $$
    with unit vectors $\psi_{ka}$ having Schmidt rank at most $r$ across the bipartition separating party $k$ from the other two. This is Definition 1 of the paper for three parties, since each $\sigma_k$ then has Schmidt number at most $r$ across its associated cut.
    
    Prove the conjectured inequalities (V3) and (V4) for every odd $d$ and every density state $\rho$:
    $$
    W_d(\rho)\le3+\frac{9D_{\mathrm{GME}}(\rho)}d,
    $$
    
    $$
    F_{\mathrm{ghz}}(\rho)\ge\frac{W_d(\rho)-3}{9}.
    $$
    The universal fidelity inequality (V4) is the density-state form of the conjectured operator comparison (V5):
    $$
    \mathcal W_d\preceq9|\mathrm{ghz}_{3,d}\rangle\langle\mathrm{ghz}_{3,d}|+3I.
    $$

## Source or original work

    Gabriele Cobucci and Armin Tavakoli, “Detecting the dimensionality of genuine multi-particle entanglement”, arXiv:2402.06234v4 (21 August 2024), Science Advances 10, eadq4467 (2024), DOI 10.1126/sciadv.adq4467. Supplementary Material V, “Three-partite witness for odd-dimensional GHZ states”, printed and PDF p. 22, Eqs. (V1)–(V5), especially the paragraph beginning “We have shown this explicitly for odd d ≤ 17 and conjecture it to hold for odd d in general.”

## Definitions and assumptions

    Let $d$ be an odd positive integer and let $\rho$ range over all density matrices on $(\mathbb C^d)^{\otimes 3}$, so $\rho\succeq0$ and $\operatorname{tr}\rho=1$. Write $\omega=\exp(2\pi i/d)$ and use the computational basis $\{|l\rangle:0\le l<d\}$. The nine triples in (V1) index measurement settings with multiplicity. The one-dimensional case is interpreted by the same nine labelled summands and is trivial. The dimension need not be prime.
