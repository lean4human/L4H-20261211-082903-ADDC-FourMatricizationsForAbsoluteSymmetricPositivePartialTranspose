# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The four-matrix criterion for absolute symmetric PPT in local dimension four

## Original statement

    Let $\rho$ be any quantum state on the ten-dimensional symmetric subspace $S=\operatorname{Sym}^2(\mathbb C^4)$ of $\mathbb C^4\otimes\mathbb C^4$, and let $P_S$ be the orthogonal projection onto $S$. The conjecture is that $\rho$ is absolutely symmetric PPT if and only if all four matrices below are positive semidefinite for its ordered eigenvalues $\lambda_1,\ldots,\lambda_{10}$.
    
    $$
    M_1=\begin{pmatrix}
    2\lambda_{10}&\lambda_3&\lambda_2&\lambda_1\\
    \lambda_3&2\lambda_4&\lambda_5&\lambda_6\\
    \lambda_2&\lambda_5&2\lambda_7&\lambda_8\\
    \lambda_1&\lambda_6&\lambda_8&2\lambda_9
    \end{pmatrix},
    \qquad
    M_2=\begin{pmatrix}
    2\lambda_{10}&\lambda_3&\lambda_2&\lambda_1\\
    \lambda_3&2\lambda_4&\lambda_5&\lambda_7\\
    \lambda_2&\lambda_5&2\lambda_6&\lambda_8\\
    \lambda_1&\lambda_7&\lambda_8&2\lambda_9
    \end{pmatrix}.
    $$
    
    $$
    M_3=\begin{pmatrix}
    2\lambda_{10}&\lambda_6&\lambda_2&\lambda_1\\
    \lambda_6&2\lambda_5&\lambda_4&\lambda_3\\
    \lambda_2&\lambda_4&2\lambda_7&\lambda_8\\
    \lambda_1&\lambda_3&\lambda_8&2\lambda_9
    \end{pmatrix},
    \qquad
    M_4=\begin{pmatrix}
    2\lambda_{10}&\lambda_7&\lambda_2&\lambda_1\\
    \lambda_7&2\lambda_5&\lambda_4&\lambda_3\\
    \lambda_2&\lambda_4&2\lambda_6&\lambda_8\\
    \lambda_1&\lambda_3&\lambda_8&2\lambda_9
    \end{pmatrix}.
    $$
    
    Here absolute symmetric PPT means that $P_S(U\rho U^*)^\Gamma P_S$ is positive semidefinite for every unitary $U$ on $S$. Before the partial transpose $\Gamma$ on the second tensor factor, extend $U\rho U^*$ by zero on $S^\perp$.
    
    By Theorem One of the paper, this is equivalent to the following spectral assertion. For every ordered state spectrum, the four matrices above are positive semidefinite if and only if every symmetric matricization of the spectrum is positive semidefinite. To form such a matricization, fill the upper triangle, including the diagonal, with the ten entries in any order, put zeros below it, and add the transpose.

## Source or original work

    Gabriel Champagne, Nathaniel Johnston, Mitchell MacDonald, and Logan Pipes posed this conjecture in the first arXiv version of Spectral properties of symmetric quantum states and symmetric entanglement witnesses, in Section Four, subsection One, Conjecture One, on printed page fourteen. They return to it in Section Six, item d, on printed page twenty. The journal article appeared in Linear Algebra and its Applications in 2022.

## Definitions and assumptions

    The state $\rho$ is Hermitian positive semidefinite and has trace one. Its eigenvalues on $S$, counted with multiplicity, satisfy $\lambda_1\ge\cdots\ge\lambda_{10}\ge0$ and $\sum_{j=1}^{10}\lambda_j=1$.
