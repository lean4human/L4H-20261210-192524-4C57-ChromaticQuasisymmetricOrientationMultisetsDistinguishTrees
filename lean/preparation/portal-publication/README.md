# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Orientation multisets of chromatic quasisymmetric functions distinguish finite trees

## Original statement

    Let $G$ and $H$ be finite undirected simple trees. For an orientation $D$ of a finite undirected simple tree, let $X_D(\mathbf{x},t)=\sum_c t^{\operatorname{asc}_D(c)}\prod_{v\in V(D)}x_{c(v)}$, where $c$ ranges over proper colorings of the underlying tree by positive integers and $\operatorname{asc}_D(c)$ counts arcs $a\to b$ with $c(a)<c(b)$. Here a coloring is proper if the endpoints of every edge receive distinct colors. For each tree $T$, let $M(T)$ be the multiset with one entry $X_D(\mathbf{x},t)$ for each orientation $D$ obtained by choosing a direction for every edge of $T$. Equal functions from different orientations contribute separate copies. Prove that $M(G)=M(H)$ implies $G\cong H$ as undirected graphs. Equivalently, nonisomorphic finite trees have different multisets.

## Source or original work

    Jean-Christophe Aval, Karimatou Djenabou, and Peter R. W. McNamara. Quasisymmetric functions distinguishing trees. Algebraic Combinatorics 6(3) (2023), 595–614. DOI 10.5802/alco.273.
    
    §5.4, Question 5.5, p. 613. “Given an undirected tree $G$, construct the multiset $\{X_{\vec G}(\mathbf{x},t)\}_{\vec G}$ as $\vec G$ varies over all orientations of $G$. Do the same for a different undirected tree $H$. Are the multisets for $G$ and $H$ always different?”
    
    §2.1, Definition 2.1 and equation (2), p. 597.
    
    Let $\vec G=(V,E)$ be a directed graph. Given a proper coloring $\kappa:V\to\mathbb P$ of $\vec G$, we define an ascent of $\kappa$ to be a directed edge $(v_i,v_j)\in E$ with $\kappa(v_i)<\kappa(v_j)$, and we let $\operatorname{asc}(\kappa)$ denote the number of ascents of $\kappa$. The chromatic quasisymmetric function of $\vec G$ is
    \[
    X_{\vec G}(\mathbf{x},t)=\sum_\kappa t^{\operatorname{asc}(\kappa)}
    x_1^{\#\kappa^{-1}(1)}x_2^{\#\kappa^{-1}(2)}\cdots
    \]
    where the sum is over all proper colorings of $\vec G$.

## Definitions and assumptions

    The trees are finite undirected simple graphs. For each orientation $D$, the coefficient of $t^k\prod_i x_i^{m_i}$ counts proper colorings with $k$ ascents and exponent profile $m$. The multiset includes each choice of edge directions once and retains all copies of repeated coefficient functions. Lean indexes the positive integer colors from zero.
