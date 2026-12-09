# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Fokkink and Rust’s Three-Letter Substitution Question for 3-Splythoff Nim

## Original statement

    List all nonzero $\mathcal P$-positions of 3-Splythoff Nim in increasing order of the smaller pile size $A_n$. Write the resulting sequence as $(A_n,B_n)_{n\ge 0}$, where $A_n\le B_n$. A $\mathcal P$-position is a position in which the player to move loses under optimal play. Define the step between consecutive entries by
    $$
    s_n=(A_{n+1}-A_n,\ B_{n+1}-B_n)\qquad(n\ge 0).
    $$
    
    Is there a one-to-one assignment $d:\{0,1,2\}\to\mathbb Z^2$ of letters to step vectors, an infinite word $w=w_0w_1w_2\cdots$ that uses all three letters, and a substitution $\sigma$ on $\{0,1,2\}$ such that
    $$
    d(w_n)=s_n\quad(n\ge 0),\qquad \sigma(w)=w\,?
    $$
    The substitution replaces each letter by a nonempty finite word, at least one of length at least two, and acts on $w$ by concatenation. Equivalently, the image of each finite prefix of $w$ is a prefix of $w$.
    
    The first three steps in Table 10 are $(1,6)$, $(1,4)$ and $(2,6)$, coded by $0$, $1$ and $2$ respectively. The authors suggest the candidate $\sigma(0)=01$, $\sigma(1)=2$, $\sigma(2)=01$, where $01$ denotes the two-letter word.

## Source or original work

    Robbert Fokkink and Dan Rust, A Modification of Wythoff Nim, arXiv:1904.08339v2 (18 November 2019). §10, printed pp. 18–19, Table 10 and the case a = 3 in the second sentence of the closing Question.

## Definitions and assumptions

    There are two piles of nonnegative integer sizes, with the smaller written first. Under normal play, a player with no legal move loses. One may remove a positive number of counters from just one pile, or remove positive numbers $r$ and $s$ from the two piles, respectively, with $|r-s|<3$. In either case the piles must contain at least the numbers removed. If the two-pile removal clears one pile, the player may split a remaining pile into two nonempty piles in the same move. Each move strictly decreases the total number of counters. The terminal position $(0,0)$ is a $\mathcal P$-position. The step sequence starts at the first nonzero table entry, $(1,4)$.
