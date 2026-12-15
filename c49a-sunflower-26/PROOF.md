# How the certificate works

## Encoding

Each row of [edges26.txt](Replay49/edges26.txt) gives a source state, a destination state and a list number. List number 7, for example, means the masks in [7.txt](Replay49/7.txt). The smaller [edges20.txt](Replay49/edges20.txt) uses the same lists. A walk begins and ends in state 0 or 1. Write its starting bit, one chosen 24-bit word for each step on fresh coordinates, and the complement of the final bit. A walk of length $k$ uses $24k+2$ points.

## Why three different sets cannot form a sunflower

Call a triple compatible if its pairwise intersections are equal, allowing repeats. This happens exactly when no coordinate has two ones and a zero. [direct.cpp](Replay49/direct.cpp) enumerates the compatible ordered triples of words from the high bit down. [verify.py](Replay49/verify.py) counts them from the low bit up, merging identical suffixes. It compares the full tables.

After the first bit the sorted state triples are 000, 001 and 111. For every reachable triple, the checker follows every triple of edges with a positive compatible count. Sorting a state triple is safe because the predicate is symmetric. The checker keeps the pairing between each edge and its source. For 26 states it reaches 1,365 sorted triples. It rules out 011. The complemented final bit rules out 001, leaving only 000 and 111 at the end.

Whenever the three destinations coincide, the three sources coincide too. The count on this repeated edge equals the size of its list. Constant word triples already account for the full count, so all three words agree. Working backwards forces identical walks. This also proves injectivity, since two walks with the same output would give a compatible triple by repeating one of them.

### Reverse check

A second test follows incoming edges without sorting, starting at every compatible final triple. It checks that every surviving step from a constant triple stays constant with identical words. As controls, both tests and a short direct count reject a changed diagonal count and a misdirected loop.

## From counts to growth

Let $M_{ij}$ be the number of words on edge $i$ to $j$, or zero for a missing edge. Let $u$ indicate the two endpoint states. The family has size $u^T M^k u$. For the 26-state graph set $q=157059527326110261410/10^{20}$.

[Vector.lean](Walk49/Vector.lean) checks $Mw \geq \rho w$ and [Growth.lean](Walk49/Growth.lean) checks $q^{24}<\rho$ using rational arithmetic. Here $w_1=10^{38}$ and each entry is at most $10^{38}$. Every state can reach an allowed endpoint in exactly six steps, so $M^6u \geq w/10^{38}$. Multiplying by $M^k$ gives at least $\rho^k$ accepted walks at length $k+6$. The fixed overhead disappears in the exponential rate.

### Finite integer witness

The separate [integer replay](Replay49/rate.py) starts with $A_0=\lfloor 10^{80}M/q^{24}\rfloor$ and iterates $A_{r+1}=\lfloor A_r^2/10^{80}\rfloor$ entrywise. These roundings give lower bounds. At $r=62$ the witness has $u^T A_r u>1.01\cdot 10^{80} q^2$. Taking Cartesian powers on disjoint grounds preserves the strong property proved above. This gives another strict lower bound without computing eigenvalues numerically.

## Finite proof in Lean

[Walk.lean](Walk49/Walk.lean) proves the general composition and counting argument. [States.lean](Walk49/States.lean) supplies the relation and endpoint bits. Each row of [Data.lean](Walk49/Data.lean) describes a Cartesian product on 4, 10 and 10 bits. [BitProof.lean](Walk49/BitProof.lean) and [Reduce.lean](Walk49/Reduce.lean) prove the correctness of a packed compatibility test. [Verify.lean](Walk49/Verify.lean) combines kernel checks of the tables, the edge lists and every ordered pair of rows. Each pair tests all possible third rows at once. [Controls.lean](Walk49/Controls.lean) checks two consequences of redirecting the loop at state 3 and detects an erased cache entry.

## Where this repetition stops helping

[ceiling.py](Replay49/ceiling.py) bounds only the family of transfer matrices obtained by repeating the final pair of states. Copy the outgoing edges of 24 and 25 with all indices shifted by two for each new pair. Connect each previous terminal odd state to the next even state with list 11. Keep all other lists and edges fixed.

### Bounding the tail

The script constructs a positive vector on states 0 through 39, then repeats entries 38 and 39 forever. It checks every initial row, the forward step at 39 and the one additional even row needed for the periodic part. For $U=157059527326110261417/10^{20}$ every row satisfies $(Mv)_i < U^{24}v_i$. Truncation only removes nonnegative terms. Thus every finite extension of this form has rate below $U$, within $7\cdot10^{-20}$ of the displayed lower bound. Changing the transition pattern or the word lists lies outside this calculation. The ceiling is a separate integer computation and does not enter the Lean theorem.
