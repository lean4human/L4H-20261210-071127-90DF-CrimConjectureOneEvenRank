# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Every losing CRIM position has even Dyson rank (Conjecture 1)

## Original statement

    For every nonempty integer partition $\lambda=[\lambda_1,\ldots,\lambda_r]$ with $\lambda_1\ge\cdots\ge\lambda_r\ge 1$, if $\lambda$ is a losing position in CRIM, then its Dyson rank $|r-\lambda_1|$ is even.

## Source or original work

    Ina Bašić, Eric Gottlieb and Matjaž Krnc, CRIM: A Natural Game on Integer Partitions, arXiv:2606.16828v1 (15 June 2026). DOI 10.48550/arXiv.2606.16828. §5, Conjecture 1, printed and PDF p. 17. “Every P-position is of even rank.”

## Definitions and assumptions

    CRIM (Column-Row Impartial Merge) is played on the Young diagram of the partition. A move deletes any one row or column and closes the gap. Equivalently, to delete a column, take the conjugate partition, delete one row, and take the conjugate again. Under normal play, a player with no legal move loses, and a $P$-position is a position with Sprague–Grundy value $0$. The Dyson rank in §2.1 uses the first part $\lambda_1$, so the conjecture is stated for partitions with $r\ge 1$.
