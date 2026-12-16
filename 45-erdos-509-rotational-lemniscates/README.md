# Erdős #509 — Disk covers of polynomial lemniscates

## Proposed solution by a capacity split

**Leo Gao** · AI-assisted research · Independent mathematical review pending

The manuscript proposes a positive answer to the unrestricted problem. For every nonconstant monic polynomial $f$ of degree $n$, the set $\{z:|f(z)|\le 1\}$ can be covered by at most $n$ closed disks of positive radii whose sum is at most $2$.

The main lemma concerns a finite union $K$ of disjoint closed Jordan domains with regular analytic boundaries. Either $K$ fits inside a disk of radius $2c(K)$, or a line disjoint from $K$ splits it into nonempty parts $A,B$ with $c(A)+c(B)\le c(K)$, where $c$ is logarithmic capacity. The proof uses the energy comparison in Section 4, then applies the lemma at regular levels $|f|=t$ and takes $t\downarrow1$.

[Proposed proof (PDF)](capacity-split.pdf) · [LaTeX source](capacity-split.tex) · [Problem statement](https://www.erdosproblems.com/509)

## Earlier rotational-symmetry result

**Leo Gao** · AI-assisted research · Independent review and priority assessment pending

A sharp disk-content inequality for power-map inverse images proves [Erdős #509](https://www.erdosproblems.com/latex/509) when the polynomial lemniscate has rotational symmetry of order at least three. The main proof includes a matching sharpness construction for the disk-content inequality, not for the universal lemniscate constant.

[Manuscript](power-pullbacks.pdf) · [Proof with context and sources](proof.md). Run `python3 check.py` and `python3 partition-check.py` to reproduce the finite diagnostics.
