# Erdős #509 — Disk covers of polynomial lemniscates

**Leo Gao** · AI-assisted research

[Revised manuscript](capacity-split.pdf) · [LaTeX source](capacity-split.tex) · [Review guide](REVIEW.md) · [Lean proof map](lean/README.md) · [Problem statement](https://www.erdosproblems.com/509)

## Disk covers by a capacity split

For a monic polynomial $f$ of degree $n\ge 1$, the theorem gives a cover of the closed unit lemniscate $\{z:|f(z)|\le 1\}$ by at most $n$ closed disks of positive radii whose sum is at most $2$. The proof counts distinct roots, so repeated roots can reduce the number of disks.

The central lemma either encloses the set in its equilibrium-centroid disk of radius $2c(K)$ or separates it by a line into nonempty parts with $c(A)+c(B)\le c(K)$. Sections 1–5 give the potential-theoretic argument. Section 6 applies it directly to the closed unit level, including critical points on the boundary.

**Lean scope.** The [comparison constructor](lean/Construction.lean) uses explicit Green functions. The [formal reduction](lean/Reduction.lean) proves the cover assuming `PolynomialAnalysis` for whole polynomial lemniscates. The missing proofs concern the maximizing cut and star function, regularity of the remainder, and the planar energy formulas. See the [proof map](lean/README.md) and [Lean checks](lean/BUILD-AND-AXIOMS.txt).

## Earlier rotational-symmetry result

**Leo Gao** · AI-assisted research

A sharp disk-content inequality for power-map inverse images proves [Erdős #509](https://www.erdosproblems.com/latex/509) when the polynomial lemniscate has rotational symmetry of order at least three. Its sharpness construction concerns the disk-content inequality.

[Manuscript](power-pullbacks.pdf) · [Proof with context and sources](proof.md). Run `python3 check.py` and `python3 partition-check.py` to reproduce the finite diagnostics.
