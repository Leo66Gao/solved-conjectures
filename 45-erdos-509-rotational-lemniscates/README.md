# Erdős #509: disk covers of polynomial lemniscates

**Leo Gao** · **Lean-verified proof**

[Read the proof (PDF)](verified-route.pdf) · [LaTeX source](verified-route.tex) · [Lean theorem](lean/Erdos509.lean#L56-L60) · [Reproduce the check](lean/README.md) · [Problem statement](https://www.erdosproblems.com/509)

## Start here

- **Read the argument:** the [current manuscript](verified-route.pdf) includes a proof roadmap, expanded analytic details and section-by-section pointers to Lean.
- **Check the formal result:** the [verification guide](lean/README.md) explains the theorem statements, exact dependency pins and clean-build command.
- **Trace the revision:** the [analytic review response](REFEREE-RESPONSE.md) explains how the current route addresses the questions raised about the earlier manuscript.

## The result

For every monic complex polynomial $f$ of degree $n\ge 1$, the closed lemniscate

$$
K_f=\{z\in\mathbb C:|f(z)|\le 1\}
$$

can be covered by **at most $n$ closed disks** with positive radii whose sum is **at most $2$**. The cover exists at that budget, not just at $2+\varepsilon$. There is no assumption on connectivity, root multiplicity or critical points on the boundary.

The constant is sharp: for every $b<2$, some such polynomial admits no cover of total radius at most $b$, even if the family of disks is allowed to be infinite with summable radii.

| Statement | Lean declaration |
| --- | --- |
| The finite cover, including the disk count | [`Split509.erdos_509_finite`](lean/Erdos509.lean#L25-L27) |
| The [Formal Conjectures formulation](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjectures/ErdosProblems/509.lean#L77-L80) | [`Erdos509.erdos_509`](lean/Erdos509.lean#L56-L60) |
| Optimality of the universal constant | [`Erdos509.erdos_509_sharp`](lean/Sharp.lean#L65) |

## How the proof works

Start with capacity $1$ as a budget. For every monic polynomial $q$ of degree $m\ge 1$ and every $r>0$, the whole set $\{z:|q(z)|\le r^m\}$ either fits inside a disk of radius $2r$ or splits into two nonempty compact sets. In the split case the sets have disjoint closed convex hulls and their capacities add to at most $r$. The key estimate compares the energy of a transplanted potential with the energy of an interval model. Testing against finitely many logarithmic fields turns that comparison into the capacity bound on each side.

To transfer this alternative to a piece, enclose it in polynomial lemniscates with budgets approaching its capacity from above. Only finitely many partitions can occur, and the disk alternative is closed under this limit. Each split divides the distinct roots between its two children, so the process terminates with at most $n$ disks and never overspends the budget. For sharpness, a scaled Chebyshev family gives lemniscates containing real intervals of length arbitrarily close to $4$.

## Verification

The archived clean rebuild with Lean 4.33.1 checked **115 modules** and **218 axiom reports**. The cover and sharpness theorems use only `propext`, `Classical.choice` and `Quot.sound`. Their statements contain no additional analytic hypotheses.

[Proof map and commands](lean/README.md) · [Build log, theorem types and axiom reports](lean/BUILD-AND-AXIOMS.txt) · [Response to the four analytic questions](REFEREE-RESPONSE.md) · [Submission summary](SUBMISSION.md)

Lean verification applies to the formal statements above. It does not imply peer review, acceptance by a problem curator or a priority determination.

## Build the manuscript

From this directory, with a standard LaTeX installation including Latin Modern, Microtype and Hyperref:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error verified-route.tex
```

This rebuilds the exposition, not the formal proof. For the latter, use [`lean/verify.sh`](lean/verify.sh) as described in the [verification guide](lean/README.md). To check the committed files, run `sha256sum -c SHA256SUMS.txt` from the repository root.

## Earlier work

These files are retained for provenance. Start with the current manuscript above rather than either historical draft. The directory name preserves existing links from the earlier rotational project.

- [Earlier capacity-split manuscript](capacity-split.pdf) ([source](capacity-split.tex), [historical review guide](REVIEW.md)). Its Lean appendix describes the earlier conditional reduction. The [verified proof](verified-route.pdf) takes a different route through the energy estimate; it does not assert every generalization in that manuscript.
- [Rotationally symmetric case](power-pullbacks.pdf) ([proof and sources](proof.md)). This earlier result proves a sharp power-map inequality. Its finite diagnostics can be reproduced with `python3 check.py` and `python3 partition-check.py`; neither script is used by the Lean proof.

## AI assistance

Leo Gao directed the research with assistance from OpenAI GPT-6.3 Astra agents for the mathematics, formalization and checking. Independent reproduction and mathematical review are welcome. See the [submission summary](SUBMISSION.md) for the result and revision context.
