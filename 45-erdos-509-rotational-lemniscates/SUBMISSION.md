# Submission summary: Erdős #509

**Leo Gao · AI-assisted research**

**Revision context:** [submission mswnvc](https://erdosproblemaday.com/submission/mswnvc). This note summarizes the current proof and does not report acceptance of the revision.

The accompanying manuscript and Lean 4 development give an affirmative answer to [Erdős #509](https://www.erdosproblems.com/509). For every monic complex polynomial $f$ of degree $n\ge1$, the closed lemniscate $\{z:|f(z)|\le1\}$ has a cover by at most $n$ closed disks of positive radii with sum at most $2$. This includes disconnected and critical lemniscates. No smaller universal constant works, even for summable disk families.

The [previous review](https://erdosproblemaday.com/submission/mswnvc) left four analytic issues open. The new proof works directly with polynomial lemniscates. It proves the star-function estimate, retains the signed interface contribution in a weak energy identity, and bounds the singular and outer cutoff errors before taking limits. A finite comparison with annular logarithmic fields gives the capacity bound for each side. Induction on distinct roots yields actual disks, not a limiting radius budget.

[`Erdos509.erdos_509` and `Split509.erdos_509_finite`](lean/Erdos509.lean#L25-L60) have no additional analytic hypotheses. [`Erdos509.erdos_509_sharp`](lean/Sharp.lean#L65) proves sharpness. The axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. See the [response to the four questions](REFEREE-RESPONSE.md) and [pinned verification instructions](lean/README.md).

**Tools:** I directed OpenAI GPT-6.3 Astra agents for the mathematics, formalization and checking, using Lean 4.33.1 and Mathlib. I welcome independent reproduction and mathematical review.
