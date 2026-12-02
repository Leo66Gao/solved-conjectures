# Erdős #338

**Leo Gao** · Research and Lean formalization with AI assistance

**Lean 4 verifies a positive answer to Erdős #338(ii).** For every ordinary
order $h$, the finite restricted order is bounded by a function of $h$ alone.
For part (iii), the [completion-core theorem](part-iii/README.md) gives a
Lean-checked characterization of equality for every finite ordinary order,
using only the face–ridge incidences of sets that admit an ordinary
completion. The project also formalizes Chen–Yang–Zhao’s results for
parts (i) and (iv). The four questions appear in
[Erdős and Graham, p. 206, Remark 3][original].

[Uniform-bound theorem in Lean](lean/Full338.lean#L79) ·
[Sharp growth manuscript (written proof)](sharp-boundedness.pdf) ·
[Part (iii) theorem in Lean](lean/FiberCatalogue.lean#L17)

Independent review of the results and historical priority are pending.

| Original question | Result |
| --- | --- |
| When does a finite restricted order exist? | [Chen–Yang–Zhao][cyz]: every residue modulo every positive integer occurs as a finite subset sum. Formalized here. |
| Is there a uniform bound in terms of ordinary order? | Yes. Lean checks an explicit bound; a [separate paper proof](sharp-boundedness.pdf) gives the sharper growth rate. |
| When are the orders equal? | [Completion cores](part-iii/README.md): every sufficiently large target outside the basis must have a nonempty terminal ridge core at some arity between two and the ordinary order. Targets in the basis use one summand. Lean checks both directions for arbitrary finite ordinary order. The criterion is a proposed answer to the original question. |
| What if ordinary order survives finite deletion? | [Chen–Yang–Zhao][cyz]: both variants imply finite restricted order. Both are formalized here. |

## Verify

[Lean guide](lean/README.md) · [Proof map](lean/PROOF-MAP.md) · [Completion-core build and axiom audit](part-iii/VERIFICATION.txt) · [Earlier build and axiom audit](lean/BUILD-AND-AXIOMS.txt)

With Lean 4.34.0, Git, Bash, and Python 3, run:

```sh
cd erdos-338/lean
./verify.sh
```

The script rebuilds the original and new Lean sources with pinned
dependencies and checks that the audited theorems use only standard axioms.

## Supporting proofs

- [Ordinary-count thinning test](thinning-test.md): an independent characterization and examples where raw representation counts miss the difference.
- [Earlier rank-two criterion (PDF)](rank-two-criterion.pdf): the local reduction that motivates the new global test.
- [Earlier overview (PDF)](overview.pdf) and [quantitative bounds (PDF)](restricted-orders.pdf).

Peeling is a finite test for each target, given the completion incidences.
The order-equivalence theorem still quantifies over all sufficiently large
targets. The [earlier sparse-trace criterion](structural-equality.md) remains
available for comparison.

[original]: https://www.renyi.hu/~p_erdos/1980-22.pdf#page=6
[cyz]: https://arxiv.org/html/2611.33191v1
