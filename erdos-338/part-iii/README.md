# Erdős #338(iii): Completion cores

**Leo Gao** · AI-assisted research and Lean formalization

**[Read the manuscript (PDF)](completion-cores.pdf)** · [LaTeX](completion-cores.tex) · [Final Lean theorem](../lean/FiberCatalogue.lean) · [Build audit](VERIFICATION.txt)

This is a proposed resolution of **part (iii)** of [Erdős and Graham’s Remark 3](https://www.renyi.hu/~p_erdos/1980-22.pdf#page=6). It concerns equality of the least ordinary and restricted orders, not just existence of a finite restricted order. Both use *at most* the stated number of summands.

For a target and arity $k\ge2$, record the incidence of the $k-1$-element subsets that admit an ordinary completion, allowing the completion to repeat. Forget numerical labels and which completions repeat. Repeatedly remove facets incident to a ridge of degree one. At ordinary order $h$, equality holds exactly when every sufficiently large target has a nonempty terminal core at some arity $k\le h$ (arity one is membership). The proof identifies a strictly convex energy that forces a free ridge even in an arbitrary subfamily when no distinct representation exists.

The manuscript gives an unlabeled graph that detects existence but cannot distinguish the genuine triangle, and two exact examples with the same ordinary counts and face numbers but opposite core behavior. It also proves a separate recurrence theorem: at each $h\ge3$, any subset of a fixed positive-lower-density set can be prescribed as the eventual failure set even when both orders survive arbitrary finite deletion.

## Reproduce

From `erdos-338/lean`, with Lean 4.34.0 installed through Elan, run:

```sh
bash verify.sh
```

The script checks pinned Mathlib and dependency revisions and compiles the project before printing the final theorem's axioms. It uses only `propext`, `Classical.choice`, and `Quot.sound`. The recurrence theorem, homology formulation, and the finite illustrations are written mathematics, not Lean claims. Run `python3 check_peeling.py` and `python3 verify_shadow.py` from this directory for finite regression checks.

The criterion is uniform in the basis and the finite order but remains target-indexed. It does not claim a finite global decision procedure. This packet replaces the sparse-trace argument for the purpose of the new part (iii) submission; the rest of [the project](../README.md) keeps its existing statements and attribution.
