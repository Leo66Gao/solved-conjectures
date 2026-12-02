# Erdős #338(iii): Completion cores

**Leo Gao** · AI-assisted research and Lean formalization

**[Read the manuscript (PDF)](completion-cores.pdf)** · [LaTeX](completion-cores.tex) · [Final Lean theorem](../lean/FiberCatalogue.lean#L17) · [Build audit](VERIFICATION.txt)

This gives a Lean-checked criterion for equality of the least ordinary and restricted orders, proposed as an answer to **part (iii)** of [Erdős and Graham’s Remark 3](https://www.renyi.hu/~p_erdos/1980-22.pdf#page=6). Both orders count representations using *at most* the stated number of summands.

For target $n$ and arity $k\ge2$, take each $(k-1)$-element subset $S$ of the basis for which $n-\sum S$ belongs to the basis. The completing summand may already belong to $S$. Keep only the incidences between these facets and their $(k-2)$-element subfaces, called ridges. Repeatedly remove facets incident to a ridge of degree one. At ordinary order $h$, equality holds exactly when every sufficiently large target has a nonempty terminal core at some arity $k\le h$ (arity one is membership). The proof identifies a strictly convex energy that forces a free ridge even in an arbitrary subfamily when no distinct representation exists.

The manuscript gives an unlabeled graph that detects existence but cannot distinguish the genuine triangle, and two exact examples with the same ordinary counts and face numbers but opposite core behavior. It also proves a separate recurrence theorem: at each $h\ge3$, any subset of a fixed positive-lower-density set can be prescribed as the eventual failure set even when both orders survive arbitrary finite deletion.

## Reproduce

From `erdos-338/lean`, with Lean 4.34.0 installed through Elan, run:

```sh
bash verify.sh
```

The script checks pinned Mathlib and dependency revisions and compiles the project before printing the final theorem's axioms. It uses only `propext`, `Classical.choice`, and `Quot.sound`. The recurrence theorem, homology formulation, and the finite illustrations are written mathematics, not Lean claims. Run `python3 check_peeling.py` and `python3 verify_shadow.py` from this directory for finite regression checks.

Peeling is a finite test for each target, given the completion incidences. The order criterion still quantifies over all sufficiently large targets. Independent assessment of the characterization as an answer to the historical question is pending. See the [project overview](../README.md) for all four parts and their attribution.
