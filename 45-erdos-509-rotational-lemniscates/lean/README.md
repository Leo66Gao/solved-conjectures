# Lean proof map for Erdős #509

**Scope.** The four Lean files prove conditional reductions and individual lemmas. The main formal result is `Split509.erdos_509_of_comparisons`. Its hypothesis about the analytic data is open in this formalization. The manuscript supplies the argument for this hypothesis in Sections 1–5.

## Reproduce the checks

With Elan, Git, Bash and an internet connection, run the following in this directory.

```sh
./verify.sh
```

The project pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Lake fetches dependencies and the script requests cached objects for the imported modules. Use `SKIP_CACHE=1 ./verify.sh` if those objects are already installed. An existing Lake project with the same pins can be selected using `MATHLIB_ROOT`.

The script compiles into a fresh temporary directory with warnings treated as errors. The [build log](BUILD-AND-AXIOMS.txt) records 23 axiom reports. All list only `propext`, `Classical.choice` and `Quot.sound`. An explicit theorem hypothesis does not appear in an axiom report. Inspect the types in [Comparison.lean](Comparison.lean) for the scope of the result.

## Main implication

1. [Cover.lean](Cover.lean) defines `cap` by monic polynomial bounds. Using the polynomial itself gives `cap_level_le`. The open mapping theorem proves that each nonempty clopen piece maps onto the whole closed disk. This supplies both a root and two distinct points. The proof of `cover_piece` recurses on the number of distinct roots, uses a disjoint sum of index sets, and proves positivity of every radius.
2. [Comparison.lean](Comparison.lean) gives a sufficient input for `Split`. The record `Comparison c a` corresponds to one side of the separating line. Its variables `d,e,f` stand for $d,d',d''$ and `D,E,H` for $D,D',D''$. The function `J` in the record is the **integral in the vertical variable of the difference** in (11). The field `slices` encodes (5), the mass and hinge representation from (10), and integrability. The field `energy` is the inequality obtained from the first equality of (12) and the reverse Dirichlet bound, before the cancellation.
3. `Comparison.bound` applies Fubini, the one-dimensional cancellation and strict positivity of the logarithm above one. The two comparison radii in `Comparisons` include the original capacity scale, so the ratios in the logarithms are unchanged. `split_of_comparisons` adds the bounds. `finite_cover_of_comparisons` and `erdos_509_of_comparisons` give the finite cover and the summable-family version.

The precise missing theorem has type

```lean
∀ f : ℂ[X], f.Monic → f.natDegree ≠ 0 → Split509.Comparisons f
```

This requires the geometric split for each piece outside the disk alternative, construction of the two systems of comparison data, and proofs of all their fields. The files do not construct logarithmic equilibrium measures or Green functions, establish their connection to the Chebyshev definition, or prove the planar energy identity and limiting estimates for those functions.

## Individual checks

| Manuscript | Lean result | Input that remains mathematical |
| --- | --- | --- |
| §§2.1–2.2 | [Analysis](Analysis.lean) `translate_gain`, [Star](Star.lean) `paired_submean` | Choose a minimizing set containing an interval. Supply integrability, the pointwise circle comparison and the rearrangement bound at each angle. |
| §2.3 | [Star](Star.lean) `barrier_average`, `no_contact`, `rectangle`, `excludes_zero` | Supply continuity, local submean, boundary estimates and the trial interval from a hypothetical zero. Coordinates are translated horizontally. |
| §§3.1–3.2 | [Analysis](Analysis.lean) `energy_square`, `upper_density`, `match_J`, `jump_Js` | Derive the harmonicity and one-sided derivative relations for the specified functions. |
| §3.3 | `jump_integral`, `remainder_below`, `remainder_above` | Supply the derivative traces, integrability and tail limits. The jump integral also gives the mass by using the derivative of the remainder as primitive. |
| §§4–5 | `vertical_bound`, `flux_zero`, `finite_ftc`, `cancellation`, `capacity_bound` | Supply the actual derivative bounds, finite exceptional set, continuity, decay and energy comparison. |

The auxiliary theorems record independent checks. The final reduction calls `vertical_bound`, `cancellation` and `capacity_bound` directly. It accepts the remaining analytic properties as fields.

The disk-cover structure adapts the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjectures/ErdosProblems/509.lean) to the complex plane. The local project uses its own namespace. See [the source license](LICENSE-FormalConjectures).
