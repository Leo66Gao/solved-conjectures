# Formal verification of Erdős #509

[Theorem](Erdos509.lean#L56-L60) · [Finite cover](Erdos509.lean#L25-L27) · [Sharpness](Sharp.lean#L65) · [Build record](BUILD-AND-AXIOMS.txt#L345-L380) · [Mathematical proof](../verified-route.pdf) · [Review response](../REFEREE-RESPONSE.md)

For a monic, nonconstant complex polynomial, the unit lemniscate has a cover by closed disks with positive radii summing to at most $2$. The proof gives a finite family of size at most the degree. It also proves that $2$ is the best universal bound.

## Inspect the statements

[`Erdos509.erdos_509`](Erdos509.lean#L56-L60) has the following type:

```lean
∀ (f : ℂ[X]), f.Monic → f.natDegree ≠ 0 →
  ∃ (ι : Type), Nonempty (BoundedDiscCover {z | ‖f.eval z‖ ≤ 1} 2 ι)
```

The [six fields](Erdos509.lean#L42-L48) specify centers, radii, coverage by closed balls, summability, the bound on the sum and strict positivity. They match the [pinned Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjectures/ErdosProblems/509.lean#L77-L80). The project adapts the definition locally under the [upstream license](LICENSE-FormalConjectures); it does not import a proof or a conjecture as a hypothesis.

[`Split509.erdos_509_finite`](Erdos509.lean#L25-L27) proves `Cover (level f) 2 f.natDegree`. Here [`level`](Cover.lean#L15) includes the boundary, and [`Cover`](Cover.lean#L105-L108) explicitly requires a finite index type and bounds its cardinality. The proof [converts the cover field by field](Erdos509.lean#L50-L60) to the generic formulation.

[`Erdos509.erdos_509_sharp`](Sharp.lean#L65) quantifies over every real budget $b<2$. The counterexamples to such budgets use [dyadic Chebyshev polynomials](Sharp.lean#L9-L32). [Projection onto the real axis](Sharp.lean#L34-L61) gives the lower bound even for arbitrary index types: strictly positive summable radii force the index type to be countable.

## Reproduce the verification

From this directory, with Elan, Git, Bash, Python 3 and internet access:

```sh
./verify.sh
```

The [toolchain](lean-toolchain) pins Lean 4.33.1. The [manifest](lake-manifest.json) pins Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and fixes its transitive dependencies. The [shell script](verify.sh) requests cached dependency objects. The [verifier](verify.py) checks the revisions, gives project objects a new empty directory, compiles in dependency order with warnings treated as errors, and checks the axiom reports. No previously compiled project objects are on its search path.

- `JOBS=4 ./verify.sh` sets the number of concurrent compiler processes (default: two).
- `SKIP_CACHE=1 ./verify.sh` uses already-installed dependency objects. `MATHLIB_ROOT` can point to another Lake project with the same pins.
- `REPLAY=1 ./verify.sh` additionally runs Lean’s bundled `leanchecker --fresh -v Sharp`. This replays `Sharp` and its transitive imports, including `Erdos509`, in a fresh kernel environment. It uses Lean’s kernel, not an independent proof assistant.

The archived [clean source-only build](BUILD-AND-AXIOMS.txt) checked **115 modules** and **218 axiom reports**. Its opening lines record the Lean binary version, dependency commits and SHA-256 digest of the Lean sources. The [last section](BUILD-AND-AXIOMS.txt#L345-L380) prints the final theorem types, the two cover definitions and their axiom dependencies. `#print axioms` alone would not reveal an unproved hypothesis supplied as an argument, so inspect the types as well. The final theorems use only `propext`, `Classical.choice` and `Quot.sound`.

## Proof map

Read [`Erdos509.lean`](Erdos509.lean#L14-L32) for the short assembly. It supplies both [`EnergyComparison`](DiskAssembly.lean#L21-L23) and [`BodySplit`](Transfer.lean#L96-L100) as theorems, not as arguments to the result. The following steps explain the dependencies.

### 1. Reduce the cover to a split

[`Cover.lean`](Cover.lean#L15-L24) defines capacity by enclosing monic polynomials. A [resultant bound](ExactCapacity.lean#L76) proves that the body $|q|\le r^n$ of a monic polynomial of degree $n>0$ has capacity $r$ for $r>0$. The target alternative for this body is either one disk of radius $2r$, or two nonempty compact pieces with disjoint closed convex hulls and total capacity at most $r$.

[Enclosure](Enclosure.lean) projects roots of approximating polynomials into the convex hull of a piece. [Transfer](Transfer.lean#L102) uses finiteness of the possible partitions and closedness of the disk alternative to pass to the exact capacity. Each nonempty clopen piece contains a root. [Induction on distinct roots](Cover.lean#L135-L159) now yields a finite cover with the required total radius.

### 2. Choose the separating line

The [polynomial](Lemniscate.lean) and [interval](Slit.lean) Green functions are denoted by $g$ and $G$. [Centering](Centered.lean) gives an integrable vertical majorant for the difference $g-G$. The [star function](Vertical.lean#L9-L17) optimizes a vertical integral over sets of prescribed length.

A [compact optimizer](StarOptimal.lean#L79) contains a short interval. [Stretching](Stretch.lean) and [paired rearrangement](Rearrangement.lean) therefore apply at sufficiently small radii. [Continuity](StarEnvelope.lean#L117), [tail bounds](StarTail.lean) and the [circle submean estimate](StarMean.lean#L158) give the maximum principle needed for the cut. [Projected means](Projected.lean) and [convexity](Chord.lean#L83) supply a positive maximum when the enclosing disk fails.

[`normalized_split`](Normalized.lean#L136) produces both orientations and a cut $-2<p<2$. The [gap](Vertical.lean#L112) and [hinge bound](Vertical.lean#L160) show that the cut misses the body and that the clipped integral difference, after subtracting the maximum, is nonpositive.

### 3. Prove the energy comparison

[Transplantation](Transplant.lean) defines the trial potential $F(x,g)$ and identifies $F(x,G)$ with the reference potential. In the $(x,s)$ half-plane put $A=F_x^2$, $L=2F_xF_s$, $M=F_s^2$. The [bulk calculation](RegDensity.lean), [interface jump](RegCrease.lean) and [bottom boundary](RegBottom.lean) give [distributional nonnegativity](RegPositive.lean#L185) of $A_{ss}-L_{xs}+M_{xx}$ on the specified tests.

[Vertical duality](HDuality.lean#L120) and [weak integration by parts](WeakTensor.lean) identify the [difference of graph integrals](WeakDuality.lean#L38) with this operator paired against the clipped difference. [Smoothing](WeakMollifier.lean) and [graph convergence](GraphPull.lean#L12) justify the pairing for fixed [cutoffs](CurtainExhaust.lean#L63).

The [quadratic estimate](Quadratic.lean#L113) and [local Lipschitz bound](HLip.lean#L64) control the point $(p,0)$. The [inner](WeakTinyError.lean), [side and top](RegError.lean) errors have a [common integrable bound](FluxBoxes.lean). [Removing the cutoffs](FluxExhaust.lean#L13) proves that the **single difference** of squared gradient norms is [integrable](FluxUpper.lean#L117) with [nonpositive integral](WeakConclusion.lean#L76). No subtraction of divergent full-plane energies is required.

### 4. Turn energy into capacity

[Greedy point samples](Fekete.lean) give the lower estimate for clipped logarithmic interactions. A [radial identity](Radial.lean), [annular field comparison](Annular.lean) and [Gram inequality](Gram.lean#L77) bound the same quantity from above using trial energy. The [variational bound](Variational.lean) extends to [locally Lipschitz trials](LocalTransfer.lean#L61), without assuming a Green function for a cut piece.

[Trial growth](TrialInfinity.lean) and the [Joukowski calculation](Joukowski.lean#L138) with its [reference energy limit](SlitFlux.lean#L99) give the constants. [`split_of_energy`](DiskAssembly.lean#L89) applies both orientations. The bounds $r(2+p)/4$ and $r(2-p)/4$ add to $r$, completing the split in step 1.

## Relation to the earlier proof

[`Reduction.lean`](Reduction.lean) records a conditional implication from `PolynomialAnalysis` for the earlier manuscript. The verified proof takes the direct route above instead of assuming that package. In particular it replaces the auxiliary Green function of a cut piece and the singular one-dimensional cancellation argument. The [analytic review response](../REFEREE-RESPONSE.md) explains the changes point by point. The formal theorem concerns polynomial lemniscates; it does not assert a splitting theorem for arbitrary Jordan domains.
