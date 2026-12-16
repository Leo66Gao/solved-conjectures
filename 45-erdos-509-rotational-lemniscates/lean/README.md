# Lean proof map for Erdős #509

The strongest result here is [`erdos_509_of_analysis`](Reduction.lean). **It requires a proof of `Split509.PolynomialAnalysis`, which is still open in this formalization.** The finite version gives at most the degree many disks. The proof below extends the formal work described in the manuscript.

## Reproduce the checks

With Elan, Git, Bash and an internet connection, run the following in this directory.

```sh
./verify.sh
```

The project pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Lake fetches dependencies and the script requests cached objects for the imported modules. Use `SKIP_CACHE=1 ./verify.sh` if those objects are already installed. An existing Lake project with the same pins can be selected using `MATHLIB_ROOT`.

The script compiles 18 modules in a fresh directory with warnings treated as errors. The [collected module checks](BUILD-AND-AXIOMS.txt) include the types of the comparison constructor and final theorem and 70 axiom reports. Explicit hypotheses are visible in theorem types, independently of the axiom lists.

## From polynomial lemniscates to arbitrary pieces

1. [Lemniscate](Lemniscate.lean) defines the body by $|q|\le r^n$ and its Green function by the positive part of $n^{-1}\log|q|-\log r$ for monic $q$. Taking the maximum before the logarithm handles roots. Lean proves continuity, harmonicity off the body, the circle submean inequality and normalization at infinity.
2. [ExactCapacity](ExactCapacity.lean) proves `cap_body` for the monic-polynomial definition of capacity in [Cover](Cover.lean). A test polynomial bounded on the body bounds the resultant with $q-w$ on $|w|=r^n$. Evaluating a reflected product at zero gives the reverse capacity inequality.
3. [Enclosure](Enclosure.lean) projects the roots of enclosing polynomials to the closed convex hull of a compact piece. Each side of a separated partition of the enclosing body contains a root. Consequently both sides meet the original piece.
4. [Transfer](Transfer.lean) proves that each clopen piece is determined by the roots it contains. Finitely many partitions and closedness of the disk alternative let the enclosing radius decrease to the actual capacity. Thus the analytic step is only needed for **whole polynomial lemniscates**.
5. [Reduction](Reduction.lean) pulls back the polynomial under a similarity. It proves separation of the two closed convex hulls using the gap, derives nonemptiness using exact capacity and combines both bounds. [Cover](Cover.lean) then recurses on the number of distinct roots.

## Constructing the comparison

[Slit](Slit.lean) constructs the interval Green function and proves its mean identity. [Transplant](Transplant.lean) proves $F(x,G(x,y))=U(x,y)$ and vanishing of the trial function on the left piece.

[Vertical](Vertical.lean) defines the actual integral $W$ and supremum $W^*$. Under `StarInput` it proves the gap and (5). [Stretch](Stretch.lean) and [Rearrangement](Rearrangement.lean) separately prove the paired estimate at each angle given a compact trial set containing a short interval. They cut at an interior point and translate the two halves in opposite directions. The signed difference remains inside the integral.

[Remainder](Remainder.lean) defines $P,Q,D,J$ and constructs the measure in (10) as a density plus a Dirac mass. Under `RegularSlice` it proves the total mass and hinge representation, including the jump. [Energy](Energy.lean) integrates the square inequality and passes to the limit under `Planar`.

[Construction](Construction.lean) builds the actual [Comparison](Comparison.lean) from these functions. The cancellation in [Analysis](Analysis.lean) then yields the one-sided bound. [Audit](Audit.lean) prints the dependency reports.

## What remains to prove

For every monic nonconstant polynomial and positive scale outside the disk alternative, `PolynomialAnalysis` asks for a common origin, orientation and cut with the following properties in both orientations.

- [StarInput](Vertical.lean) requires a positive maximum, vertical integrability, local submean, continuity and boundary decay. The angle estimate, circle inequalities and [paired Fubini lemma](Star.lean) still have to be combined for an attaining set with a short interval and a justified integrable majorant.
- [Regularity](Construction.lean) requires the one-sided calculus of the explicit remainder, its sign and decay conditions, the slope identity, the integrability estimates and continuous traces of the cancellation term.
- [Planar](Energy.lean) requires the finite-disk balance with vanishing flux error, the slit energy asymptotic and an auxiliary field with the two required energy asymptotics for a positive-capacity side. The Green function of an individual cut piece has yet to be constructed.

The disk-cover structure adapts the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjectures/ErdosProblems/509.lean) to the complex plane. The local project uses its own namespace. See [the source license](LICENSE-FormalConjectures).
