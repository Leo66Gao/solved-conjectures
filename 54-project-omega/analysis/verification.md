# Adversarial audit and external verification plan

**Status.** The proof is analytical. The scripts provide exact finite identities and numerical attempts to break the arguments, not a formal proof. Two separate internal arguments support the flagship converse at one use. A second AI reader checked §§2–4, including the pinching constant, loss cancellation, polynomial divisibility, adjoint convention, branching and untwirling, without identifying a gap in that pass. No independent human or external expert review has occurred. The measurement extension and all claimed priority distinctions need their own review.

## Dependency graph

```
Physical model, conditional trace error, no extra label (§1)
 │
 ├─ normalized Choi residual + Gram domination (§2.1)
 │    └─ almost commuting label coordinates
 │          └─ compact Fourier support + polar decoder (§2.2)
 │                ├─ finite guessing bound → arbitrary-set lower bound
 │                └─ assisted communication lower bound (§2.4)
 ├─ center net + local Weyl correction or unbiased vertices (§2.3)
 │    └─ arbitrary-set upper bound → gate packing law (Theorem 1)
 │
 ├─ environment midpoint identity (Lemma 3)
 │    └─ total loss on one branch (Lemma 4)
 │          └─ Schur probe, rank S_(mt) → universal t-use lower
 │                + §4 constructive adjoint & §2.3 vertices
 │                → universal joint law (Theorem 2)
 │
 ├─ forward-query polynomial amplitudes + Choi rank one (§4.1)
 │    └─ homogeneous division + adjoint of pointwise multiplication
 │          ├─ explicit canonical protocol (upper on required levels)
 │          └─ positive operator inequality
 │                └─ left/right twirl, coupled branching, untwirl (Lemma 6)
 │                      └─ polarization → exact finite converse & rigidity
 │                          (Theorem 5) → all-channel upper on success
 ├─ permutation and Bell contraction identity (§5)
 │    └─ sequential all-channel attainment; lossless block compression
 │
 ├─ phase-charge domination → rank growth + weighted Fourier effect
 │    └─ truncated rotation average → sharp finite odds (Theorem 7)
 ├─ numerical-range dilation → sine optimum (Theorem 8)
 ├─ finite phase leakage + block Fourier effect → §8 falsification test
 └─ only label/outcome statistics (§7)
      └─ projective compression → same scalar dephasing as §2
            + polar intertwiner and §2.3 → projective memory law
                └─ equalized convex mixtures → binary POVMs (Theorem 9)
```

The two lower-bound paths do not use each other. Theorem 2 uses the constructive part of §4 only for its upper bound. The probe in §4 is the explicit Schur vector from §3, not Theorem 2 as a premise.

## Attempts at falsification and repairs

**A. Ill-conditioned or mixed codes.** If individual transition amplitudes are small, pairwise near-orthogonality alone need not make M states reliably distinguishable. Repeating each label for every pure component and estimating a trace norm of the entire Gram matrix avoids this error. Keep its trace one. Taking data entries costs no dimension factor; the trace deficit of the contraction is d f, not its square root. For the dephasing density, the crude first-moment numerator is 32 and the mass is 8π/3, hence E|T|<4. With at most 2d⁴ real coordinates and commutator bound 2d(f+2√ℓ), the stated constant is 16d⁵. In the polar decoder the zero singular subspace may be completed arbitrarily. Duplicate components within a label must not be pinched separately. The code tests nonorthogonal mixed columns and nonsymmetric rectangular success maps. At coarse scales a lower bound can be negative and is then vacuous; the packing proof explicitly enlarges the separation first.

**B. Reversal and leakage.** Applying the physical adjoint of a channel without access to its discarded environment would be invalid. The reduction needs the mathematical existence of a new contraction implementing a fixed adjoint of the dilated *successful row*, not a black-box reversal of the installed device. It acts trivially on the purifying system of a mixed program. No decoded label or inaccessible purification is handed to the decoder. A forward and reverse pair has the same ideal environment vector and coefficient s on the compared intermediate state, even with a fresh dummy. The forward defect is the only one charged; actual forward defects squared telescope to at most total loss including reverse contractions. In the exact case the overlap inequality gives (1−b)²≤mδ(1−b²), not a claim of independent trials. In the noisy case m≤1/(32h) gives √(1/32)+2√5/32<1/2, and h≤1/64 gives m≥1/(64h). The finite tests retain the damaged program from the previous call and mix in independent unitary perturbations.

**C. Hidden controls or compression.** A classical setting selecting a gate-dependent decoder trivializes the resource question: a one-level input and recompiled device would suffice. Such a setting is excluded. In §4, fixed forward query count makes amplitudes homogeneous after padding, including when measurements are deferred. Complex conjugates enter probabilities, not ket amplitudes. Replacing U by U† only in the evaluation kernel gives the desired adjoint identity; replacing it elsewhere can accidentally program the inverse. The argument does not assume all optimal encoders to be pure. The inequality, not the physical state, is averaged. An averaged low-rank state can have full rank, e.g. twirling any pure state under all unitaries. The proof therefore returns to the original positive slack and all linear combinations before claiming a lower bound on the memory.

**D. Equality.** A collection of normalized edge inequalities is not sufficient unless the weights have both required marginals. The coupling uses squared unitary dimensions at each end, with the *tableau* dimension ratio for transitions. The exact test computes these via different recursions. Equality must propagate along every positive edge, including the single lower row at n=t. The untwirled commutation equations are solved in the tests by identifying all entries forced to be zero or equal, not by numerical singular-value rank. Off-diagonal inaccessible components are tested analytically by polarization.

**E. Phase exceptions.** A visible program can succeed perfectly on isolated labels. For instance a single fixed identity gate programmed independently of phase can instead be used only for phase 1 by adding an always-fail letter at other labels. Any proof dividing by 1−p pointwise would fail on such examples. Section 6 truncates the odds before averaging grid origins; no encoder continuity is used. At N≤t the Haar mean and worst case vanish, but individual labels need not. The case t=1,N=1 has deterministic error 1/2. For t>1 a test of only the two extreme charges cannot establish the desired lower bound for all charges.

**F. Projective versus arbitrary measurements.** Testing just one adapted input per eigenvector suffices for the necessary estimate because a sharp target has deterministic outcomes there. Coherences inside a degenerate range pose no problem: sum over a whole basis. A general nonprojective measurement need not have this property. Mixing programs with unequal success can bias the answer on postselection; the extra always-fail letter repairs it for binary effects. A trine qubit measurement illustrates why this alone does not solve all outcomes: its three nonzero rank-one effects point in nonorthogonal directions, so no sharp measurement with the same labels can appear with positive weight in an exact convex decomposition. Any summand would have to be supported inside the corresponding rays, yet no two are orthogonal.

## Replay evidence

- **exact.py**, arbitrary-precision integers and rational arithmetic: 120 adjacent levels for d=2…6, n=1…24; 7,477 parent diagrams, 22,733 edges and 1,500 sequential ratios. Thirty polynomial-intertwiner systems with 197,106 unknowns in aggregate have only scalar identity solutions. Direct permutation sums annihilate 1,629 Bell-insertion columns. The Fourier telescope checks 699,008 entries on grids to M=128. All 3,570 allowed (N,t) pairs up to N=85 satisfy the ladder support and odds identity.
- **stress.py**, NumPy seed 20261212: 160 local correction trials (maximum residual 1.03×10⁻¹⁵), 12 mixed polar cases, 7,200 surviving-branch prefix comparisons (largest error/bound 0.816497). Independent recursive W construction checks 48 noisy or unitary port outcomes on reference-entangled inputs (largest residual 1.33×10⁻¹⁶). Also 91 distorted nonuniform phase programs and 130 sine-program probes. Different prefixes of one run are not independent statistical observations.
- **measurement.py**, NumPy seed 63001: 126 mixed-program projective trials including nonuniform and zero ranks, maximum compressed residual/bound 0.592492; 180 mixed finite-grid phase tests, smallest witness slack 0.015873. The example joint upper witness is 0.0913343 after the specified illustrative systematic allowances. These counts are invented *only as a hypothetical falsification example*, never measured data.
- The three scripts were replayed with one BLAS thread; stdout matched the three supplied reference files byte for byte on the stated stack.

## Experimental and external review plan

1. **Independent mathematical readers.** A quantum programmer should try to construct a small noncovariant counterexample to the finite guessing bound using only the normalized Choi test. A second reader should derive the forward/reverse comparison from scratch including all swap registers, without using §2. Failure of either argument should be localized; neither one is needed by the other at t=1.
2. **Representation specialist.** Rebuild the multiplication operator for d=2,n=3,t=2 and compare the optimum 4/20 with an independent channel-comb SDP allowing adaptive storage. Audit the symmetric marginal coupling, equality propagation, and the arbitrary discarded system. No independent comb SDP is claimed here.
3. **Harmonic analyst.** Inspect the grid orientation and truncation in §6, and the stable-part scalar recurrence used for the numerical-range polygon. Ask whether the weighted odds mechanism is known under a different name.
4. **Measurement specialist.** Check the operational norm used in the older literature against outcome total variation. Investigate extremal nonprojective POVMs separately. Obtain independent bibliographic searches before claiming priority.
5. **Lab pre-registration.** On a superconducting or trapped-ion register, isolate the program preparation from processor controls, compile one fixed reversible charge-controlled shift and failure flag, and reserve a reference qubit and Bell analyzer. Track all leaked levels, not merely nominal computational qubits. Independently estimate label leakage, state-preparation bias, shift errors, readout confusion and drift. Use uniform randomized labels and independent blocks; retain failures in the denominator. The witness in §§6.2 and 8 is a one-sided falsification test, not a blanket hardware benchmark. An apparent violation calls for an audit of uncounted side channels, detector bias and memory dimension before drawing a conclusion about the mathematics.

No outside reviewer or laboratory has been contacted. No public experimental dataset was identified as establishing the required isolation, fixed control and calibrated all-shot outcome counts.
