# Research log | 12 December 2026

This is a record of the mathematical decisions, work products and rejected claims, not a contemporaneous time diary. The study is a new investigation, not an assertion that all earlier project proofs are sound.

## 1. Recover and screen

The supplied file for this run was a project brief, not the research ZIP. Three previously saved archives could be recovered. Their hashes, member sizes, text-screening counts and member hashes are in archive-index.json.

| Historical archive | Files at outer level | Contribution to selection |
|---|---:|---|
| Quantum-Research-Complete.zip | 376 | Phase and moment frontiers, timing and readout, finite controllers, correlation and entanglement work |
| Project-Omega-Complete-Expanded.zip | 126 | Control and unitary programming results, later mathematical extensions |
| Project-Omega-Archive-Comparison.zip | 73 | Cross-review of the phase and universal programming problems, including prior solutions |

Every accessible archive member was read by the inventory pass, including nested ZIP handling. Nonempty PDFs were text-extracted. One old support file ending in logic/complexity.pdf was empty and cannot be reviewed as a PDF. File counts overlap in subject matter; they do not count distinct discoveries. The mathematical review concentrated on the relevant articles, proofs and overviews. This is not a claim of a manual proof audit of every historical file or of access to every archive ever produced.

## 2. Compare candidate directions

- **Timing and phase transitions.** The moment/phase work and hidden-offset clocks suggest switching to Fourier coordinates where forbidden overlaps become vanished harmonics. Width, number of supported energies and mean energy are different costs. Another isolated spectral transition would not answer the broader task. The finite harmonic separation idea survived as the Fourier pinching step and the cyclic phase test.
- **Autonomous control.** The Chronos and later control work moved from permutations to more general gates subject to energy conservation. Sector decompositions and the cost of successful branches are powerful, but extending battery bounds to every quantum computation would require explicit reference-frame and reset rules. A fixed processor with all label information counted is a clean model that avoids treating a classical clock as free target information.
- **Entanglement and capacity.** Previously considered multi-copy and private-correlation obstructions do not provide control over arbitrary tensor powers or unrestricted distillation. No justified reduction from the phase tools to those limits emerged. No claim about NPT bound entanglement, channel capacity or a general resource theory is made.
- **Programmable dynamics.** Here the project had restricted exact results, a published conjecture, and an identifiable obstacle: a rank constraint on an arbitrary visible program cannot be enforced by averaging its state. This gave the strongest route to a full converse.
- **Measurement.** Initially a distinct candidate. After the gate argument, outcome certainty on sharp subspaces turned out to suffice for the same matrix estimate. A statistic-only extension became possible without assuming coherent readout, an available post-measurement state, or an external reference.

## 3. Reconstruct the relevant prior proofs

The historical programming papers use the span of matrix coefficients. For a representation with distinct irreducibles of dimensions dλ its coefficient space has dimension s=Σdλ². At minimum memory, an exact successful output forces the target tensor a label-dependent environment; the span constrains how many independent environment directions can coexist. This explains the initial plateau with small memory in the old reports, but it does not yield the high-success exponent at large N. For t copies of the defining representation the coefficient count is S_t. The later comparison paper on universal programming gives the more specific low-memory threshold 2S_t−S_(t−1); it is not assumed in the new proofs.

An early phase argument in the project used gate-orbit programs and finite support. The later file with-archives/channels/PHASE-PROGRAMMING.md already addresses arbitrary visible encoders for one use via a Poisson kernel. The cross-review file MULTI-CHARGE-PROGRAMMING.md extends to a restricted range and certain further cases. Accordingly a one-use phase result is not the objective. The present weighted Fourier inequality handles all t and N and bounds integrated odds, not just mean success.

## 4. Search, construction and revision

1. Identify the 2019 conjecture and distinguish it from the already-solved one-use query problem. Reject the shortcut of completing failure to an approximate channel: it loses the desired factor two in log cost.
2. Relate a successful row to target coordinate matrices. Replace a pairwise overlap estimate by a single trace-norm inequality for the weighted program Gram matrix. A compactly supported characteristic function dephases separated labels. Polar decoding converts it into an operational guessing task. Build a matching local exact processor with a coarse label and a fixed-size quantum correction. Use first-order cancellation for the other error regime.
3. Reconsider recycling. Comparing two normalized channels step by step charges too much. A single forward-defect ledger retains the factor from total loss even when the program is disturbed. Use a midpoint identity to control a common environment vector without dimension-dependent losses. A maximally spread Schur probe counts the recoverable information across t systems. This is a separate proof of the central converse at t=1.
4. Seek exact finite constants. General visible rank does not survive twirling, but restricted forward queries give a finite polynomial space. Multiplication by the gate is an isometry; its adjoint is an explicit success row. For a converse average only the positive inequality on coefficient space. Check the marginal law under a one-box down-step. Undo averaging on the range of the multiplier, then use monomial divisibility and polarization to obtain rigidity.
5. Check the optimized multiport formulas. They already realize the ratio, so remove any priority claim on that value as an achievable probability. Derive a direct contraction proof via cycle sums. A later source check credits existing all-channel compression; keep the construction to distinguish permutation-invariant mixed states from symmetric vectors.
6. On the circle, replace a rank-one test by a Schur product with a finite sawtooth and optimize the positive diagonal weights. Treat vanishing probabilities and exceptional perfect labels by truncation, not division through zero. Obtain the no-failure endpoint from a shift model and give a finite-grid witness that tolerates nonzero leakage.
7. For measurements, project each successful effect onto the corresponding target subspace. Control the sum via wrong outcome mass. Polar intertwining supplies the local upper bound. Withdraw the tempting generalization to arbitrary POVMs: projective decomposability is not automatic. Binary effects do decompose; equalize success first.
8. Execute independent integer/rational and numerical checks, replay results, inspect the rendered manuscript and revisit prior art. Explicitly separate prior achievability, proposed converse, formal verification and experimental evidence. See verification.md for test coverage.

## 5. Counterexamples to overclaims

- Twirling a pure program can produce a full-rank state. A symmetric-state optimizer says nothing by itself about the minimum rank of an unrestricted optimizer.
- A qubit trine cannot be an exact mixture of same-label sharp measurements. A general POVM exponent is not established by the sharp law.
- A fixed decoder with uncounted access to a target-dependent classical setting need not use any nontrivial quantum memory. The law counts *all* target-dependent information in the stated carrier model.
- The n-query canonical programs at dimensions S_n are not certified optimal among all visible programs of those dimensions by the n-query argument.
- Three-qubit phase-ladder predictions are not laboratory measurements or finite-size predictions for all qubit gates.

## 6. Strongest next route

Attack the exact finite visible-program problem without averaging the input Gram rank. A useful formulation is to take finite target sets and pure exact program choices. The program and successful-environment Gram matrices G,A satisfy G≥0, diag G=1, rank G≤N, A≥0 and G⊗I≥W†(A⊗I)W for the block target W. Conversely these inequalities define a contraction by mapping the program columns and arbitrary data vectors to the corresponding environment columns times the prescribed gate. Mixed programs can be replaced label by label by one pure component of no smaller success because every nonzero successful Choi component is on the target ray.

The difficult missing step is a **rank-sensitive inequality for that untwirled cone**. Extend the weighted phase witness from one shift to noncommuting coefficient multipliers on the unitary group, respecting all irreducible branches simultaneously. First check whether the conjectural finite equality at S_n is even true against small noncovariant programs. A failure there would not affect the exponent or the query optimum. For the infinite target set, finite exact feasibility at a fixed N and common guaranteed probability passes by compactness: eliminate program states existentially for each label in the compact set of success maps with bounded Choi dimension, and use the finite intersection property. This identifies precisely where a new inequality, rather than a larger simulation, is required.
