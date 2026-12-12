# Project Omega | The memory of a fallible quantum gate
Research draft • 12 December 2026 • Unreviewed

Open BREAKTHROUGH.html locally after extracting this archive. There are no external scripts, fonts or runtime dependencies for that page. Its paper and verification links are relative.

- **manuscript/Omega.pdf** and **Omega.tex**: 13-page manuscript and full source. Sections 1–3 contain the main claim. Sections 4–5 give a separate exact *query*-budget theorem and construction; do not infer a finite solution for arbitrary visible programs from that theorem.
- **analysis/verification.md**: adversarial checks, theorem dependency graph, implementation caveats and external verification plan.
- **analysis/novelty.md**: scope of prior work and priority risks. References in the paper link to original sources.
- **analysis/research-log.md**: research sequence, archive reconstruction, corrections and further directions.
- **analysis/archive-index.json**: hashes, sizes and screening counts for recovered historical project materials. These are provenance records, not dependencies of the proofs.
- **verification/**: exact regression certificates, floating-point stress tests and the example confidence calculation. The results are deterministic for the listed development stack, modulo floating-point and platform differences.

## Reproduce

From the extracted root, with assertions enabled:

```sh
sha256sum -c SHA256SUMS     # macOS: shasum -a 256 -c SHA256SUMS
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B verification/exact.py
python3 -B verification/stress.py
python3 -B verification/measurement.py
```

Compare stdout with each corresponding *-results.json. The reference run used Python 3.12.16; exact.py is standard-library only. stress.py needs NumPy (tested 2.3.5) and measurement.py also needs SciPy (tested 1.17.0). Small numerical or random-generator differences across versions are not proof failures; a violated inequality beyond tolerance warrants investigation. No network, inputs or large accelerator are needed. Do not use python -O. These are finite checks; none is a theorem prover.

To rebuild the paper on a standard TeX Live installation with Latin Modern, geometry, hyperref, microtype, booktabs, xcolor and AMS packages:

```sh
cd manuscript
pdflatex -halt-on-error Omega.tex
pdflatex -halt-on-error Omega.tex
pdflatex -halt-on-error Omega.tex
```

PDF metadata, font versions and timestamps can change the rebuilt PDF hash. The provided manifest describes the distributed files.

Optional, historical only: run `python3 verification/inventory.py DIRECTORY` on local copies of the three named prior ZIPs listed in that script with Poppler pdftotext installed. It indexes nested archives without executing their contents. PDF text counts may vary by Poppler version. Prior archives, private project materials and external papers are not bundled. The analysis does not assume the prior drafts to be true.
