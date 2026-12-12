Pate's permanent inequality in order four
Project Prometheus II | Research draft v3 | 12 December 2026

This replaces the previous finite-exponent reduction with a different
argument covering *all* positive integer exponents for orders through four.
No prior drafts are needed to read the five-page argument.

Four-forms.pdf   Complete proof including assumptions and references.
Four-forms.tex   LaTeX source. Build with pdfLaTeX twice (TeX Live).
check.py         Exact checks. Python 3.9+ standard library only.
check.txt        Captured output.
SHA256SUMS       File hashes, excluding this manifest itself.

Reproduce from the unzipped directory:
    sha256sum -c SHA256SUMS
    python3 check.py > fresh.txt
    diff -u check.txt fresh.txt

What is checked:
* Exact rational inequalities for all the constants and the recursion used
  for binomial ratios, including base cases at k=3.
* Polynomial identities with separate indeterminates for every directed
  entry off the diagonal, the compression coefficient and the gain. This
  checks identities in Sections 3 and 4 by a different enumerative path.
* 320 exact finite examples, including non-real, deficient-rank and
  negatively correlated matrices, using coefficient extraction from the
  row polynomial for the repeated permanent. The identity follows by
  grouping permutations by the assigned original columns: each assignment
  with k hits per original column has (k!)^n lifts to labelled columns.
* These are arithmetic cross-checks, not an automated proof. The
  mathematical proof is independent of every computation in this folder.

Scope:
No claim is made for all matrix orders, an arbitrary second factor in the
Kronecker product, Stieltjes positivity, or unequal multiplicities. The
research draft has not received peer review, and historical priority is not
certified. The two cited AIRR deposits are recent working papers, not
assumptions of the proof.

