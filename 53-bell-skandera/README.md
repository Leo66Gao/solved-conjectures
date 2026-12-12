# Bell–Skandera conjecture

**Complete computer-assisted proof draft. Not peer reviewed or formally verified.**

The draft addresses [Conjecture 4.1 of Bell and Skandera (2007)](https://www.lehigh.edu/~mas906/papers/logc.pdf) in every degree, without a monicity assumption. It shows that the coefficients of a real-rooted polynomial with positive integer coefficients and constant term 1 are the face counts of a finite simplicial complex.

- [Manuscript (PDF)](Bell-Skandera.pdf) · [LaTeX source](Bell-Skandera.tex)
- [Reproduction archive](Bell-Skandera.zip) · [Expected output](verification.txt) · [Checksums](SHA256SUMS)

Run the three standard-library Python checkers from this directory, without optimization:

```sh
python3 verify.py
python3 replay.py
python3 appendix.py
```

The first two independently check the finite reduction of 341,829 cases over 85 degree/rank pairs. The third checks appendix indexing and finite margins. The scripts do not formally verify the mathematical reduction. This is AI-assisted research; independent review and priority assessment are pending.
