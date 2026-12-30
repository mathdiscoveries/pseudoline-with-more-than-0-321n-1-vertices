# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Recompute the numbers of the paper. | Section 9 | 1 s |
| `paper/figures/figure.py` | Draw the figures of the paper: floating-point renderings of explicit coordinate formulas. | Section 9 | 2 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Theorem 1: Let n be at least 3 and let n pseudolines in the real projective plane, not all through one point, form an arrangement. (a) There are numbers R_v in (0, pi/2), one for each vertex v, such that the sum of r_v R_v is at least n pi/2 and the sum of A_{r_v}(R_v) is at most 2 pi. (b) Some pseudoline contains more than 0.321n+1 vertices. | Lean proof assuming Labelled edge-tangent polyhedron theorem (P) of Section 1 The explicit hypothesis hKAT is the labelled edge-tangent polyhedron theorem (P). Springborn (2005), Theorem 1, gives the polyhedral type version. Steinitz and Whitney identify the type, and Bobenko and Springborn (2004), Theorem 1, give uniqueness of the marked circle pattern. An integer n at least 3 and an arrangement of n pseudolines in the real projective plane, not all through one point. | none named |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The timed runs used Python 3.11.2.
The Python import scan found matplotlib, numpy.

## Copies with changes

Programs supplied with changes:

- `figures/figure.py`: a copy; the first comment says that the drawing is computed in floating point; no line of code differs. SHA-256 of the original: `5abb08a786de3051a7e510871117ab5ceac4b13736cb5f6cbc4c693cfacf0cbc`; of this copy: `6040a180dd6f851db76b36a188f5be3f8b4587da710648c5580af42c8596e250`.

These files belong to the edition 2026-12-30-v4 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `a2d95e746309d3a71da7904fa448753e9d0d86af6195ca934b06c26ccd09e00b`; of this copy: `ce9ca73b1983cf5fda37e287a9b2ae1ac0500d901e1004d2dc02d3e9066b24f0`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
