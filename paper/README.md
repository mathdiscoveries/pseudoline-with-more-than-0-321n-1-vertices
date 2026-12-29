# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Recompute the numbers of the paper. | Section 9 | 1 s |
| `paper/figures/figure.py` | Draw the figures of the paper: floating-point renderings of explicit coordinate formulas. | Section 9 | 16 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The timed runs used Python 3.11.15.
The Python import scan found matplotlib, numpy.

## Copies with changes

Programs supplied with changes:

- `figures/figure.py`: a copy; the first comment says that the drawing is computed in floating point; no line of code differs. SHA-256 of the original: `5abb08a786de3051a7e510871117ab5ceac4b13736cb5f6cbc4c693cfacf0cbc`; of this copy: `6040a180dd6f851db76b36a188f5be3f8b4587da710648c5580af42c8596e250`.

These files belong to the edition 2026-12-28-v3 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `compute.py`: only comments differ. SHA-256 of the original: `c02c7b83fef0437f50b5d6e1f8999b6e2480ecefe47ad146f73a6c21d58c7150`; of this copy: `55af65202663b0dfcc261d2f49c8e0b240e308f86f6cd01b0a812d172cfe81d0`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `a2d95e746309d3a71da7904fa448753e9d0d86af6195ca934b06c26ccd09e00b`; of this copy: `ce9ca73b1983cf5fda37e287a9b2ae1ac0500d901e1004d2dc02d3e9066b24f0`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
