# A certified lower bound for three-dimensional Coulomb Jellium

**Geometric prices and a strict gap to pure radial screening**

Xu Ziheng · [ORCID](https://orcid.org/0009-0002-8600-5189) · [2740312534@zju.edu.cn](mailto:2740312534@zju.edu.cn) · Version 2.0

[Signed paper](01_Paper/main.pdf) · [LaTeX](01_Paper/main.tex) · [Paper to Lean](02_Proof_Map/paper_to_lean_map.md) · [Lean reproduction](03_Lean_Supplement/README.md)

At density one with interaction 1/r, the paper proves a lower bound of −1.448053927420 for the energy per particle in neutral cubes with unrestricted point locations. An independent dual bound of 1.448091799880 for the cost in the specified pure radial screening class gives a guaranteed gap of 0.000037872460. BCC serves as a trial comparison.

## Changes since [version 1.0](https://doi.org/10.5281/zenodo.24929967)

The physical estimate incorporates stability, local geometry and three real-space credits. The supplement includes exact rational checks, a Lean 4 proof with explicit external geometric hypotheses, and a map of theorem statements and evidence. The paper describes AI assistance on page 38.

## Verification

Keep original bytes and relative paths. From the repository root on Linux:

~~~bash
sha256sum -c SHA256SUMS
cd 04_Exact_Python_Checks
python3 -I -S -B verify_all.py
python3 -I -S -B separation/checks_separation.py
python3 -I -S -B portable/run_portable.py
~~~

Python 3.10+ with the standard library suffices for these checks. See 05_Review_Logs for reference outputs. For Lean follow the separate instructions linked above. For the manuscript, run pdflatex on main.tex three times in a working copy of 01_Paper. Preserve the distributed PDF for hash checks.
