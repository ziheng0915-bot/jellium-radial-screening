# Referee guide: strict two-point separation in unit-density classical Jellium

**Run:** unpack this directory, keep its structure intact, and run `python3 verify_all.py` (Windows: `py -3 verify_all.py`). Use standard CPython 3.10 or newer, without `-O`. No packages, network, external solver, previous outputs or installation are required. The six data files are checked before any calculation. A missing input, unresolved enclosure, unexpected rejection or failed inequality terminates the run without a positive verdict.

**What is certified?** In units of one trillionth, the ceiling on the negative of the physical energy is 1,448,089,485,043; the pure-class lower obstruction is 1,448,091,799,880; the pure-class comparison ceiling is 1,448,106,254,110. The obstruction exceeds the *physical* ceiling by 2,314,837 ticks. It does not exceed the pure ceiling. This distinguishes the method from the underlying physical energy; it neither determines the exact energy nor identifies a minimizing crystal.

| Certificate in `data/` | Producer check | Independent referee check |
|---|---|---|
| `physical_screen168.json` | `physical.py` with `verify_multi*.py`: full radial and Fourier rays, guard hypotheses and weighted spherical counts; `dilation.py`: homogeneous cost | `geometry.py` and `fourcheck.py`: separate angular/count and Fourier checks; `radial.py`: localized projective polynomial bounds, including infinity; `scaling.py`: independently computed cost |
| `dual_witness.json` | `dual.py`, `kernels.py`: rational outward quadrature, multipoint sine transforms, interpolation bounds on all intervals and analytic tails | `taper.py`, `spectral.py`, `calc.py`: separate cardinal quadrature, outward trigonometric enclosures, knotwise positivity, smoothing loss and objective |
| `pure_base.json` + `pure_2pt_screen.json` | `pure.py`, `base_screen.py`, `pure_polynomial.py`: radial complement, transformed spectrum, added exponential and dilation | `pure.py`, `pure_symbol.py`: independently check the base radial polynomial on the half-line and use the complementary projective frequency coordinate |
| `cap_polynomials.json` + `cap_inequalities.json` | Delsarte LP polynomials for $k=15,16$ and capacity tables (`angles.py` / `base_screen.py` isolate Tammes $N=13,14$ roots) | Independent Delsarte evaluation, angular corners and integer combinatorics. The identified optimal Tammes configurations are external theorems, as cited in the paper. |

Module names in the two right-hand columns are relative to `producer/` and `referee/`. Only the root entrypoint `verify_all.py` (run without `-O`) constitutes the full verification gate; standalone module invocations are component diagnostics. The independent lower bounds from the dual engines may differ: the gate uses the *smaller* one while also rejecting cross-engine contradictions (`max(dual) > min(pure)`). Positive controls alone do not suffice: 13 file-level mutation tests in `producer/` check invalid spectral gaps, atom signs, dilation, attenuation, radial signs, spline endpoints, geometric counts, rounding and pure-screen claims, and 4 gate controls check ties, missing evidence, inconsistent pure endpoints and cross-engine contradictions.

Measured clean replay: **62.78 seconds**, CPython 3.12.16, Linux x86-64 (AMD EPYC 9V74). It uses up to eight concurrent checks; slower machines may take longer. Exact output from that run:
```
Physical upper / dual lower / pure upper (ticks of 10^-12): 1448089485043 1448091799880 1448106254110
Negative controls: 8 dual, 3 physical, 2 pure, 4 gate: PASS
Separation margin: +2,314,837 ticks
STRICT_SEPARATION_PROVED: True
Elapsed seconds: 62.78
```

**Checksums & License:** all raw data hashes below are SHA-256; `verify_all.py` verifies both these six data pins and the full `SHA256SUMS` manifest (covering all source, data, and documentation files) before running. Released under the MIT License (see `LICENSE`).

```text
325a2d1ee608f27ee27ac4061f147df0db19f867566a8375a6e4abb8f26fc9fe  data/cap_inequalities.json
b8cc18602b0c37b2f972748bf1a974f06f131528b27ca7a2b5d290d0bde1c0ba  data/cap_polynomials.json
b24a710e78640515c8ea13c05732998f1b658a8a18bcffb72efb714c28f09bdc  data/dual_witness.json
36f3ad41d0ecf18381f117c5c16b51bdd9d5e14bda49f9848cdf0101d52c1d94  data/physical_screen168.json
04a54930b45e4079840f9b2ed1dc3c2b240fe8f5925d3cbea5327f28eedbde30  data/pure_2pt_screen.json
b63a42ad59fa61e31aa93d28d39415a4890756287598ad4f875b239deb537c30  data/pure_base.json
```
