# A Strict Separation for Radial Screening of Three-Dimensional Coulomb Jellium

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24929967.svg)](https://doi.org/10.5281/zenodo.24929967)
[![License: CC BY 4.0](https://img.shields.io/badge/Paper-CC%20BY%204.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/)
[![License: MIT](https://img.shields.io/badge/Code%20%26%20Lean-MIT-blue.svg)](LICENSE)

**Author:** Xu Ziheng ([ORCID 0009-0002-8600-5189](https://orcid.org/0009-0002-8600-5189))  
**Preprint (Zenodo):** https://doi.org/10.5281/zenodo.24929967

## Main Result

At unit background density ($\rho = 1$) with Coulomb potential $v(x) = 1/|x|$ in $\mathbb{R}^3$, let $e_{\mathrm{Jel}}$ denote the neutral-cube thermodynamic ground-state energy per particle of classical Coulomb jellium, and let $C_{\mathrm{pure}} = \inf_{f \in \mathcal{F}_{\mathrm{pure}}} J(f)$ denote the infimum of the pure radial positive-type screening functional over real radial continuous positive-type functions $f$ with nonnegative integrable Coulomb deficit $q = v - f$. We prove the strict quantitative separation:

$$-e_{\mathrm{Jel}} \;\le\; 1.448089485043 \;<\; 1.448091799880 \;\le\; C_{\mathrm{pure}} \;\le\; 1.448106254110$$

with an exact rational separation margin of **`+2,314,837 × 10⁻¹²`** (in Wigner–Seitz $r_s$ units: approximately $0.89832302/r_s$ vs. $0.89832446/r_s$, compared with Lieb–Narnhofer $0.90000000/r_s$ and the BCC lattice value $0.89592926/r_s$). Neither bound relies on any hypothesis about the minimizing crystal structure.

## Repository Layout

| Path | Description |
| --- | --- |
| `paper/` | Camera-ready 14-page preprint (`manuscript.pdf`) and standalone LaTeX source (`manuscript.tex`, `references.bib`, `manuscript.bbl`). |
| `supplement/` | Self-contained 41-file exact-rational verification suite (two independent pure-Python engines, 6 rational certificate files in `data/`, full `SHA256SUMS` manifest, and 17 negative controls). Matches `referee-supplement-v2.zip` on Zenodo byte-for-byte. |
| `lean_jellium/` | Zero-dependency Lean 4 (`v4.16.0`) formal companion (13 files) checking 25 algebraic, combinatorial, Bernstein-reflection, and certificate-accounting declarations offline with zero `sorry` and zero `native_decide`. Matches `lean_jellium_v1.1.zip` on Zenodo byte-for-byte. |

## Independent Verification

### 1. Exact-Rational Full-Domain Verification (Python 3.10+ Standard Library Only)

No third-party packages, numerical optimizers, or network access are required. Run **without `-O`**:

```bash
cd supplement
python3 verify_all.py
```

Expected verification output (~45–65 seconds on a multi-core CPU):

```text
Physical upper / dual lower / pure upper (ticks of 10^-12): 1448089485043 1448091799880 1448106254110
Negative controls: 8 dual, 3 physical, 2 pure, 4 gate: PASS
Separation margin: +2,314,837 ticks
STRICT_SEPARATION_PROVED: True
```

### 2. Zero-Dependency Lean 4 Companion (`v4.16.0`)

With Lean 4 `v4.16.0` installed (no Mathlib download and no internet access required):

```bash
cd lean_jellium
lake build
lake env lean Jellium/AxiomAudit.lean
```

`Jellium/AxiomAudit.lean` prints the kernel axiom dependencies for all 25 listed declarations (9 exact finite declarations depend on no axioms; the remaining 16 depend only on subsets of `{propext, Classical.choice, Quot.sound}`). See `lean_jellium/README.md` and Appendix A of the manuscript for the explicit trust boundary between the Lean companion, the two exact Python engines, and external analytic/spherical-code theorems.

## Zenodo Archival Checksums (v1.0)

| Zenodo Artifact | SHA-256 |
| --- | --- |
| `manuscript.pdf` | `97d4924dc1f3dfcacdad1e08180289531487d9521505a4bc5f9d2cb24d85b75d` |
| `manuscript-source-final.tar.gz` | `98aa042e6f595412552578f8ca9da88482e61fce19d8c23b18293e1d048a904b` |
| `referee-supplement-v2.zip` | `be8ebcd2504402aea4101f165a02b43b654a570a9d4f1cef9535c226020e7d78` |
| `lean_jellium_v1.1.zip` | `75fadcdf132b6e40f6500220f47a1135d82054a15efe3f1256cb20752d90d356` |

## Citation

```bibtex
@misc{Xu2026Jellium,
  author       = {Xu, Ziheng},
  title        = {A strict separation for radial screening of three-dimensional {Coulomb} jellium},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  version      = {1.0},
  doi          = {10.5281/zenodo.24929967},
  url          = {https://doi.org/10.5281/zenodo.24929967}
}
```

## License

- **Manuscript (`paper/`):** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
- **Verification code and Lean 4 formalization (`supplement/`, `lean_jellium/`):** [MIT License](LICENSE)
