# `lean_jellium` — Zero-Dependency Lean 4 Companion for 3D Classical Coulomb Jellium Radial Screening

This archive is a **zero-external-dependency, zero-`sorry`, zero-`native_decide` Lean 4 (`v4.16.0`)** formal companion for selected finite algebraic, combinatorial, Bernstein-subdivision, smoothing/pairing, and exact-certificate steps of the manuscript *A strict separation for radial screening of three-dimensional Coulomb jellium*:

$$-e_{\mathrm{Jel}} \;\le\; 1.448089485043 \;<\; 1.448091799880 \;\le\; C_{\mathrm{pure}} \;\le\; 1.448106254110$$

(exact integer separation margin $+2{,}314{,}837 \times 10^{-12}$). It is a formal companion for the listed declarations, **not** an end-to-end formalization of the analytic thermodynamic theorem.

## Offline Verification

With Lean 4 `v4.16.0` (`lean` and `lake`) already installed, run the following two commands from an unpacked archive directory (no Mathlib download and no network access required):

```bash
lake build
lake env lean Jellium/AxiomAudit.lean
```

`Jellium/AxiomAudit.lean` prints the Lean kernel axiom dependency set for all 25 listed declarations. Each dependency set should be empty or a subset of `{propext, Classical.choice, Quot.sound}` (with no `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms).

## Module Map & Verified Scope

| Module | Proved Declarations (Zero `sorry`, Zero `native_decide`) | Scope |
|---|---|---|
| `Jellium/OrderedField.lean` | Abstract linearly ordered field interface (`OrdField F`; no concrete $\mathbb{R}$ or $\mathbb{Q}$ instance is shipped) and pure-algebraic `concave_quad_ge_corners` | Universal over any `OrdField F` |
| `Jellium/GuardedPeeling.lean` | **Lemma 4** (`angular_corners_bound` on $[d, b] \times [a, b]$), exact Musin–Tarasov $N=13, 14$ rational cosine margins (`tammes13_threshold_valid`, `tammes14_threshold_valid`), and **Theorem 5** (`guarded_layer_peeling` on finite configurations with multiplicities, given the local capacity hypotheses) | Universal over any `OrdField F` & finite configuration |
| `Jellium/SmoothingAndPairing.lean` | `sinc4_real_cone_preserved` ($1 + s h \ge 0$ for $s \in [0, 1]$), `symm_smoothing_loss_id` & `symm_smoothing_loss_bound` ($\frac{t^2}{q^2 - t^2} \le \frac{2\delta^2}{q^2}$), `pairing_identity_lower_bound` (algebraic implication from the pairing identity and sign hypotheses), and `strict_separation_theorem` | Universal over any `OrdField F` |
| `Jellium/Bernstein.lean` | Exact de Casteljau evaluation `evalBernstein`, `bernstein_lower_bound`, `bernstein_nonneg`, `bernstein_mono`, `bernstein_outward_sound`, exact left/right subdivision (`evalBernstein_subLeft`, `evalBernstein_subRight`), and adaptive tree soundness (`bernstein_tree_sound`) | Universal over any `OrdField F` |
| `Jellium/CertData.lean` | Exact integer/rational tables matching `data/physical_screen168.json` and the rounded-down Bernstein vectors of $-P$ for Delsarte $k=15, 16$ (`data/cap_polynomials.json` / `data/cap_inequalities.json`) | Exact data |
| `Jellium/Certificates.lean` | Reflection-sound integer midpoint Bernstein checker (`checkBTree_sound`), kernel-checked nonnegativity on $[0, 1]$ of the outward-rounded-down negated Delsarte polynomials $-P$ for $k=15$ (19 boxes) and $k=16$ (9 boxes), scalar inequalities used by the four-colour Gram rank-3 obstruction (`four_colour_gram_rank3_impossible`), Erdős–Szekeres numerical recurrence `ramseyRec 3 4 = 10` (`ramsey_rec_3_4_eq_10`, supporting the sufficient upper bound $R(3,4) \le 10$), exact coefficient normalization (`s168_normalized`), all 164 ordinary band geometries (`s168_all_164_bands_valid`), and similarity-scaled multi-pole + guard objective arithmetic (`s168_scaled_objective_le_1448089485043`) | Kernel `decide` + reflection to any `OrdField F` |
| `Jellium/StrictSeparation.lean` | Exact integer endpoint gate (`exact_endpoint_gate_primary`) and conditional `OrdField F` strict-separation comparison (`strict_separation_primary`) given physical and dual bounds | Conditional separation gate |

## Explicit Trust Boundary

1. **Checked inside the Lean 4 kernel**: The 25 declarations audited by `Jellium/AxiomAudit.lean` (ordered-field corner algebra, finite guarded layer peeling under its local capacity hypotheses, $\operatorname{sinc}^4$ cone preservation, rational smoothing-loss bound, algebraic pairing implication, de Casteljau Bernstein subdivision and `checkBTree_sound` reflection, nonnegativity on $[0,1]$ of the stored rounded-down integer Bernstein vectors `delsarte15_bernLo` and `delsarte16_bernLo`, scalar four-colour Gram inequalities, the numerical recurrence `ramseyRec 3 4 = 10`, normalization and 164 ordinary band geometries of the degree-168 physical screen, its similarity-scaled objective arithmetic using the hardcoded rational upper bound $\pi \le 314159265358979323846264338328 / 10^{29}$, and the conditional strict-separation endpoint comparison).
2. **Checked by two independent exact-rational Python engines in the companion referee supplement (`verify_all.py`, run from the separately unpacked supplement archive)**: Full radial and spectral domain positivity of the degree-168 physical screen (including the 4 structured guard geometries/caps and the Legendre-to-Bernstein conversion & outward rounding for Delsarte $k=15,16$), Machin $\pi$ enclosures, full radial and spectral verification and objective enclosure of the 397-knot, 56-atom dual obstruction witness, and the degree-72 pure comparison screen (`1.448106254110`).
3. **External analytic and combinatorial theorems**: Existence of the neutral-cube thermodynamic limit (Lieb–Narnhofer 1975, 1976; Lewin–Lieb–Seiringer 2018, 2019), Bochner's and Fubini's theorems on $\mathbb{R}^3$, and published spherical-code optimality theorems for $N=13$ and $N=14$ (Musin–Tarasov 2012, 2015).

## License

Released under the MIT License (see `LICENSE`).
