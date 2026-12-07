# rh-consequences

Prime-counting consequences of the Riemann hypothesis, proven in Lean 4 **inside the environment of the community proof of RH** ([leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis), proof by Levent Alpöge with Claude). Every result below is derived from that repository's `riemannHypothesis : RiemannHypothesis` and uses only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`); no `sorry`, no `admit`, no `native_decide`.

## Results

From `riemannHypothesis` (file `WallsMeetRHSharp_v1.0_11-27-2026.lean`, namespace `WallsMeetRHSharp`; `Li` is `TauCeti.Real.logIntegral`):

| Theorem | Statement |
|---|---|
| `logDeriv_bound_of_RH_gap` | ‖ζ′/ζ(s) + 1/(s−1)‖ ≤ (C/a)·log(\|Im s\|+2) for 1/2 + a ≤ Re s ≤ 2, one C for every gap 0 < a ≤ 1 |
| `psi_sub_le_of_RH` | for every δ > 0: \|ψ(x) − x\| ≤ C·x^(1/2+δ) |
| `psi_sub_le_sqrt_log_cube_of_RH` | \|ψ(x) − x\| ≤ C·√x·(log x)³ |
| `theta_sub_le_sqrt_log_cube_of_RH` | \|θ(x) − x\| ≤ C·√x·(log x)³ |
| `primeCounting_sub_logIntegral_le_of_RH` | for every δ > 0: \|π(x) − Li(x)\| ≤ C·x^(1/2+δ) |
| `primeCounting_sub_logIntegral_le_sqrt_log_sq_of_RH` | \|π(x) − Li(x)\| ≤ C·√x·(log x)² |
| `psi_sub_le_sqrt_log_sq_of_RH` (VonKoch file) | \|ψ(x) − x\| ≤ C·√x·(log x)², von Koch's form |
| `theta_sub_le_sqrt_log_sq_of_RH` (VonKoch file) | \|θ(x) − x\| ≤ C·√x·(log x)² |
| `primeCounting_sub_logIntegral_le_sqrt_log_of_RH` (VonKoch file) | \|π(x) − Li(x)\| ≤ C·√x·log x |

From the generalized Riemann hypothesis for Dirichlet L-functions (same repository's `LFunction_eq_zero_re`), file `WingFamiliesGRH_v1.0_11-27-2026.lean`:

| Theorem | Statement |
|---|---|
| `logDeriv_LFunction_le_of_GRH_gap` | for a nonprincipal χ: ‖L′/L(s, χ)‖ ≤ (C/a)·log(\|Im s\|+2) for 1/2 + a ≤ Re s ≤ 2 |
| `psi_chi_le_of_GRH` | for a nonprincipal χ: \|Σ_{n≤x} χ(n)Λ(n)\| ≤ C·√x·(log x)³ |
| `wing_families_meet_grh` | primes ≡ 1 and ≡ 5 (mod 6) each number Li(x)/2 + O(√x·(log x)²), and their difference is O(√x·(log x)²) |

The route: a bound on ζ′/ζ to the right of the critical line, uniform in the distance to it (every zero in Tau Ceti's window has real part 1/2 by RH), then Tau Ceti's smoothed Perron contour estimate, the smoothed-to-sharp ψ comparison, and a θ-to-π transfer. Von Koch's form (`WallsMeetRHVonKoch_v1.0_11-27-2026.lean`) comes from a kernel-checked truncated explicit formula: a rectangle [1/4, 1 + 1/log x] × [−T, T], a residue at every zero of ζ inside it (each on Re s = 1/2), Tau Ceti's rectangle residue theorem and safe heights. Not formalized here: Schoenfeld's explicit constants.

An earlier, weaker file (`WallsMeetRH_v1.0_11-27-2026.lean`) gets a power saving x^(1−δ) through Tau Ceti's Ingham transfer.

## One application: the wall count

Both files also carry an application to Turaq Rayn-McLean's wall count W(N) = 2 + #{n ≤ N passing the wall test}, proven equal to π(N) (`prime_count_walls`; the wall test reads every block 6j ± 1 by its own wall index, see [mirror-numbers](https://github.com/HaveMindHive/mirror-numbers)): `walls_meet_rh_half` (|W(N) − Li(N)| ≤ C·N^(1/2+δ)) and `walls_meet_rh_sqrt` (≤ C·√N·(log N)², N ≥ 55).

## Schoenfeld's constant

Schoenfeld's exact bounds |ψ(x) − x|, |θ(x) − x| ≤ √x·(log x)²/(8π), for every x ≥ 10¹⁵, are now proven from the formalized Riemann hypothesis in [schoenfeld-lean](https://github.com/HaveMindHive/schoenfeld-lean). Paper: [DOI 10.5281/zenodo.24606897](https://doi.org/10.5281/zenodo.24606897).

## Check it

You need a built clone of `leanprover-community/riemann-hypothesis` (tested at commit `8c828ed`, Lean v4.37.0-rc1), with the Tau Ceti modules these files import available in its `.lake`:

```
./check_v1.0_11-27-2026.sh /path/to/riemann-hypothesis
```

Each file ends with `#print axioms` lines; the expected output is `[propext, Classical.choice, Quot.sound]` for every theorem.

## Credits and licence

Riemann hypothesis: Levent Alpöge with Claude, condensed by the Lean community. Tau Ceti: the Tau Ceti contributors (two lemmas copied, see `NOTICE`). Formalization here by Turaq Rayn-McLean with Anthropic's Claude. Apache-2.0 (`LICENSE`, `NOTICE`).
