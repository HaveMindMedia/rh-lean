# bach-sharp-stepA

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24614715.svg)](https://doi.org/10.5281/zenodo.24614715)


Bach's sharp constant 2/log²3 for generating (ℤ/m)ˣ by small units, proved in Lean 4 under GRH for every modulus **m ≥ 16,699,000,000,000** (about 2^43.925; the finite range checks run as `native_decide` certificates, see the trust boundary below), lowering the previous threshold 5·2^49 (about 2^49.32).

## The question

Bach (*Explicit bounds for primality testing and related problems*, Math. Comp. 55 (1990) 355–380) proved under GRH that the units ≤ 2 log²m generate (ℤ/m)ˣ (the constant behind deterministic Miller–Rabin). At the end of §6 he notes that computation allows the constant 2/log²3 = 1.657… in his Theorem 2, "the best possible constant", and that this might also hold for Theorem 3, "but no attempt has been made to verify such a claim."

[senamakel/conjectures-lean, `conjectures/bach-sharp-grh`](https://github.com/senamakel/conjectures-lean/tree/main/conjectures/bach-sharp-grh) proves the sharp bound under GRH for m < 2^17 and for m ≥ 5·2^49, and shows 2/log²3 cannot be lowered. The range in between was open.

## What this adds

- `BachSharp.StepA.sharp_from_M0_of_GRH`: under GRH (`DirichletLNonvanishingRightOfHalf`), for every q ≥ M0 = 16,699,000,000,000 and every proper subgroup H of (ℤ/q)ˣ there is a ∉ H with a ≤ (2/log²3)·log²q. For q ≥ 5·2^49 it uses upstream's `sharp_large_of_GRH`.
- `sharp_of_GRH_of_gapA`: GRH plus the bound on the remaining range 2^17 ≤ q < M0 (`SharpGapA`) gives upstream's full `SharpSubgroupBound ∧ SharpGeneratorBound`.
- How: upstream's soundness argument (`LLS.budgetU_nonpos` and friends) already works for any cutoff P0 ≥ 2; only the checker fixed P0 = 53. `BachSharpStepA/Sound.lean` adds the checker with P0 as a parameter (`unifOKP`, `blockOKP_sound`, `checkChunkP_sound`); one cutoff P0 = 127 covers [M0, 5·2^49) in 5253 blocks (`chunk_ok_A0`, about 68 s CPU). Exact-rational scans show this method's last failing block is [16698741861507, 16698742856829).
- Remaining open range: 2^17 ≤ m < M0. About 1.04·10⁶ moduli there fail every budget test; computing G(m) for all of them exactly gives max G(m)/log²m = 0.4923 (at m = 164220) against 1.657, with no violation. Closing it formally needs a smooth-kernel block checker and per-modulus generation certificates.

## Trust boundary

`#print axioms BachSharp.StepA.sharp_from_M0_of_GRH`: `propext`, `Classical.choice`, `Quot.sound`, and the `native_decide` axioms of `chunk_ok_A0` (new) and upstream's `chunk_ok_L0`, `chunk_ok_L1` (see `axioms-stepA_v1.0_11-27-2026.txt`). A kernel-only `decide` of one block did not finish in 17 minutes. GRH is a hypothesis of the theorems; `Unconditional/BachSharpStepAUnconditional.lean` discharges it with the Lean proof of GRH for Dirichlet L-functions in [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis), following upstream's Unconditional folder, but it has not yet been built here (it needs upstream's Mathlib pin and about 93 GB of build cache).

## Build

Clone upstream at commit f34a5482 next to this folder as `upstream/` (so `../upstream/conjectures/bach-sharp-grh` exists), build it (`lake exe cache get`, `lake build BachSharp`), then here: `lake build BachSharpStepA` and `lake env lean Axioms.lean`.

## Credits and licence

Built on senamakel/conjectures-lean (GPL-3.0); upstream credit headers kept. Step A by Turaq Rayn-McLean with Claude (Anthropic). GPL-3.0.
