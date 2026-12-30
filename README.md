# Every Hard-Sphere Boltzmann Gas Near Equilibrium in a Periodic Box Follows an Exact Closed Fluid System, up to an Exponentially Decaying Error

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/HHGZT.SPQZB  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25771159  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25771158

## Abstract

We prove that near every Maxwellian the hard-sphere Boltzmann equation on the torus contains an exact fluid dynamics, at a fixed mean free path. There is a finite-dimensional locally invariant manifold of nonnegative states on which finitely many Fourier modes of density, momentum and energy determine the full velocity distribution, and suitable combinations of them obey a closed system of ordinary differential equations. For a given Maxwellian and a given cutoff between slow and fast modes there is a fixed exponential rate, larger than every decay rate of the linearized motion on the manifold, at which every nearby solution approaches exactly one solution on the manifold. When the mean free path is small compared with the box and the cutoff is chosen suitably, the manifold contains solutions out of equilibrium. One of them depends on one space variable and decays at exactly the slowest rate of the linearized equation. For a large mean free path the manifold may consist of Maxwellians only. Together with our earlier relaxation theorem this covers nonnegative data of positive mass and arbitrary size that depend on one space variable and are bounded with velocity decay of order greater than six: for a suitable cutoff every such gas eventually follows one solution of the closed system near its Maxwellian, possibly the Maxwellian itself, with an error that decays at the fixed faster rate. McKean (1969) described fluid mechanics as the motion on an invariant manifold, and Truesdell and Muncaster (1980) conjectured that the solutions of an appropriate class approach solutions that are determined by their fluid fields. To our knowledge, for the nonlinear Boltzmann equation attraction to such solutions out of equilibrium was not known before. Our manifold is a finite-dimensional version of their picture. In the whole space and in periodic boxes of any size, the distribution is a functional of the past fluid fields that is exponentially less sensitive to earlier times, up to an exponentially decaying influence of the initial data, as long as the solution stays close to a Maxwellian. For wave lengths below a fixed multiple of the mean free path the linearized equation has no eigenvalues at all. So for these modes there is no linear closure in terms of the fluid fields at the same time.

## Lean 4 verification

- **Lean 4 source:** https://github.com/david44hello/paper_exact_fluid_dynamics_boltzmann/tree/main/lean
- **Scope (version 1):** All six main results of the paper (`Theorem 2.1`, `Proposition 2.7`, `Proposition 2.9`, `Corollary 2.10`, `Proposition 3.1`, and `Theorem 4.1` with `Remark 4.2`) are proved in Lean 4 given cited results from the literature; the external inputs are not proved here and appear as explicit hypotheses (no custom axioms and no steps of this paper's own proof assumed). See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for the exact per-claim statements and cited mathematical inputs.
- **Verification:** Checked with Lean 4 (4.37.1), `lake comparator`, and `nanoda`, with no custom axioms.

## Contents

- `paper/exact_fluid_dynamics_boltzmann_v1.pdf`: the paper (v1, 20 pages).
- `paper/exact_fluid_dynamics_boltzmann_v1.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization (`lean/README.md`, `lean/CLAIM_MAP.tsv`, `lean/WHAT_TO_READ.md`, and proof sources).
- `LICENSE`: copyright and rights notice.
- `SHA256SUMS`: checksums of the files.
- `timestamps/`: cryptographic RFC 3161 and OpenTimestamps proofs (`timestamps/v1/`, `timestamps/lean_v1/`).

## License

- The paper (`paper/`) and Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_exact_fluid_dynamics_boltzmann/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_exact_fluid_dynamics_boltzmann/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 00:30:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982230** (`2026-12-30 00:48:55 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_exact_fluid_dynamics_boltzmann/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_exact_fluid_dynamics_boltzmann/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (328 files: Lean 4 formalization under `lean/`) | RFC 3161 (DigiCert): `2026-12-30 05:50:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982268** (`2026-12-30 06:06:22 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
