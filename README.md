# Magnetic Soundings Cap How Deep a Planet Can Hide Its Conductors, Even in Fully 3D Interiors

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/CWDJJ.LWVZG  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25774885  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25774884

## Abstract

Magnetic measurements at the surface or from orbit sense electrical conductors deep inside planets and moons, such as hot or partly molten rock, or an ocean under ice. Rigorous bounds that need no model of the interior were known mainly for conductivity that depends on depth alone. We prove such bounds for three-dimensional interiors, in which the conductivity may vary in every direction and may be anisotropic. The setting is linear, quasi-static induction in nonmagnetic bodies: a sphere with spherical-harmonic data, or laterally periodic ground under a uniform source field. (1) Certain matrices built from the responses at several frequencies must be positive semidefinite. This gives a test on a single magnetotelluric impedance tensor. Every horizontally layered anisotropic Earth that ends at depth in one of three standard ways passes it with its laterally uniform response, and no invertible real distortion of the electric field by shallow structure can change the result. (2) Responses at several frequencies and harmonics together cap the depth of the shallowest conductor, where every region with nonzero conductivity counts, and bound a weighted integral of the conductivity over the whole interior from below. (3) At imaginary frequencies, the surface admittance of an uneven thin ocean layer over a mantle is enclosed between two bounds; if the mantle is isotropic and radially symmetric, the width of the enclosure depends on the ocean alone. (4) Integrals of the response over all frequencies obey exact sum rules. (5) At imaginary frequencies, traces of the response lie between those of two averaged one-dimensional models, for a sphere without a surface layer and for periodic ground. In a sample of 2,397 impedance tensors from the EarthScope USArray, the test flags 297 tensors whose off-diagonal phases both look normal; 90 of them exceed three standard deviations of a simple noise model. For Europa, if the published lower bound 0.70 for the induction amplitude is read as twice the modulus of the diagonal dipole response, the shallowest conductor lies at most 175.0 km deep. This value was known for uniform spherical shells, and it now holds for every three-dimensional interior in our setting.

## Contents

- `paper/planetary_induction_bounds_v1.pdf`: the paper (v1, 47 pages).
- `paper/planetary_induction_bounds_v1.tex`: its LaTeX source.
- `paper/depth_caps.pdf, paper/ocean_sandwich.pdf, paper/dipping_anisotropy.pdf, paper/usarray_phase_tensor.pdf`: the figures.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 02:55:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982245** (`2026-12-30 03:07:13 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
