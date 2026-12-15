# Gisin’s Theorem for Genuine Multipartite Nonlocality on a Single Copy

[Preprint](https://doi.org/10.5281/zenodo.25128581).

## Theorem

For any number of parties in arbitrary finite local dimensions, a pure state is genuinely multipartite entangled if and only if finitely many local projective measurements on one copy give correlations outside the `NS₂` model.

[Lean proof](AssembleRayAdvance.lean): `SingleCopyGisin.original_gisin`.

## Proof structure

- [Bipartite case](RankBipartite.lean) and [reduction to qubits](RankForwardReduction.lean).
- [Qubit case with an all-D family of pairs](RankAllDComplete.lean) and [extension of the measurement chain in the non-D case](AssembleRayAdvance.lean).
- [Converse](RankProductNS2.lean): a pure state that is product across a cut has an `NS₂` model for every finite menu of local projective measurements.

## Build

With Lean 4.35.0 and the pinned Mathlib revision:

```sh
lake exe cache get
lake build
```
