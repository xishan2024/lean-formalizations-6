# Gisin’s Theorem for Genuine Multipartite Nonlocality on a Single Copy

[Preprint](https://doi.org/10.5281/zenodo.25128580) (latest version). This formalization corresponds to v2.

## Results

For two or more parties of arbitrary finite local dimensions, a pure state is genuinely multipartite entangled if and only if finitely many local projective measurements on a single copy produce correlations outside the NS₂ model.

The project also proves that there are genuinely entangled pure states, both in a four-party system and in all-qubit systems with 6j+1 parties for every sufficiently large j, whose correlations admit a Svetlichny model across a fixed bipartition for every finite menu of local POVMs.

- [NS₂ theorem](AssembleRayAdvance.lean#L108): `SingleCopyGisin.original_gisin`.
- [Four-party counterexample](SvetlichnyCounterexample.lean#L52): `SingleCopyGisin.Svetlichny.four_party_counterexample`.
- [All-qubit counterexamples](SvetlichnyCounterexample.lean#L58): `SingleCopyGisin.Svetlichny.qubit_counterexample`.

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
