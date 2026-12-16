# Gisin’s Theorem for Genuine Multipartite Nonlocality on a Single Copy

[Preprint](https://doi.org/10.5281/zenodo.25128580) (latest version). This formalization corresponds to [v3](https://doi.org/10.5281/zenodo.25265028).

## Results

For two or more parties of arbitrary finite local dimensions, a pure state is genuinely multipartite entangled if and only if finite local projective measurement menus on a single copy yield correlations outside this model class. The theorem applies to the class of K₂ models with order-invariant weighted contributions for each bipartition, which includes all NS₂ models and T₂ models satisfying the same condition.

The counterexample gives a genuinely multipartite entangled pure state of four parties. Across the same fixed bipartition, the four-party state admits a Svetlichny model for each finite menu of local POVMs.

- [Single-copy theorem](PrivateTimeOrderedMain.lean#L169): `SingleCopyGisin.TimeOrdered.orderInvariant_gisin`.
- [Four-party counterexample](GisinRevisionSolution.lean#L9): `SingleCopyGisin.Svetlichny.single_copy_svetlichny_counterexample`.

## Proof structure

- The single-copy theorem uses fixed-order normalization, the connected pair chain, and induction after reducing local ranks.
- The counterexample uses common cap masses and first moments, overlap transfers on a spanning tree, and the two-disk protocol. The proof uses Haar averages and concentration estimates. A density argument then selects a genuinely multipartite entangled encoding that preserves the required bounds.

## Build

With Lean 4.35.0 and the pinned Mathlib revision:

```sh
lake exe cache get
lake build
```
