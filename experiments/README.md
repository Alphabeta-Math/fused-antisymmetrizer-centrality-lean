# Exact Hecke diagnostics

These programs use only Python's standard library. They implement the right
Hecke action on the induced trivial parabolic module, using exact fractions
or sparse Laurent polynomials. All quadratic, braid and distant-commutation
relations are checked on every basis vector when requested.

From this directory:

```bash
python3 hecke_search.py --k 3,3,2 --q 2 --verify --output rational-332.json
python3 hecke_symbolic.py 3,3,2 symbolic-332.json
python3 check_norm.py 3,3,2
```

The second command checks all 35 double-coset commutators over
`ℤ[q,q⁻¹]`. The third independently checks the compressed relative norm
against the fused antisymmetrizer with the exact scalar. The module uses
the unnormalized right parabolic projector during these calculations;
the nonzero scalar normalization cancels on the compared sides, as
explained in `evidence/exploration/counterexample-search-report.md`.

The retained original results are under `evidence/exploration/`.
These computations are consistency checks, not substitutes for the
general English proof or for Lean kernel verification.
