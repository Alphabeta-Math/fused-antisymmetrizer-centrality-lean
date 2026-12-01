# Checked local cut repair for both endpoints

Both complete scratch replacements compiled successfully with the original reviewed theorem statements unchanged. No main-project files or state were edited, no new plan ID was proposed, and neither replacement calls `ParabolicLengthAdditiveDecomposition`.

## What to adopt

Copy the small private `local_cut_fiber_eq_parabolic` helper from either repair source. It uses only the already compiled public `Supplementary.PermParabolic` and `TauCeti.GroupTheory.Perm.FiberSubgroup` APIs. Its steps match the coordinator's repair direction exactly:

1. Write `m=r+l` using `Nat.exists_eq_add_of_le`.
2. Identify the same-color adjacent set with `TauCeti.blockParabolicSet r l` using `TauCeti.mem_blockParabolicSet`.
3. Rewrite its standard parabolic using `TauCeti.permCoxeterSystem_parabolic_blockParabolicSet`.
4. Identify the fiber subgroup elementwise with `Equiv.Perm.mem_range_finSumPermHom_iff` and `TauCeti.mem_fiberSubgroup`.

This helper assumes only `r≤m`. Neither block must be nonempty; the standalone check includes `r=m`, so the complement-size-zero case is explicitly covered.

In `ParabolicCurlPoincareIndex.minimum_unique`, replace the old obtain/change pair with:

```lean
  have hrm : N + 1 ≤ m := calc
    N + 1 = ∑ _i : Fin (N + 1), 1 := by simp
    _ ≤ ∑ i : Fin (N + 1), k i := Finset.sum_le_sum fun i _ => hk i
    _ = m := rfl
  have hJ : J = cs.parabolic I := local_cut_fiber_eq_parabolic (N + 1) m hrm
```

In `ExactParabolicCompression`, replace its old obtain/change pair with:

```lean
  have hJ : Jgroup = cs.parabolic JIndices := local_cut_fiber_eq_parabolic r m hrm
```

Keep the existing `hIndices`, `hJ'`, and all subsequent proof code. Update the nearby obsolete comment referring to using a length-decomposition endpoint when adopting the local proof. No new import of that planned module is necessary.

## Retained successful checks

- `CutIdentification.lean` / `.olean` / `cut.log`: generic equality and explicit empty-complement specialization.
- `ParabolicCurlPoincareIndexRepair.lean` / `.olean` / `ParabolicCurlPoincareIndex-compile.log`: full first source with the helper and exact replacement above.
- `ExactParabolicCompressionRepair.lean` / `.olean` / `ExactParabolicCompression-compile.log`: full second source with the helper and exact replacement above.

All three Lean commands exited **0**, using the target project's native Lake environment, `lean -j1`, `/tmp` package root and the shared flock `/run/user/1000/leanworkflow-db657b240849bf78.compile.lock`. No upstream rebuild was invoked. Each exact printed theorem has only `propext`, `Classical.choice`, `Quot.sound`. The sole compiler diagnostic is the harmless deprecation of `Set.mem_setOf_eq` in favor of `Set.mem_ofPred_eq`.

These are supplementary successful connection checks. Native authors must adopt the local edits and use the engine's ordinary compilation, axiom and same-coordinator graph checks for proof credit.

## Hash bindings

Full hashes are in `hashes.json`; original inspected project sources are bound in `source-snapshots.json`.

| File | SHA-256 |
|---|---|
| `CutIdentification.lean` | `1f1ab34e32b6780ac645a084b30d0c4de67789d03318150a06edae71b3556d21` |
| `CutIdentification.olean` | `60ca96278c8b1d278d01801d312a37cbf4fd3dced53e2b3c2d9727ca487743f4` |
| `ParabolicCurlPoincareIndexRepair.lean` | `bfd3236f8b648173057d310e1ed3e990aeb9c5baa75bb731819f1e68560d1686` |
| `ParabolicCurlPoincareIndexRepair.olean` | `f05a2f6a0d3f84be23add8fdf0fcc46fbd556af7120b6c41dfa47faad85778eb` |
| `ExactParabolicCompressionRepair.lean` | `3257e28f7ceed340d79821c44dd070a8baa5de4fe3ab344ebdd7dce0b7f702fd` |
| `ExactParabolicCompressionRepair.olean` | `2da24b6738fa5387c2710729fd325a0ec2b0d897dfbce56c438bd0b0da60c120` |

Original inspected source hashes:

- `ParabolicCurlPoincareIndex`: `a318c13566243a3eef272f2275042fa8c44bc132431daecce5d3d5d0fdb6fdc3`.
- `ExactParabolicCompression`: `41c44bde06a3445dde741b4df6dafd876a596944f86f7fd37c1b3f4177ed777b`.
