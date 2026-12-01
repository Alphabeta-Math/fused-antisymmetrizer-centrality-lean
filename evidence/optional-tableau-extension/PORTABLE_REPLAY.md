# Optional helper replay

The original receipt/log preserve the actual successful scratch compilation.
The source is retained at docs/kernel-generation/lean-coverage/PrefixReadingExtension.lean.
From formalization-kernel, its standalone audit can be repeated with:

```bash
lake env lean -j1 -R ../docs/kernel-generation/lean-coverage ../docs/kernel-generation/lean-coverage/PrefixReadingExtension.lean
```

During a live workflow use the shared compiler-slot wrapper, as recorded in the
original receipt. The binary and source hashes are in retention.json. Only the
three permitted standard axioms occur. This helper has no separate native credit;
any use in the final theorem must pass the normal compiler and graph checks.
