# Elementary matrix-trace route

This is proof-route guidance for native Step4, with no additional theorem credit. It uses the accepted generic matrix-algebra endpoints and the existing checked matrix helpers. It does not require adding an uncompiled Casimir module to the configured imports.

## Trace weights without a dimension denominator

Transfer τ along the given split algebra equivalence. In each nonempty matrix block choose an index o and put w=τ(E_oo). Trace symmetry gives τ(E_ij)=0 for i≠j from E_ii E_ij=E_ij and E_ij E_ii=0. It also gives τ(E_ii)=τ(E_jj) from E_ij E_ji=E_ii and the reversed product. Expansion in matrix units yields τ(M)=w trace(M). Expansion of a finite product into its single-block components gives the full trace formula.

If w=0, take the inverse image a of the corresponding single-block E_oo. The formula makes τ(ab)=0 for every b, while a≠0. This contradicts the given zero-radical hypothesis. Hence w is a unit and the Schur element is s=w⁻¹. No division by the block dimension is used, so this argument also works for the generic field endpoint in positive characteristic. The empty family of blocks is vacuous.

## Basis independence by two expansions

For trace-dual bases (x_i,y_i) and (u_j,v_j), the defining Kronecker equalities and expansion in the indicated bases give

    a = Σ_j τ(a v_j) u_j,
    a = Σ_i τ(x_i a) y_i.

These identities can be proved directly by applying the linear functional to a basis expansion. They then give

    Σ_i x_i b y_i
      = Σ_j u_j b (Σ_i τ(x_i v_j) y_i)
      = Σ_j u_j b v_j.

Only finite-sum rearrangement, scalar centrality and the two dual-basis identities are needed. This avoids constructing an extra perfect-pairing interface merely to prove basis independence.

## Evaluate in block matrix units

Transport the standard product matrix-unit basis through the split equivalence. Its τ-dual is s times the transposed unit in the same block. Units in different blocks have zero product. The checked local declarations FusedKernelExploration.matrixUnitCasimir and traceMatrixUnits supply the exact single-block computations; their source is docs/kernel-generation/lean-coverage/MatrixCasimir.lean. They compiled unchanged on4.36 and4.37 with standard-only axioms. Reuse their code or an appropriately configured checked import, recording the exact source connection; the current global imports do not automatically import that helper module.

The elementary basis-independence identity then evaluates an arbitrary trace-dual sum as s_λ trace(b_λ) times the identity in each block.

## Actual sign block

For later sign normalization, a useful concrete argument avoids assuming a sign-module classification. The antisymmetrizer is central in H_r. In a noncolumn shape, the row-superstandard vector has a same-row adjacent pair (the first row has length at least2), so some T_i acts by q on that vector. Antisymmetrizer absorption acts by −q⁻¹. Since q+q⁻¹≠0, the antisymmetrizer kills that nonzero vector. Irreducibility, or the scalar center of the full matrix block, makes it zero on that entire simple block.

For the column shape, the unique standard tableau has every adjacent pair in its column, so the antisymmetrizer acts by p=Σ_w q^(−2 length(w)). Its matrix block has dimension1. The canonical identity coefficient τ(a)=1 therefore gives p/s_sign=1, hence p=s_sign≠0. The generator formulas, row/column tableau witnesses, full split equivalence and antisymmetrizer eigenrelations all have exact checked suppliers. The uniqueness and the required intertwiners are local formal obligations; do not replace them with an assumed structural record.
