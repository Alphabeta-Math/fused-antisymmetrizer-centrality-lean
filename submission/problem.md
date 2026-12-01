# Centrality subquestion: Crampé–Poulain d’Andecy Conjecture 9.3

Source: N. Crampé and L. Poulain d’Andecy, *Fused braids and centralisers of
tensor representations of U_q(gl_N)*, arXiv:2001.11372v1, §9,
Conjecture 9.3 (PDF page 42), with equations (39)–(40) and Proposition 9.4.

Let r = N + 1 ≥ 2 and let k₁,…,kᵣ be positive integers with sum m. In the
type-A Hecke algebra Hₘ(R,q), use generators satisfying
(Tᵢ−q)(Tᵢ+q⁻¹)=0, the braid relations and distant commutation. Assume R is a
commutative unital ring, q is a unit and

    Q_P = ∏ᵢ ∏_{j=1}^{kᵢ} [j]_{q²}

is a unit, where [j]_{q²}=∑_{h=0}^{j−1}q^{2h}. Let P be the subgroup
preserving the consecutive blocks of sizes kᵢ. Put

    e = Q_P⁻¹ ∑_{p∈P} q^{ℓ(p)} T_p,
    a = ∑_{w∈S_r} (−q⁻¹)^{ℓ(w)} T_w.

The subgroup S_r acts on the first r positions. Let γ send those positions,
in order, to the first position of each block, and send the remaining
positions increasingly to their complement. Write Γ=T_γ for its positive
reduced lift. Prove that

    X = e Γ a Γ⁻¹ e

commutes with every element of the corner e Hₘ(R,q) e. The inverse in this
formula is the algebra inverse of Γ, not the positive reversed lift.

The original complex-parameter conjecture is included. The ring formulation
also permits nonsemisimple ambient Hecke algebras whenever Q_P is invertible.

## Scope of a proposed site record

The catalogue entry `arxiv-2001.11372` currently repeats the abstract’s
kernel-generation question (Conjecture 9.2). Its live record has no Lean
statement and no solution as of the saved status check. This centrality
subquestion needs an explicit source-scoped statement/identifier. A proof
of centrality alone must not mark the broader entry solved.

## Resolution route

Xiao’s parabolic Mackey resolution separates the induction/restriction curl
into intersection-count matrices. A central Hecke relative norm evaluates
the curl. Sign–trivial incompatibility kills every component with a
collision. The unique transversal component gives

    e Z e = (∏ᵢ [kᵢ]_{q²}) X.

The scalar is a unit. A separate length argument verifies replacement of
the algebra inverse after sandwiching. Thus centrality of Z proves the
stated centrality of X. The complete argument and typed string diagrams
are in the English manuscript.

Native Steps 2–4, the standalone aggregate build, all 33 exact endpoint checks
and both closed candidate compilations are complete. See the native state and
verification receipts. This preparation does not claim site acceptance.
