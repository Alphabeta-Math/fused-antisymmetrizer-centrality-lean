# Manuscript review: repair

Reviewed `/home/lazyinspirit/Projects/fused-antisymmetrizer-centrality-lean/english/fused-antisymmetrizer-centrality.tex` on 1 December 2026. I read the complete draft, `DIAGRAMS.md`, and the relevant supplied TeX source §§1.2, 3.1, 7. No project files were changed. Verdict: **repair**, confined to the typing and definition of two explanatory diagrams. The underlying algebraic proof is accepted: the norm calculation, collision cancellation, inverse replacement, scalar computation, and parameter scope are sound.

The repairs should retain the diagram language and the diagrammatic explanation. The regular-source-1 dot expansions are legitimate; there is no reason to replace or dilute them.

## What is already correct

1. Lines 170–183 correctly put each actual group-element dot on the regular induction strand `I^{W,1}`. Every supported group element is eligible. Finite sums with signs and averaging coefficients are legal finite scoped sums of maps with identical boundaries. The distinction between finite linear labels and embedding labels is respected.
2. Coupons are useful and appropriate here, including the antisymmetrizer coupon in the curl. Such a coupon denotes a separately defined bimodule map; it need not be an eligible termwise group-element dot. The source explicitly retains the separate whole-algebra centralizing-label curl formula in §3.1; `DIAGRAMS.md` also distinguishes this evaluator from the canonical termwise-dot grammar.
3. Reading bottom to top, preserving evaluated-map equality rather than shape equality, and retaining algebra inverse versus positive inverse lift are all correct. The final stacked maps live on the regular left `H_m` module with right scalar action and therefore have the correct common boundary.
4. Xiao's double-coset matrix and block-intersection formulas organize precisely the collision argument used here. The q-deformed claims are proved in the manuscript and need not be attributed to an existing Hecke diagram theorem.

## Required repair 1: make the curl's Hecke typing explicit

Affected text: lines 190–207 and 229–234, and the first curl figure. The text claims that the same diagrams are interpreted over parabolic Hecke subalgebras and calls one leg the dual-basis leg, but it does not yet define the actual Hecke cup as a bimodule map. Calling the regular `H_m`–`H_m` boundary an endomorphism only after centrality is established is a warning about a real missing definition in the diagram interpretation, even though the independent algebra proof remains sound.

Minimal exact repair: write `H=H_m`, `B=H_J`, and display the maps

```
η~ : H → H ⊗_B H,
η~(h) = Σ_{d∈D_J} h T_d ⊗ T_{d⁻¹},
C_a : H ⊗_B H → H ⊗_B H,
C_a(u⊗v) = ua⊗v,
μ : H ⊗_B H → H,
μ(u⊗v) = uv.
```

The insertion is balanced precisely because `a∈Z(B)`. Define `Ω=Σ_d T_d⊗T_{d⁻¹}`. The exact pair/fixed-coset proof already supplied in Lemma 3.1 works in `H⊗_B H` as well: for a pair use `Y=T_d⊗T_{d⁻¹}` and the identity `s(Y+sYs)=(Y+sYs)s`; for a fixed coset use `T_sT_d=T_dT_t` and balance `T_t` to the second factor. Hence `T_sΩ=ΩT_s`, so `η~` is an actual `H`–`H` bimodule map. Its other required linearity is immediate. Consequently

```
μ ∘ C_a ∘ η~ = R_Z
```

is the typed cup/insertion/cap composite shown in the figure. At q=1 these maps are exactly the finite reverse cup and multiplication cap of Xiao §1.2 and the centralizing-algebra curl of §3.1. At general q they are the explicitly constructed extension. The existing norm lemma may remain unchanged, with one sentence noting its tensor version also proves the cup equivariance. This adds no new mathematical hypothesis and no unexplained graphical slide.

Replace the provisional-endomorphism wording by this typed composite. Also qualify line 181 as “Each classical product…” to make the distinction from quantum operator coupons immediate. An `e`-coupon splits an idempotent on the regular `H_m`–`R` object; it is generally not an endomorphism of the regular `H_m`–`H_m` bimodule, since `e` need not be central. The text should name that boundary when discussing its splitting.

## Required repair 2: correct the Mackey picture's boundary and conjugator

Affected figure: lines 257–280. Its displayed equality is not an equality of maps with the same typed boundary. The left side is a single regular `H_m`–`R` strand. The right side displays outer regions `P` and `J`, with an intermediate region `K_α=P∩d_αJd_α⁻¹`. These are different source and target bimodules; declaring the coupon's numerical evaluation does not identify the boundaries.

The correct internal Mackey object for these outer regions is

```
F = D^{P,W}_{1} ⊗_{H_W} I^{W,J}_{1}
  ≅ ⊕_α I^{P,K_α}_{1} ⊗_{H_{K_α}} D^{K_α,J}_{d_α⁻¹}.
```

At q=1 this is precisely Xiao's finite-parabolic Mackey decomposition. The right-hand restriction embedding is `k↦d_α⁻¹ k d_α`, so its strand label is `overline{d_α⁻¹}`, not `overline{d_α}`. On the right-hand summand the left strand points **up** and the right strand **down**, because `K_α≤P` and `d_α⁻¹K_αd_α≤J`.

Attention to TikZ: the current left strand uses the `down` style, which itself reverses the arrow, on a top-to-bottom path. Its rendered arrow therefore points up already. The current right strand points up and must be changed. Check the rendered directions, rather than the style names alone.

Minimal repair preserving the strongest diagram use:

- Display this genuinely typed Mackey isomorphism (or its inclusion/projection identity `id_F=Σ_α ι_απ_α`) as its own two-strand diagram. Its left outer `P`, right outer `J`, intersection region, and conjugation label then have their intended meaning.
- In the compression equality, keep a single regular `H_m`–`R` strand on **every** side. Let its middle coupon be the **closed Mackey component** `C_e(ι_απ_α)`, not the bare `P`–`J` summand. Explicitly define its evaluation as

```
R_{e Z_α e},
Z_α = Σ_{d∈D_J ∩ P d_α J} T_d a T_{d⁻¹}.
```

The full equality is then `R_{eZe}=Σ_α R_{eZ_αe}=βR_X`, with exactly the same outer boundary throughout. A small inset inside the closure coupon may retain the two-strand intersection picture; the cup, insertion and cap maps above provide its outer closure. State that the closure of the Mackey block gives the displayed partial norm sum by its standard-basis representatives. The manuscript's subsequent length decomposition and compression proof establish that equality explicitly.

This is a local diagram repair. There is no need to remove the curl, finite dot sums, internal Mackey resolution, collision absorption, or final stacked-map identity.

## Other observations

- The representative and collision calculations correctly handle unordered block sizes. The use of a unit `Q_P` over a commutative ring is sufficient: in a collision case `q+q⁻¹=q⁻¹(1+q²)` is a unit. No field or ambient semisimplicity assumption is needed for the algebraic argument.
- Moving `a` through `T_j` in the extension from the minimal double-coset representative is valid because `a` is central in `H_J`; the second-factor action is not assumed scalar.
- The inverse-replacement proof correctly uses strict length reduction and minimality of the unique surviving double coset. It does not make an invalid equality of unsandwiched lifts.
- I found no additional mathematical counterexample or defect. The source's one-dimensional-ideal normalization slip is accurately described and does not affect this proof.

After the two local diagram repairs, I would accept the manuscript's English proof and its use of Xiao's string-diagram language. This review does not assert Lean compilation or that the pictured Hecke extension is already implemented in the existing group-diagram library.
