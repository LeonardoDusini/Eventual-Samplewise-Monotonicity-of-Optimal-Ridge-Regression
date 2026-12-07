# Eventual Samplewise Monotonicity of Optimal Ridge Regression

Supplementary material for the paper *Eventual Samplewise Monotonicity of Optimal Ridge Regression*.

## Contents

```
lean/                      Lean 4 / Mathlib formalization of the appendix
  RidgeMonotonicity/       proofs (Appendices A, B, C, E)
  blueprint/src/           leanblueprint LaTeX sources
  blueprint/web/           rendered blueprint (open index.html)
  blueprint/dep_graph.*    dependency graph (pdf / png / svg)
figures/                   the five figures of the paper (PNG, 300 dpi, and vector PDF)
```

## Lean

```
cd lean
lake exe cache get   # prebuilt Mathlib
lake build
```

Toolchain: `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`. The development has
no `sorry` and no `axiom`. See [lean/README.md](lean/README.md) for the
paper-to-Lean correspondence.

## Figures

| File | Paper |
|---|---|
| `fig1_ordinary_ridge` | Figure 1: three laws for optimally regularized ordinary ridge |
| `fig2_generalized_ridge` | Figure 2: fixed penalty geometries in the same anisotropic model |
| `fig3_dropout` | Figure 3: optimized feature dropout with empirical penalty geometry |
| `fig4_asymptotic_convergence` | Figure 4: tuning and the gain from one more observation |
| `fig5_conjecture2_certificate` | Figure 5: an analytically certified failure of the matrix condition |
