# Eventual Samplewise Monotonicity of Optimal Ridge Regression

Supplementary material for the paper *Eventual Samplewise Monotonicity of Optimal Ridge Regression*.

## Contents

```
lean/                      Lean 4 / Mathlib formalization of the appendix
  RidgeMonotonicity/       proofs (Appendices A, B, C, E)
  blueprint/src/           leanblueprint LaTeX sources
  blueprint/web/           rendered blueprint (open index.html)
  blueprint/dep_graph.*    dependency graph (pdf / png / svg)
figures/
  paper/                   PGFPlots sources for the paper's figures
    data/                  the CSV tables they plot, with manifests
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

The `.tex` files in `figures/paper/` use paths of the form `figures/data/...`.
To compile them, place the folder in the paper project as `figures/` and
`\input{figures/<name>}` it.
