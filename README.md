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
  monotone_tails_v6/
    code/                  Python code that generates the figures
    figures/               the generated PNGs, cached data, parameters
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

To regenerate the PNGs:

```
cd figures/monotone_tails_v6/code
python3 -u plot_case_figures.py        # full run
python3 plot_case_figures.py --replot  # redraw from figures/case_figures.npz
```

See [figures/monotone_tails_v6/README.md](figures/monotone_tails_v6/README.md)
and `figures/PARAMETERS.md` there for settings.
