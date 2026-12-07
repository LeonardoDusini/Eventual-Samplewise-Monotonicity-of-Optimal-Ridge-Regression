# Figure parameters

Exact settings behind every figure in this folder. All values are as they appear
in `../code/plot_case_figures.py` and `../code/case_palette.py`; nothing here is
rounded except where a column header says so.

## Global

| quantity | value |
|---|---|
| dimension `d` | 5 |
| noise variance `σ²` | 1 (fixed in every figure) |
| design | `x_i ~ N(0, Σ)` iid, `n` rows |
| response | `y = Xβ + ε`, `ε ~ N(0, σ²I)` |
| estimator | `β̂(λ) = (XᵀX + λG)⁻¹Xᵀy` |
| plotted risk | **excess** risk `r_n = E[(β̂−β)ᵀΣ(β̂−β)]`, so `r_n ≈ σ²d/n` |
| tuning domain | compactified `[0, ∞]`; `λ = ∞` is the zero estimator, risk `βᵀΣβ` |
| fixed `λ` (conjecture figures) | 0.01 |
| RNG seed | 2026, spawned per (case, n) so workers never share state |

Risk is computed **exactly conditional on the design** — the response noise and
the test point are integrated out in closed form — and only the expectation over
designs is estimated by averaging. That average is the sole source of the
`±1.96` SE ribbon around each curve.

## Covariances

| name | definition | `cond(Σ)` | `diag(Σ)` |
|---|---|---|---|
| `I` | identity | 1 | `(1,1,1,1,1)` |
| Toeplitz(.9) | `Σ_ij = 0.9^|i−j|` | 73.4 | `(1,1,1,1,1)` |
| ill-cond. | `diag(logspace(1 → 2500))` | 2500 | `(1, 7.071, 50, 353.55, 2500)` |
| het.-Toeplitz | `D^{1/2} · Toeplitz(.9) · D^{1/2}`, `D = diag(logspace(1 → 100))` | 965.4 | `(1, 3.162, 10, 31.62, 100)` |

### Toeplitz(.9)

Correlation decaying geometrically in the distance between coordinate indices.
"Toeplitz" means constant along each diagonal; statistically this is the AR(1)
correlation structure, i.e. the covariance of a stationary first-order
autoregressive process with `ρ = 0.9`. It is the draft's "strongly correlated
Toeplitz covariance" scenario of Section 8.

```
1.000  0.900  0.810  0.729  0.656
0.900  1.000  0.900  0.810  0.729
0.810  0.900  1.000  0.900  0.810
0.729  0.810  0.900  1.000  0.900
0.656  0.729  0.810  0.900  1.000
```

All variances equal 1, so this is a pure *correlation* matrix: every bit of the
anisotropy sits in the off-diagonals.

### het.-Toeplitz

The same correlation pattern with a variance gradient layered on — "het." is for
heteroscedastic. Coordinate variances span two orders of magnitude, `1 → 100`:

```
  1.00   1.60   2.56   4.10   6.56
  1.60   3.16   5.06   8.10  12.96
  2.56   5.06  10.00  16.00  25.61
  4.10   8.10  16.00  31.62  50.61
  6.56  12.96  25.61  50.61 100.00
```

Its implied correlation matrix `D^{-1/2} Σ D^{-1/2}` is *exactly* Toeplitz(.9);
the two cases differ only in the coordinate scales.

**Why this case exists.** `diag(Toeplitz(.9)) = I` exactly, because all variances
are 1. That collapses two things worth keeping apart: the population-diagonal
penalty geometry `G = diag(Σ)` degenerates to ordinary ridge, and the limiting
dropout geometry `diag(Σ)` degenerates to isotropic. Under Toeplitz alone there
is therefore no case in which `Σ`, `diag(Σ)` and `I` are three genuinely
different matrices. het.-Toeplitz is the minimal repair: it keeps the correlation
structure while making `diag(Σ) ≠ I` and `diag(Σ) ≠ Σ`. It is consequently the
case where dropout is most distinctive — its geometry limit `diag(Σ) = D` is a
nontrivial diagonal, giving `λ_drop = 1.046` instead of the `5` that follows
whenever `diag(Σ) = I`.

*Naming.* "Toeplitz(.9)" is standard in this literature; "het.-Toeplitz" is a
label local to these figures. For the paper, "correlated heteroscedastic" or
"scaled AR(1)" would read better.

## Penalty geometries

| name | `diag(G)` | `cond(G)` |
|---|---|---|
| `I` | `(1,1,1,1,1)` | 1 |
| spike | `(1000, 1, 1, 1, 1)` | 1000 |
| graded | `(1, 5.623, 31.62, 177.83, 1000)` = `logspace(1 → 1000)` | 1000 |

Note the whitened geometry `Q = Σ^{-1/2} G Σ^{-1/2}` is a **full** matrix whenever
`Σ` is not diagonal, even though every `G` here is diagonal. Rescaling `G` only
reparametrizes `λ`, so only the shape of `G` matters.

## Signals

Both unit Euclidean norm: `1/√d = (0.4472,…,0.4472)` and `e₁ = (1,0,0,0,0)`.
Because the risk is measured in the `Σ` metric, the signal *power* `βᵀΣβ` varies
across cases and is listed per case below — it is also the `λ = ∞` endpoint risk.

## Case sets and their colours

A case is identified by the triple (`Σ`, geometry, `β`), and that identity fixes
its **colour** in every figure it appears in — see `../code/case_palette.py`.
Ten distinct identities appear across the three figure families; four of them
appear in two families each, and carry the same colour into both.

Derived constants: `A_G = ‖Qθ‖²`, `B_G = tr(Q)`, `θ = Σ^{1/2}β`;
`λ_∞ = σ²B_G/A_G` (eq. 4.2); second-order constant `c = σ²d(d+1) − σ⁴B_G²/A_G`
from `r_n = σ²d/n + c/n² + o(n⁻²)` (eq. 4.3).

### Oracle ridge and GCV — `ridge_*.png`, `gcv_risk.png`

`β = 1/√d` unless the row says otherwise.

| # | colour | `Σ` | `G` | `β` | `A_G` | `B_G` | `λ_∞` | `c` | `βᵀΣβ` |
|---|---|---|---|---|---|---|---|---|---|
| 1 | `#2a78d6` blue | `I` | `I` | `1/√d` | 1.0000 | 5.000 | 5.00000 | 5.00 | 1.00 |
| 2 | `#c2185b` rose | `I` | spike | `1/√d` | 200000.8 | 1004.000 | 0.00502 | 24.96 | 1.00 |
| 3 | `#e87ba4` magenta | Toeplitz(.9) | `I` | `e₁` | 5.2632 | 39.105 | 7.43000 | −260.55 | 1.00 |
| 4 | `#5aa02c` lime | ill-cond. | `I` | `e₁` | 1.0000 | 1.165 | 1.16465 | 28.64 | 1.00 |
| 5 | `#4a3aa7` violet | het.-Toeplitz | graded | `1/√d` | 5985.4496 | 158.531 | 0.02649 | 25.80 | 82.43 |

Case 4 uses `e₁` — the lowest-variance direction — deliberately: for any
**diagonal** `Σ` with `β ∝ 1` one has `A_G = B_G/d` identically, hence
`λ_∞ = σ²d = 5` *regardless of* `Σ`, and the case would have sat exactly on top
of case 1 in the penalty figure.

### Optimal dropout — `dropout_*.png`

Dropout has no `G` column: averaging the masked loss gives the penalty
`ρ·diag(XᵀX)` with `ρ = (1−γ)/γ`, a geometry determined by the data. Its limit is
`diag(Σ)`, so the relevant constants use `A_drop = βᵀD_Σ Σ⁻¹D_Σ β`,
`B_drop = tr(Σ⁻¹D_Σ)` and `λ_drop = σ²B_drop/A_drop` (eq. 6.14), with
`c = σ²κ_z − σ⁴B_drop²/A_drop` and `κ_z = d(d+1) = 30` for Gaussian design.

| # | colour | `Σ` | `β` | `A_drop` | `B_drop` | `λ_drop` | `c` | `βᵀΣβ` |
|---|---|---|---|---|---|---|---|---|
| 1 | `#2a78d6` blue | `I` | `1/√d` | 1.0000 | 5.000 | 5.00000 | 5.00 | 1.00 |
| 2 | `#eda100` yellow | Toeplitz(.9) | `1/√d` | 0.2421 | 39.105 | 161.52174 | −777.61 | 4.26 |
| 3 | `#b5561b` rust | ill-cond. | `1/√d` | 0.2329 | 1.165 | 0.00859 | 29.96 | 582.32 |
| 4 | `#4a3aa7` violet | het.-Toeplitz | `1/√d` | 0.3738 | 9.582 | 1.04626 | 24.77 | 82.43 |
| 5 | `#e87ba4` magenta | Toeplitz(.9) | `e₁` | 5.2632 | 39.105 | 7.43000 | −7.15 | 1.00 |

Cases 1, 4 and 5 are the same three problems as ridge cases 1, 5 and 3 and share
their colours; only the estimator differs between the two figure families.

For `Σ = I` the dropout risk depends on `β` **only through `‖β‖`** (the law of `A`
is invariant under signed permutations and `diag(A)` transforms the same way, so
`E[diag(A)M⁻²diag(A)] ∝ I`). Varying the direction is therefore only meaningful
once `Σ ≠ I`, which is why case 5 pairs `e₁` with Toeplitz rather than with `I`.

### Reduced conjecture — `conjecture_*.png`

Kept at `Σ = I` — Nakkiran et al.'s reduction is stated for `X` with iid `N(0,1)`
rows — so here `Q = G` and these are the cases of the earlier figures.

| # | colour | `Q` | `β` | `A_G` | `B_G` | `λ_∞` | `c` |
|---|---|---|---|---|---|---|---|
| 1 | `#8e44ad` purple | spike | `e₁` | 1000000.0 | 1004.000 | 0.00100 | 28.99 |
| 2 | `#c2185b` rose | spike | `1/√d` | 200000.8 | 1004.000 | 0.00502 | 24.96 |
| 3 | `#00a3c4` cyan | graded | `1/√d` | 206531.1 | 1216.074 | 0.00589 | 22.84 |
| 4 | `#eb6834` orange | `I` | `e₁` | 1.0000 | 5.000 | 5.00000 | 5.00 |

Case 1 is the reported counterexample; case 4 is the control where both
conditions of the reduction are proved. Case 2 is ridge case 2 and shares its
colour.

### Palette gates

Each figure's colour set is checked against the computable accessibility gates
on the **all-pairs** list by `../code/validate_palette.py`, which recomputes this
table from the registry (OKLab `ΔE × 100`; CVD is the worse of
simulated protanopia and deuteranopia at severity 1.0, Machado–Oliveira–
Fernandes 2009):

| figure set | CVD `ΔE`, target ≥ 8 | normal vision `ΔE`, floor 15 | lightness band | chroma floor |
|---|---|---|---|---|
| `ridge_*`, `gcv_risk` | 11.9 | 16.3 | pass | pass |
| `dropout_*` | 13.0 | 16.3 | pass | pass |
| `conjecture_*` | 13.7 | 16.3 | pass | pass |

Three hues sit below `3:1` contrast on a white surface, so the relief rule
applies. Identity is never colour-alone: every figure carries a visible labelled
key in a strip under its axes, and `legend.png` collects all of them.
(`validate_palette.py` still reports a marker column, which v3 used as a second
channel; v4 has no markers and relies on the per-figure key instead.)

## What each figure plots

| figure | y axis | cases | `n` grid | designs per point | benchmark |
|---|---|---|---|---|---|
| `ridge_risk.png` | `r_n` | ridge 1–5 | `N_RISK` | 300 000 | `σ²d/n` |
| `ridge_gap.png` | `r_n − r_{n+1}` | ridge 1–5 | `N_GAP` | 500 000 paired (+2×150 000 to locate the penalties) | `σ²d/n²` |
| `ridge_lambda.png` | `λ*_n` | ridge 1–5 | `N_RISK` | 300 000 | `λ_∞`, per case in its own colour |
| `dropout_risk.png` | `r_n` | dropout 1–5 | `N_RISK_DROP` | 300 000 | `σ²d/n` |
| `dropout_gap.png` | `r_n − r_{n+1}` | dropout 1–5 | `N_GAP` | 500 000 paired (+2×150 000) | `σ²d/n²` |
| `dropout_lambda.png` | `n(1−γ*_n)/γ*_n` | dropout 1–5 | `N_RISK_DROP`, from `n = 2` | 300 000 | `λ_drop`, per case |
| `gcv_risk.png` | `r_n`, GCV filled/solid and its oracle open/dotted | ridge 1–5 | `N_RISK`, from `n = d+4` | 300 000 | `σ²d/n` |
| `conjecture_fixed_lambda.png` | `Δ_G`, `Δ_H`, `E` stacked, at `λ = 0.01` | conj 1–4 | `N_CONJ` | 600 000 paired | zero line |
| `conjecture_optimal_lambda.png` | same, at `λ = λ*_n` | conj 1–4 | `N_CONJ` | 600 000 paired | zero line |

**The benchmark exponent goes with the quantity, not the method.** All three risk
figures use `σ²d/n` (eq. 4.3) and both decrement figures use `σ²d/n²`
(eq. 4.4) — ridge and dropout alike — because
`σ²d/n − σ²d/(n+1) = σ²d/(n(n+1)) ~ σ²d/n²`. Differencing the risk at adjacent
sample sizes costs exactly one power of `n`.

### `n` grids

Every integer up to 15, then log-spaced.

| grid | points | range | log density past 15 | used by |
|---|---|---|---|---|
| `N_RISK` | 69 | `1 … 1000` | 30 / decade | `ridge_*`, `gcv_risk` |
| `N_RISK_DROP` | 111 | `1 … 1 000 000` | 20 / decade | `dropout_risk`, `dropout_lambda` |
| `N_GAP` | 73 | `2 … 3000` | 26 / decade | `*_gap` |
| `N_CONJ` | 48 | `1 … 200` | 30 / decade | `conjecture_*` |

**Why dropout runs three decades further.** Its penalty and risk converge far
more slowly than ridge's. At `n = 1000` the Toeplitz case still sits at 29 % of
`λ_drop` and 72 % of `σ²d/n`, so a figure stopping there shows the curves
heading somewhere without arriving. Design cost per draw is independent of `n`
(exact Wishart via Bartlett), so the extra decades cost only the extra grid
points. All five cases are within 1 % of both limits by `n = 10⁶`.

The risk and decrement figures use logarithmic axes on both `n` and `y`; the
conjecture panels use a symmetric-log `y` (those quantities change sign and span
more than ten decades) with sparse ticks.

**Each figure carries its own key under the axes, plus a minimal title.** Inside
the axes the only legend handle is the dashed asymptotic limit — `σ²d/n`,
`σ²d/n²`, `λ_∞` or `λ_drop` — kept there because it is what a reader checks
against while looking at the curves. The case series are drawn unlabelled and
collected into the strip below. The conjecture panels have no in-axes legend at
all: their benchmark is the zero line, which the symmetric-log axis already
ticks.

Titles name the subject and nothing more: "Oracle generalized ridge", "Optimal
dropout", "GCV (solid) against its oracle (dotted)", and for the conjecture
pair "Reduced Conjecture 2, `λ = 0.01`" / "`λ = λ*_n`", which is the only thing
distinguishing those two figures.

## The compactified tuning domain, and what it puts on the axis edges

`λ = ∞` is an admissible tuning choice: it is the zero estimator `β̂ = 0`, whose
excess risk is `βᵀΣβ` at every `n`. `optimize_lambda` compares the best finite-`λ`
risk against it and returns `λ* = ∞` whenever nothing finite does better. Two
consequences are visible in the figures, both drawn as a dotted line riding the
axis edge the value left through rather than silently dropped:

| where | what | which cases |
|---|---|---|
| `∞` row, `ridge_lambda.png` | `λ*_n = ∞` | ill-cond. `β = e₁` (lime), `n ≤ 10` |
| `0` row, `ridge_gap.png` | `r_n − r_{n+1} = 0` exactly | ill-cond. `β = e₁` (lime), `n ≤ 9` |

The endpoint gets a real, labelled tick one decade beyond the finite data, with
break marks on the `y` spine. The curve that reaches it is therefore *one
continuous curve* — flat at `∞` (or at `0`) and then moving onto its finite
trend. v3 instead drew these as a dotted line riding the axis edge, which read
as a separate branch at an arbitrary level; in `ridge_lambda.png` it looked as
though the ill-conditioned case had a second asymptote before `n = 11`, which it
does not.

`dropout_lambda.png` starts at `n = 2`. At `n = 1` the penalty is not
informative — a single design row makes the geometry `diag(XᵀX)` rank one — and
one case lands five decades above every other value there.

`summarize_case_figures.py` reports the same facts as numbers, and judges
"`r_n` strictly decreasing" only over the range where the oracle sits at a
finite penalty — while it sits at `λ = ∞` the risk is the constant `βᵀΣβ` by
construction, so it is flat there, correctly and not as a failure.

The decrement is *exactly* zero, not small and noisy: `paired_gap` substitutes
the deterministic constant `βᵀΣβ` for the risk whenever `λ` is not finite, so
when both `n` and `n+1` are tuned to `λ = ∞` the difference is identically zero
in every replicate. It is never negative. A negative decrement would contradict
Theorem 4.4 and is not hidden at the edge: `plot_case_figures.py` prints a
`WARNING` and marks it with a red `×`. No case here triggers it.

### The ill-conditioned case: why it sits at `λ = ∞` for `n ≤ 10`

`../code/check_illcond.py` validates this case against references the pipeline
does not use — a brute-force simulation that forms `β̂ = (XᵀX + λG)⁻¹Xᵀy`
explicitly and shares no code with the whitened formula, the exact OLS identity
`σ²d/(n−d−1)`, and the `λ = ∞` endpoint. Its output is in `ILLCOND_CHECK.md`.


`Σ = diag(1, 7.071, 50, 353.55, 2500)` with `β = e₁` puts the whole signal in the
**lowest**-variance direction while the risk is measured in the `Σ` metric. The
variance the estimator must pay for carries `tr(Σ) = 2911.6`; the entire signal
is worth `βᵀΣβ = 1`. The infimum of the risk over the finite-`λ` path therefore
stays above 1 and only approaches it from above as `λ → ∞`:

| `n` | 3 | 5 | 7 | 9 | **10** | **11** | 13 | 15 |
|---|---|---|---|---|---|---|---|---|
| best finite-`λ` risk | 1.00003 | 1.00005 | 1.00007 | 1.00009 | **1.00010** | **0.8958** | 0.6679 | 0.5295 |
| zero estimator | 1 | 1 | 1 | 1 | **1** | **1** | 1 | 1 |

The crossover is at `n = 11`, which is where the lime curve begins in
`ridge_lambda.png`.

Worth noting where that number comes from. The OLS end of the path has excess
risk exactly `σ²d/(n−d−1)`, which falls to `βᵀΣβ = 1` at

```
n = d + 1 + σ²d/(βᵀΣβ) = 5 + 1 + 5 = 11,
```

and the check confirms the simulated OLS risk at `n = 11` is `0.9999 ± 0.0015`.
So for this case the first sample size at which *some* penalty beats the zero
estimator is the same one at which the *unpenalised* estimator does. That is an
observation about this case, not a theorem — nothing forces the interior optimum
and the `λ → 0` endpoint to cross the threshold together — but it lands exactly,
and it is the cleanest way to see why the onset is at 11 and not somewhere else.

### A real discontinuity, not an artefact

In `ridge_lambda.png` the rose curve (`Σ = I`, `G` spike) drops by three decades
between two adjacent sample sizes near `n ≈ 15`. That one is genuine: the risk
as a function of `λ` is bimodal for this geometry, and the global minimiser
switches branches at a single `n`, landing on `λ_∞ = 0.00502` and staying there.
v3 draws it as the vertical segment it is.

## Reduced-conjecture quantities

Repo convention, matching `test_conjecture2_pytorch_v8.py`, with `A = XᵀX`,
`M = A + λQ`:

```
G_n^λ = λ² E[M⁻²]                 (d×d)      H_n^λ = E[tr(A M⁻²)]   (scalar)
Δ_G   = βᵀ(G_n − G_{n+1})β                   Δ_H   = H_n − H_{n+1}
E     = Δ_G − Δ_H · (βᵀ dG_n/dλ β)/(dH_n/dλ)
```

Condition 1 of the reduction is `G_n ⪰ G_{n+1}`, Condition 2 is `E ⪰ 0`. `G_n^λ`
is **not** sandwiched by `Q`, so `Δ_G` tests Condition 1 in the direction `β`
rather than the risk-relevant `Qβ`; for diagonal `Q` with `β = e₁` the two agree
up to the positive factor `Q₁₁²`. The `λ`-derivatives are taken at sample size
`n`, and `E`'s standard error comes from the delta method on the four correlated
sample means.

## Numerical settings

| setting | value |
|---|---|
| oracle penalty search | 97-point log grid, then a bounded scalar refinement, plus the `λ = ∞` endpoint. The bracket is on the **raw** penalty: `λ ∈ [10⁻⁶, 10⁶]` for ridge, `n·ρ ∈ [10⁻⁶, 10⁶]` for dropout |
| GCV candidates | `{0} ∪ 201 log-spaced points over [10⁻⁵, 10⁵] ∪ {∞}`, smallest global minimizer |
| GCV lower `n` cutoff | `n ≥ d+4 = 9` — the risk has an infinite mean for `n ≤ d+1` and infinite variance for `n ≤ d+3`, so earlier points would have no valid error bar |
| design sampling | exact Wishart via Bartlett (`W ~ Wishart_d(n, I)`), cost independent of `n` |
| GCV auxiliaries | exact conditional laws `θ̃ ~ N(θ, σ²W⁻¹)` and `A_n ~ σ²χ²_{n−d}`, independent |
| adjacent pairing | `W_{n+1} = W_n + zzᵀ` on the same draw, ≈8× SE reduction |
| penalty/decrement independence | the two penalties entering a decrement come from draws disjoint from the decrement itself, so selection does not bias it |
| dropout bracket scaling | `ρ*_n → λ_drop/n`, so a bracket fixed on `ρ` clamps the optimum at large `n`. For the ill-conditioned case `λ_drop = 0.00859`, so `ρ*` falls below `10⁻⁶` at `n > 8586` and the reported `n·ρ*` then grows linearly in `n` — a grid artefact. Fixed in v4; v1–v3 stopped at `n = 1000` and are unaffected |
| BLAS threads | pinned to 1 per worker (arrays are `(batch, 5, 5)`; 14 workers each spawning threads oversubscribes the machine) |

## Drawing settings

| setting | value |
|---|---|
| case series | 1.9 pt continuous line, no markers, colour from the case key |
| uncertainty | `fill_between` at `±1.96` SE, 20 % alpha, one z-order below the line |
| oracle counterpart (`gcv_risk.png`) | 1.7 pt dotted, same colour as its GCV curve |
| benchmark | 0.9 pt dashed `#52514e`; the only labelled handle inside the axes |
| per-case limit (`*_lambda.png`) | 0.9 pt dashed in the case colour at 55 % alpha |
| compactified endpoint row | 1 decade beyond the finite data, 0.45 decade of room outside it, labelled `∞` or `0`, with break marks on the `y` spine |
| grid | major `#c9c8c4` at 60 % alpha, minor at 20 %, both below the data; minor suppressed on a figure with an endpoint row |
| in-figure legend | benchmark entry only, frameless, 8 pt |
| per-figure key | `fig.legend` strip under the axes, 3 columns (2 for the conjecture panels), 8.5 pt, thin `#c9c8c4` frame |
| title | one line, 10 pt, naming the subject |
| standalone key | `legend.png`, three columns plus the line conventions |
| output | 200 dpi PNG, tight bounding box, white surface |

Series are split into maximal contiguous runs of drawable points before
plotting, so a hole in a series is a hole and not a straight segment across it.
That is the fix for the v1 artefact in which the ill-conditioned curve appeared
to dive off the bottom of `ridge_gap.png` at `n = 11`.

## Relation to the other generations

| folder | what it is |
|---|---|
| `../../monotone_tails_v1/general_sigma/` | the baseline v3 started from |
| `../../monotone_tails_v1/sigma_identity/` | the older `Σ = I` set, not carried forward |
| `../../monotone_tails_v2/figures/` | the marker-free variant: continuous lines, SE ribbons, full key |

`monotone_lib.py`, `test_monotone_lib.py` and `certificate_onset.py` are
byte-identical across all three folders — nothing about the estimators or the
Monte Carlo changed, only the `n` grids and the drawing.

## Workers

`NPROC = 12` at the top of `../code/plot_case_figures.py`, capped by
`cpu_count()`. v1 used 14. BLAS threads stay pinned to 1 per worker.
