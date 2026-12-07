# Monotone-tail figures — v4

Monte Carlo figures for the optimally tuned ridge learning curve and for
Nakkiran et al.'s reduced Conjecture 2.

v4 is v3 with the markers dropped for continuous lines, a per-figure key under
each plot, longer dropout axes, minimal titles — and **one substantive fix to
the estimator code**, described under *The dropout penalty bracket* below. That
fix changes numbers, not only drawing: `monotone_lib.py` is no longer
byte-identical to v1's. `test_monotone_lib.py` and `certificate_onset.py` still
are.

---

## Start here: `figures/legend.png`

**Every figure now carries its own key, as a strip under the axes**, and a
minimal title naming its subject. Inside the axes the only legend entry is the
**benchmark** — the asymptotic limit the curves are read against (`σ²d/n`,
`σ²d/n²`, `λ_∞`, `λ_drop`) — kept there because that is the one thing a reader
checks while looking at the curves rather than afterwards.

`figures/legend.png` remains the overall key: it is the only place the three
figure families appear side by side, and the only place the line conventions and
the compactified-axis rows are spelled out.

That key is three short columns — one per figure family — plus two lines of
conventions. It is about a third the height of v2's. Everything it drops is in
[`figures/PARAMETERS.md`](figures/PARAMETERS.md).

A colour **and a marker** together identify a case, and they mean the same case
in every figure. Blue circles are `Σ = I, β = 1/√d` in `ridge_risk.png` and in
`dropout_risk.png`; pink triangles are `Σ` Toeplitz(.9) with `β = e₁` in both.
The key repeating entries across its first two columns is that fact made visible.

---

## What changed from v3

| | v3 | v4 |
|---|---|---|
| marks | 2.6 pt markers on every grid point, with `±1.96` SE error bars | continuous lines, no markers, with a `±1.96` SE ribbon |
| per-figure key | none — cases only in `legend.png` | a strip under each plot's axes |
| title | none | a minimal one naming the subject |
| dropout `n` range | `1 … 1000` | `1 … 10⁶`, where its curves actually converge |
| compactified endpoints | a dotted line riding the axis edge | a labelled `∞` / `0` row beyond a marked break in the scale |
| dropout penalty search | fixed bracket on `ρ` | bracket scaled by `n` — **a bug fix, see below** |

Unchanged from v3: the case set, the colour registry, the `n` grids for ridge /
GCV / decrement / conjecture, 12 workers, and the contiguous-run splitting that
stops matplotlib bridging a hole in a series.

### The dropout penalty bracket — a real bug, exposed by the longer axis

Extending dropout to `n = 10⁶` (item 3 above) turned up a genuine error in the
penalty search, not just a plotting issue.

Dropout is tuned through `ρ = (1−γ)/γ`, and `ρ*ₙ → λ_drop/n`: the tuning
parameter itself **shrinks with `n`**. But `optimize_lambda` searched a bracket
fixed at `[10⁻⁶, 10⁶]` regardless of `n`. For the ill-conditioned case
`λ_drop = 0.00859`, so `ρ*` falls below `10⁻⁶` once `n > 8586` and the search
silently returned the floor. The plotted `n·ρ*` then grew **linearly in `n`** —
an artefact of the grid, not a property of the estimator:

| `n` | 10³ | 10⁴ | 10⁵ | 10⁶ |
|---|---|---|---|---|
| `n·ρ*/λ_drop`, before | 1.0019 | 1.1646 | 11.6465 | 116.465 |
| `n·ρ*/λ_drop`, after | 1.0019 | 1.0001 | 1.0001 | 1.0000 |

The fix: bracket the **raw penalty** `n·ρ` over `[10⁻⁶, 10⁶]`, which is exactly
what ridge already does for `λ`. Both methods now search the quantity with an
`O(1)` limit, at the same resolution.

v1–v3 stopped at `n = 1000`, where `ρ* = 8.6 × 10⁻⁶` — above the floor, so their
figures are unaffected, but only by a factor of 8.6. This is the one change in
v4 that moves numbers rather than pixels, and it is why `monotone_lib.py` is no
longer byte-identical to v1's.

### The palette

Colours were chosen by search to maximise the worst within-figure pair
separation, then checked against the computable accessibility gates. On the
all-pairs list, every figure's colour set clears both:

| figure set | CVD ΔE (target ≥ 8) | normal-vision ΔE (floor 15) |
|---|---|---|
| `ridge_*`, `gcv_risk` | 11.9 | 16.3 |
| `dropout_*` | 13.0 | 16.3 |
| `conjecture_*` | 13.7 | 16.3 |

(OKLab ΔE × 100; CVD is the worse of simulated protanopia and deuteranopia.)
Three hues sit below 3:1 contrast on white, so identity is never colour-alone —
in v3 the second channel was a per-case marker; with the markers gone it is the
labelled key under every plot. `python3 code/validate_palette.py` recomputes
this table from the registry, so the numbers are checkable rather than asserted.
The marker column it reports is now used only by `legend.png`'s ancestors and
is kept for reference.

---

## Reading the figures

### The benchmark exponent goes with the quantity, not the method

| figure | plots | benchmark |
|---|---|---|
| `ridge_risk.png`, `dropout_risk.png`, `gcv_risk.png` | `rₙ` | `σ²d/n` (eq. 4.3) |
| `ridge_gap.png`, `dropout_gap.png` | `rₙ − rₙ₊₁` | `σ²d/n²` (eq. 4.4) |

Both decrement figures use `n⁻²` — ridge and dropout alike — because
differencing the risk at adjacent sample sizes costs exactly one power of `n`:

```
σ²d/n − σ²d/(n+1) = σ²d / (n(n+1)) ~ σ²d/n².
```

### The compactified endpoints get a labelled row

The tuning domain is **compactified**: `λ = ∞` is admissible and denotes the zero
estimator `β̂ = 0`, whose excess risk is `βᵀΣβ` at every `n`. The oracle may
select it, and on the ill-conditioned problem at small `n` it does. Neither
`λ = ∞` nor the decrement it produces fits on a log axis.

v3 drew them as a dotted line riding the axis edge. That read as a *second
curve* sitting at some arbitrary finite level — in `ridge_lambda.png` it looked
as though the ill-conditioned case had one asymptote before `n = 11` and another
after, which is not what is happening. v4 gives each endpoint a real, labelled
position beyond a marked break in the scale:

- **`∞` at the top of a `λ` axis** — the ill-conditioned curve is now one
  continuous line, flat at `∞` through `n ≤ 10` and dropping to its single
  asymptote `λ_∞ = 1.16465` at `n = 11`;
- **`0` at the bottom of a decrement axis** — likewise continuous, flat at `0`
  through `n ≤ 9` and then rising onto the `σ²d/n²` trend.

Break marks on the `y` spine are the conventional signal that the scale jumps
there. Minor gridlines are suppressed on those two figures, since a log minor
locator has nothing sensible to say across the break.

`dropout_lambda.png` starts at `n = 2`: at `n = 1` a single design row gives a
rank-one geometry `diag(XᵀX)`, and one case lands five decades above every other
value, which would flatten the figure. `ridge_lambda.png` keeps its `n = 1`.

A genuinely negative decrement would violate Theorem 4.4. It is not hidden at
the edge: `plot_case_figures.py` prints a `WARNING` and marks it with a red `×`.
No case in this folder triggers it.

---

## The ill-conditioned `Σ` case

`Σ = diag(1, 7.071, 50, 353.55, 2500)`, `G = I`, `β = e₁`. This case has looked
wrong twice, for two different drawing reasons, and been correct both times.

- In **v1** the decrement appeared to dive negative below `n = 11`. It was
  exactly zero; matplotlib was bridging the dropped points with a straight
  segment. v3 fixed that by splitting series into contiguous runs.
- In **v3** the curve appeared to start at `n = 11`, with the dotted line riding
  the top of `ridge_lambda.png` reading as a second branch at its own asymptote.
  There is one branch and one asymptote: the dotted line was `λ*ₙ = ∞`, drawn
  against the edge because a log axis has no room for it. v4 gives `∞` a
  labelled row, and the curve is continuous — see
  *The compactified endpoints get a labelled row* above.

The values behind both renderings were never in doubt.
`code/check_illcond.py` validates them against references the pipeline does not
use. **9/9 assertions pass** — full output in
[`figures/ILLCOND_CHECK.md`](figures/ILLCOND_CHECK.md).

What the check establishes:

1. **Brute force.** Sampling `X` and `ε` outright, forming
   `β̂ = (XᵀX + λG)⁻¹Xᵀy` and averaging `(β̂−β)ᵀΣ(β̂−β)` reproduces the whitened,
   analytically-integrated risk the figures use, over 16 `(n, λ)` pairs; worst
   `|z| = 3.37`. No code is shared between the two.
2. **`λ → ∞`.** The compactified endpoint equals `βᵀΣβ` to `2.2e-11`.
3. **`λ → 0`.** The OLS excess risk matches the exact identity `σ²d/(n−d−1)`,
   worst `|z| = 2.48`. That identity holds for *every* `Σ`, so it also checks
   the `Σ` metric is applied correctly.
4. **The claim itself.** No finite `λ` beats the zero estimator for `n ≤ 10`
   (margins `+3.1e-5` rising to `+1.0e-4`), and one does at `n = 11`
   (`−0.103 ± 0.001`).
5. **The decrement.** Where both `n` and `n+1` tune to `λ = ∞`, the difference is
   bitwise `0.0` in every replicate, with standard error `0.0` — a structural
   zero, not a small noisy number, and in particular never negative. It is
   significantly positive at `n = 11`: `r₁₁ − r₁₂ = 0.1306 ± 0.0005`.
6. **Asymptotics.** `n rₙ / (σ²d) = 1.0057` and `λ*ₙ/λ_∞ = 1.0004` at `n = 1000`,
   with `λ_∞ = σ²B_G/A_G = 1.16465`.

**Why `λ* = ∞` up to `n = 10`.** It is not that `β̂ = 0` wins by a margin — no
finite penalty beats it at all. The risk over the whole finite-`λ` path stays
*above* `βᵀΣβ` and approaches it only as `λ → ∞`. The signal sits in the
*lowest*-variance direction while the risk is measured in the `Σ` metric, so the
variance the estimator must pay for carries `tr(Σ) = 2911.6` while the entire
signal is worth `βᵀΣβ = 1`. Shrinking hard enough to control that variance also
erases the signal; no trade between the two is worth making until `n = 11`.

Why 11 and not some other `n`: the `λ → 0` end of the path has excess risk
exactly `σ²d/(n−d−1)`, which falls to `βᵀΣβ = 1` at
`n = d + 1 + σ²d/(βᵀΣβ) = 5 + 1 + 5 = 11`, and the check measures the simulated
OLS risk there as `0.9999 ± 0.0015`. For this case the first sample size at
which *some* penalty beats the zero estimator is the same one at which the
*unpenalised* estimator does. That is an observation about this case rather than
a theorem — nothing forces the interior optimum and the `λ → 0` endpoint to
cross the threshold together — but it lands exactly.

**A real discontinuity, not an artefact.** In `ridge_lambda.png` the rose curve
(`Σ = I`, `G` spike) drops by three decades between two adjacent sample sizes
near `n ≈ 15`. That one is genuine: the risk is bimodal in `λ` for this geometry
and the global minimiser switches branches at a single `n`, landing on
`λ_∞ = 0.00502` and staying there. It is drawn as the vertical segment it is.

---

## Files

```
figures/
  legend.png                     the key — read every figure against it
  ridge_risk.png                 oracle generalized ridge: r_n
  ridge_gap.png                                             r_n - r_{n+1}
  ridge_lambda.png                                          lambda*_n
  dropout_risk.png               optimal dropout: r_n          (n up to 10^6)
  dropout_gap.png                                  r_n - r_{n+1}
  dropout_lambda.png                               n(1-gamma*_n)/gamma*_n  (10^6)
  gcv_risk.png                   GCV (solid) vs its oracle (dotted)
  conjecture_fixed_lambda.png    reduced Conjecture 2 at lambda = 0.01
  conjecture_optimal_lambda.png  reduced Conjecture 2 at lambda = lambda*_n
  PARAMETERS.md                  every setting behind every figure
  ILLCOND_CHECK.md               output of code/check_illcond.py
  case_figures.npz               raw Monte Carlo output (generated)

code/
  monotone_lib.py                sampling / risk / GCV / reduced-conjecture machinery
  test_monotone_lib.py           six correctness checks for that library
  check_illcond.py               six independent checks of the ill-conditioned case
  case_palette.py                case -> colour/marker registry, and the key's text
  validate_palette.py            recomputes the accessibility gates below
  plot_case_figures.py           the nine figures and legend.png
  summarize_case_figures.py      quantitative summary of the figures
  certificate_onset.py           Theorem 4.4 onset certificate (prints N, no figure)
```

`code/` is self-contained: the scripts resolve `figures/` relative to their own
location, so the pair can be moved or shared as a unit.

---

## Reproducing

```
cd code
python3 test_monotone_lib.py              # six library correctness checks
python3 check_illcond.py                  # six checks of the ill-conditioned case
python3 validate_palette.py               # palette / marker accessibility gates
python3 -u plot_case_figures.py           # full run, 12 workers
python3 plot_case_figures.py --replot     # redraw from figures/case_figures.npz
python3 plot_case_figures.py --only ridge,gcv     # a subset
python3 plot_case_figures.py --quick      # smoke test, same grids, fewer draws
python3 summarize_case_figures.py         # quantitative summary
```

Worker count is `NPROC = 12` at the top of `plot_case_figures.py`, capped by
`cpu_count()`. `--replot` is the one to use for styling work: it rereads the
`.npz` and redraws in seconds without touching the Monte Carlo.

`figures/case_figures.npz` is generated, not tracked. Both `--replot` and
`summarize_case_figures.py` need it, so run `plot_case_figures.py` once first.

---

## The other generations

| folder | what it is |
|---|---|
| `../monotone_tails_v1/general_sigma/` | the original: per-figure legends, markers, coarse grids |
| `../monotone_tails_v1/sigma_identity/` | the older `Σ = I` set, not carried forward |
| `../monotone_tails_v2/figures/` | first marker-free pass; full standalone key, no per-figure key |
| `../monotone_tails_v3/figures/` | markers at 2.6 pt, benchmark-only legend, no titles |

Only v3 is on the remote so far (branch `figures/monotone-tails`), so the links
above resolve locally but not on GitHub.
