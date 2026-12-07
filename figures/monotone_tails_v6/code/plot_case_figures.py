"""Case figures for the optimally tuned learning curve and the reduced conjecture.

Five figures, all on logarithmic n axes with Monte Carlo uncertainty bands,
none with a title (what a figure is goes in its caption).

  oracle ridge, G = I      ridge_G_identity.png   (risk | penalty)
  oracle ridge, G != I     ridge_G_general.png    (risk | decrement | penalty)
  optimal dropout          dropout.png            (risk | decrement | penalty)
  feasible tuning          gcv_risk.png  (each GCV curve with its oracle counterpart)
  reduced conjecture       conjecture_lambda.png  (fixed lambda | lambda*_n)

Each per-method figure is one row of panels with the case key underneath; the
panels show, against n: the optimally tuned excess risk r_n, the adjacent
decrement r_n - r_{n+1}, and the optimal penalty.  The ridge cases are split by
penalty geometry (RIDGE_GROUPS), with Sigma = G = I in both as the reference.  Dashed
guides are the theorem limits -- sigma^2 d/n for the risk (eq. 4.3),
sigma^2 d/n^2 for the decrement (eq. 4.4), and lambda_inf = sigma^2 B_G/A_G
(eq. 4.2) or lambda_drop = sigma^2 B_drop/A_drop (eq. 6.14) for the penalty.

sigma^2 is fixed at 1 throughout; the cases vary the covariance Sigma and the
penalty geometry G, including non-identity Sigma with non-isotropic G.  Dropout
has no G column: its geometry is the data-determined diag(X^T X), so its cases
vary Sigma and beta only.

Adjacent decrements are paired through nested designs (W_{n+1} = W_n + z z^T),
and designs come from their exact Wishart law, so cost per draw is independent
of n.  The two penalties entering a decrement are estimated from draws disjoint
from the ones used for the decrement itself, so selection does not bias it.

The two conjecture figures keep the earlier Sigma = I case set: the reduction of
Nakkiran et al. is stated for X with iid N(0,1) rows, and those panels are
reproduced unchanged here apart from being split into their own figures.

-- What v3 changes relative to the v1 baseline -------------------------------

1. No per-case legend on any figure.  The only in-figure legend entry left is
   the benchmark: the asymptotic limit the curves are being read against
   (sigma^2 d/n, sigma^2 d/n^2, lambda_inf, lambda_drop).  Which curve is which
   case is read off `figures/legend.png`, the compact shared key.
2. Colour and marker follow the *case identity*, not its index in a per-method
   list, so a colour means the same problem in every figure (case_palette.py).
   In v1, "Sigma ill-conditioned" was slot 3 among the ridge cases and slot 2
   among the dropout ones, and came out a different colour in each.
3. A finer n grid -- roughly twice as many sample sizes per figure -- with the
   per-point markers kept but drawn smaller, so the points stay visible as
   individual Monte Carlo measurements without merging into a band.
4. Values that leave the log scale at an endpoint of the compactified tuning
   domain are drawn as a dotted line riding the axis edge they left through,
   instead of being dropped and then bridged by a straight segment.  That
   bridging is what made the v1 ill-conditioned decrement look as though it dived
   to a negative value at n = 11; it is exactly zero there.  See `edge_marks`.
5. Twelve worker processes, not fourteen (NPROC).
6. No axes titles either.  Every figure carries axis labels and the benchmark
   entry and nothing else; what the figure is, and which lambda the two
   conjecture figures use, is left to the filename and the caption.  The
   fixed-lambda value is FIXED_LAM = 0.01 and the other uses lambda*_n.
"""

import argparse
import os

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
           "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_v, "1")

from multiprocessing import Pool, cpu_count
from pathlib import Path

import numpy as np
import matplotlib.pyplot as plt
import matplotlib.ticker as mticker
import matplotlib.lines as mlines

import monotone_lib as ml
from case_palette import (CASE_COLOR, CASE_NAME, CASE_NAME_CONJ, CASE_NAME_DROP,
                          CASE_NAME_RIDGE_G, CASE_NAME_RIDGE_I, CASE_SHORT, CASE_SHORT_CONJ, CASE_SHORT_DROP,
                          INK, RULE, GRID)

NPROC = 12                  # worker processes; the machine has 14 cores

SEED = 2026
D = 5
SIGMA2 = 1.0
FIXED_LAM = 0.01            # the small-lambda value of the original counterexample

# --- covariances -------------------------------------------------------------
_idx = np.arange(D)
TOEP = 0.9 ** np.abs(_idx[:, None] - _idx[None, :])
ILL = np.diag(np.geomspace(1.0, 2500.0, D))
_D100 = np.diag(np.geomspace(1.0, 100.0, D))
HET = np.sqrt(_D100) @ TOEP @ np.sqrt(_D100)     # correlated and heteroscedastic
EYE = np.eye(D)

# --- penalty geometries ------------------------------------------------------
G_SPIKE = np.diag([1000.0, 1.0, 1.0, 1.0, 1.0])
G_GRADED = np.diag(np.geomspace(1.0, 1000.0, D))
# Graded the other way: heaviest penalty on coordinate 1.  Against ILL, whose
# variances rise 1 -> 2500 along the axes, G_GRADED penalises the high-variance
# directions most and G_GRADED_REV the low-variance ones.
G_GRADED_REV = np.diag(np.geomspace(1000.0, 1.0, D))

ONES = np.ones(D) / np.sqrt(D)
E1 = np.eye(D)[0]


def P(key, Sigma, G, beta):
    """A Problem tagged with the case key that fixes its colour and marker."""
    pr = ml.Problem(Sigma, G, beta, SIGMA2, CASE_NAME[key])
    pr.key = key
    return pr


# Oracle ridge / GCV: vary Sigma and G, sigma^2 fixed, beta = 1/sqrt(d) unless shown.
RIDGE_CASES = [
    P(("I",    "I",     "ones"), EYE,  EYE,      ONES),
    P(("I",    "spike", "ones"), EYE,  G_SPIKE,  ONES),
    P(("toep", "-",     "e1"),   TOEP, EYE,      E1),
    P(("ill",  "-",     "e1"),   ILL,  EYE,      E1),
    P(("het",  "-",     "ones"), HET,  G_GRADED, ONES),
    # Sigma != I and G != I.  Appended, not inserted: rows 0-4 keep their
    # indices (check_illcond.py reads RIDGE_CASES[3]).
    P(("toep", "spike",     "ones"), TOEP, G_SPIKE,      ONES),
    P(("ill",  "graded",    "ones"), ILL,  G_GRADED,     ONES),
    P(("ill",  "revgraded", "ones"), ILL,  G_GRADED_REV, ONES),
]

# GCV stays on the original five ridge cases: a prefix of RIDGE_CASES, so
# their rows line up with the ridge store and the existing gcv results stay
# valid without a rerun.
GCV_CASES = RIDGE_CASES[:5]

# Dropout: the geometry is diag(X^T X), so only Sigma and beta matter.
DROPOUT_CASES = [
    P(("I",    "I", "ones"), EYE,  EYE, ONES),
    P(("toep", "-", "ones"), TOEP, EYE, ONES),
    P(("ill",  "-", "ones"), ILL,  EYE, ONES),
    P(("het",  "-", "ones"), HET,  EYE, ONES),
    P(("toep", "-", "e1"),   TOEP, EYE, E1),
]

# Reduced conjecture: the Sigma = I set of the earlier figures, kept as-is.
CONJ_CASES = [
    P(("I", "spike",  "e1"),   EYE, G_SPIKE,  E1),
    P(("I", "spike",  "ones"), EYE, G_SPIKE,  ONES),
    P(("I", "graded", "ones"), EYE, G_GRADED, ONES),
    P(("I", "I",      "e1"),   EYE, EYE,      E1),
]


for _cases in (RIDGE_CASES, DROPOUT_CASES, CONJ_CASES):
    for _i, _pr in enumerate(_cases):
        _pr.i = _i                  # row of this case in its own store array

# The ridge cases are simulated together (one store, rows indexed by pr.i) but
# drawn as two figures: every G = I case, and the G != I cases against the
# Sigma = I, G = I reference.  The union is exactly RIDGE_CASES, so an existing
# case_figures.npz replots without rerunning anything.
#
# Each group: (file name, cases, legend names, panels, legend columns).
# ridge_G_identity drops the decrement panel, so the two that carry its point
# -- r_n decreasing, lambda*_n settling on lambda_inf -- get the full width.
# ridge_G_general lists its cases grouped by G (I; spike; graded; reverse
# graded), matching the colour families in case_palette.py.
_RK = {pr.key: pr for pr in RIDGE_CASES}
RIDGE_GROUPS = [
    ("ridge_G_identity",
     [_RK[("I", "I", "ones")], _RK[("toep", "-", "e1")], _RK[("ill", "-", "e1")]],
     CASE_NAME_RIDGE_I, ("risk", "lambda"), 3),
    ("ridge_G_general",
     [_RK[("I", "I", "ones")],
      _RK[("I", "spike", "ones")], _RK[("toep", "spike", "ones")],
      _RK[("het", "-", "ones")], _RK[("ill", "graded", "ones")],
      _RK[("ill", "revgraded", "ones")]],
     CASE_NAME_RIDGE_G, ("risk", "gap", "lambda"), 2),
]


# --- n grids -----------------------------------------------------------------

def log_int_grid(lo, hi, per_decade, dense_to):
    """Every integer up to `dense_to`, then `per_decade` log-spaced sample sizes.

    About twice the v1 density.  The ceiling on density is set by the markers:
    the points are kept in v3, so the grid has to stay coarse enough that
    adjacent markers do not merge into a continuous band.
    """
    dense = list(range(lo, min(dense_to, hi) + 1))
    k = int(np.ceil(per_decade * np.log10(hi / max(dense_to, 1))))
    geo = np.unique(np.round(np.geomspace(max(dense_to, lo), hi, max(k, 2))).astype(int))
    return np.array(sorted(set(dense) | set(geo.tolist())))


N_RISK = log_int_grid(1, 1000, per_decade=30, dense_to=15)     # 69 points
N_GAP = log_int_grid(2, 3000, per_decade=26, dense_to=15)      # 73 points
N_CONJ = log_int_grid(1, 200, per_decade=30, dense_to=15)      # 48 points

# Dropout runs three decades further than ridge.  Its penalty and risk converge
# far more slowly -- at n = 1000 the Toeplitz case still sits at 29% of
# lambda_drop and 72% of sigma^2 d/n -- so a figure stopping at 1000 shows the
# curves heading somewhere without arriving.  Design cost per draw is
# independent of n (exact Wishart via Bartlett), so the extra decades are nearly
# free: only the number of grid points matters.
N_RISK_DROP = log_int_grid(1, 1_000_000, per_decade=20, dense_to=15)   # 112 points


def risk_grid(key):
    return N_RISK_DROP if key == "dropout" else N_RISK

NS_RISK = 300_000       # designs per risk / penalty point
NS_OPT = 150_000        # designs used to locate a penalty for a decrement
NS_GAP = 500_000        # designs per paired decrement point
NS_RED = 600_000        # designs per reduced-conjecture point


# -----------------------------------------------------------------------------
# Workers
# -----------------------------------------------------------------------------

def _risk_task(a):
    ci, n, pr, seed, ns, method = a
    out = ml.oracle_curve_point(np.random.default_rng(seed), int(n), pr, ns,
                                methods=(method,))
    return ci, n, out[method]


def _gap_task(a):
    ci, n, pr, seed, n_opt, n_gap, method = a
    n = int(n)
    ss = seed.spawn(3)
    t1 = ml.oracle_curve_point(np.random.default_rng(ss[0]), n, pr, n_opt,
                               methods=(method,))[method][2]
    t2 = ml.oracle_curve_point(np.random.default_rng(ss[1]), n + 1, pr, n_opt,
                               methods=(method,))[method][2]
    gap, se = ml.paired_gap(np.random.default_rng(ss[2]), n, pr, method,
                            t1, t2, n_gap)
    return ci, n, (gap, se, t1)


def _reduced_task(a):
    ci, n, pr, lam, seed, ns = a
    if not np.isfinite(lam):
        return ci, n, None
    return ci, n, ml.reduced_conjecture(np.random.default_rng(seed), int(n), D,
                                        pr.G, pr.beta, float(lam), ns)


def run(tasks, fn, label):
    with Pool(processes=min(NPROC, cpu_count(), max(len(tasks), 1))) as pool:
        res = pool.map(fn, tasks)
    print(f"  {label}: {len(res)} points")
    return res


# -----------------------------------------------------------------------------
# Plot helpers
# -----------------------------------------------------------------------------

# Sizes are true sizes at FIG_W: the three-panel figures are meant to be placed
# at (close to) this width, so 11 pt in the file is 11 pt on the page.
FONT = 11
FIG_W = 7.5             # inches, three-panel row
PANEL_H = 2.8           # inches, height of the axes row
LW = 2.4                # case curves -- thick enough to read at 1/3 page width
GUIDE_LW = 1.3          # asymptotic-limit guides
BAND_ALPHA = 0.20       # +/- 1.96 SE ribbon

plt.rcParams.update({
    "font.size": FONT, "axes.titlesize": FONT, "axes.labelsize": FONT,
    "xtick.labelsize": FONT, "ytick.labelsize": FONT, "legend.fontsize": FONT,
    "figure.titlesize": FONT,
})

XLAB = r"number of samples ($n$)"
YLAB_RISK = r"optimal excess risk ($r_n$)"
YLAB_GAP = r"risk decrement ($r_n-r_{n+1}$)"
YLAB_LAM = {"ridge": r"optimal penalty ($\lambda^*_n$)",
            "dropout": "optimal penalty\n" + r"($n(1-\gamma^*_n)/\gamma^*_n$)"}
TINY = 1e-300

# Reserved rows for the endpoints of the compactified tuning domain: how far, in
# decades, the reserved row sits beyond the finite data, and how much room is
# left outside it.  Absolute decades, not a fraction of the span -- the gap has
# to read as a break at any span, and on the eight-decade decrement axis a
# proportional gap swallowed a quarter of the figure.
ENDPOINT_GAP, ENDPOINT_PAD = 1.0, 0.45


def style(ax, xlabel=XLAB, ylabel=None, logx=True, logy=True, minor=True):
    if logx:
        ax.set_xscale("log")
        # every decade up to 4 of them, every other decade beyond (n to 10^6)
        ax.xaxis.set_major_locator(mticker.LogLocator(base=10, numticks=5))
    if logy:
        ax.set_yscale("log")
    if xlabel:
        ax.set_xlabel(xlabel)
    if ylabel:
        ax.set_ylabel(ylabel)
    ax.grid(True, which="major", color=GRID, alpha=0.60, lw=0.6, zorder=0)
    if minor:
        ax.grid(True, which="minor", color=GRID, alpha=0.20, lw=0.4, zorder=0)
    ax.set_axisbelow(True)
    ax.spines[["top", "right"]].set_visible(False)
    ax.tick_params(labelsize=FONT, which="both")
    ax.xaxis.label.set_size(FONT)
    ax.yaxis.label.set_size(FONT)


def _runs(mask):
    """Index slices of the maximal contiguous True runs of `mask`.

    Drawing each run as its own polyline is what stops matplotlib bridging a
    hole with a straight segment.
    """
    out, i, m = [], 0, np.asarray(mask)
    while i < m.size:
        if m[i]:
            j = i
            while j + 1 < m.size and m[j + 1]:
                j += 1
            out.append(slice(i, j + 1))
            i = j + 1
        else:
            i += 1
    return out


def series(ax, x, y, yerr, key, label=None, logy=True, band=True, **kw):
    """One case as a continuous line, with its Monte Carlo ribbon.

    No per-point markers: colour alone carries identity, and the legend strip
    under the axes is what makes that readable.
    """
    x = np.asarray(x, dtype=float)
    y = np.asarray(y, dtype=float)
    good = np.isfinite(y)
    if logy:
        good &= y > 0
    c = CASE_COLOR[key]
    opts = {"color": c, "lw": LW, "solid_capstyle": "round", **kw}
    for i, sl in enumerate(_runs(good)):
        ax.plot(x[sl], y[sl], label=label if i == 0 else None, zorder=3, **opts)
        if band and yerr is not None:
            e = np.asarray(yerr, dtype=float)[sl]
            lo, hi = y[sl] - e, y[sl] + e
            if logy:
                lo = np.maximum(lo, TINY)
            ax.fill_between(x[sl], lo, hi, color=c, alpha=BAND_ALPHA, lw=0,
                            zorder=2)
    return good


def endpoint_row(finite_lo, finite_hi, where):
    """Plan a labelled row for an endpoint that a log axis cannot hold.

    The tuning domain is compactified: lambda = infinity is the zero estimator,
    and the decrement it produces is exactly 0.  Neither has a place on a log
    axis.  v3 drew them as a dotted line riding the axis edge, which read as a
    second curve sitting at some arbitrary finite level -- in ridge_lambda.png
    it looked as though the ill-conditioned case had a different asymptote
    before n = 11.  Here the endpoint gets a real, labelled position beyond a
    marked break in the scale, so the curve reaching it stays one curve.

    Returns a spec; `apply_endpoint` installs it *after* style(), which resets
    the locator whenever it sets the scale.  `spec["y"]` is where to plot the
    endpoint.
    """
    span = np.log10(finite_hi / finite_lo)
    pad = 10 ** (0.08 * span)
    lo, hi = finite_lo / pad, finite_hi * pad
    step, out = 10 ** ENDPOINT_GAP, 10 ** ENDPOINT_PAD
    if where == "top":
        y = hi * step
        ylim, brk = (lo, y * out), np.sqrt(hi * y)
        ticks = _decade_ticks(lo, hi) + [y]
    else:
        y = lo / step
        ylim, brk = (y / out, hi), np.sqrt(lo * y)
        ticks = [y] + _decade_ticks(lo, hi)
    return {"y": y, "ylim": ylim, "brk": brk, "ticks": ticks, "where": where}


def apply_endpoint(ax, spec, label):
    """Install an `endpoint_row` spec. Must run after style()."""
    if spec is None:
        return
    ax.set_ylim(*spec["ylim"])
    ax.yaxis.set_minor_locator(mticker.NullLocator())
    ax.set_yticks(spec["ticks"])
    labs = [_decade_label(t) for t in spec["ticks"]]
    labs[-1 if spec["where"] == "top" else 0] = label
    ax.set_yticklabels(labs)
    # Break marks on the y spine: the conventional signal that the scale jumps.
    tr = ax.get_yaxis_transform()          # (axes x, data y)
    for dy in (0.90, 1.10):
        ax.plot([-0.014, 0.014], [spec["brk"] * dy] * 2, transform=tr,
                color=INK, lw=0.9, clip_on=False, zorder=6,
                solid_capstyle="butt")


def _decade_ticks(lo, hi):
    d0 = int(np.ceil(np.log10(lo)))
    d1 = int(np.floor(np.log10(hi)))
    t = [10.0 ** d for d in range(d0, d1 + 1)]
    return t if t else [10.0 ** int(round(np.log10(np.sqrt(lo * hi))))]


def _decade_label(v):
    e = int(round(np.log10(v)))
    return r"$10^{%d}$" % e


def edge_marks(ax, x, mask, color, edge="top"):
    """Dotted line riding an axis edge, for values that left the scale there.

    The oracle tuning domain is compactified: lambda = infinity is the zero
    estimator.  Where the oracle selects it, lambda*_n = infinity (off the top of
    a log penalty axis) and the adjacent decrement is exactly 0, since both
    sample sizes then have risk beta^T Sigma beta (off the bottom of a log
    decrement axis).  Neither is a missing measurement and neither is negative,
    so both are drawn against the edge they exceeded.
    """
    if not np.any(mask):
        return
    x = np.asarray(x, dtype=float)
    yy = 0.985 if edge == "top" else 0.015
    tr = ax.get_xaxis_transform()
    for sl in _runs(mask):
        xs = x[sl]
        ax.plot(xs, np.full(xs.size, yy), ls=":", lw=1.4, color=color,
                marker="|" if xs.size == 1 else "none", ms=4,
                transform=tr, clip_on=False, zorder=4)


def guides(ax, x, values, label=None):
    """Thin dashed theorem-limit guides, one per distinct value."""
    for v in sorted({round(float(t), 12) for t in values}):
        ax.plot(x, np.full_like(np.asarray(x, dtype=float), v) if np.ndim(v) == 0
                and np.isscalar(v) else v, ls="--", lw=GUIDE_LW, color=RULE, zorder=1)
    if label:
        ax.plot([], [], ls="--", lw=GUIDE_LW, color=RULE, label=label)


def signed_log_axis(ax, values, max_ticks=6):
    """Symmetric log y-axis with sparse ticks: the reduced-conjecture quantities
    change sign and span ten or more decades, so one tick per decade is unreadable."""
    v = np.concatenate([np.asarray(a).ravel() for a in values])
    v = np.abs(v[np.isfinite(v)])
    v = v[v > 0]
    if v.size == 0:
        return
    hi, lo = v.max(), v.min()
    lt = max(lo, hi * 1e-13)
    ax.set_yscale("symlog", linthresh=lt, linscale=0.5)
    dec = np.arange(np.floor(np.log10(lt)), np.ceil(np.log10(hi)) + 1)
    step = int(max(1, np.ceil(len(dec) / max_ticks)))
    pos = 10.0 ** dec[::step]
    pos = pos[pos >= lt * 3]
    signed = np.concatenate([np.asarray(a).ravel() for a in values])
    signed = signed[np.isfinite(signed)]
    dmin, dmax = signed.min(), signed.max()
    ylo = dmin * 3 if dmin < 0 else -lt * 2
    yhi = dmax * 3 if dmax > 0 else lt * 2
    ticks = np.concatenate([-pos[::-1], [0.0], pos])
    ax.set_yticks(ticks[(ticks >= ylo) & (ticks <= yhi)])
    ax.set_ylim(ylo, yhi)
    ax.yaxis.set_minor_locator(mticker.NullLocator())


def case_legend(fig, axes, cases, names, ncol=3, y=-0.02):
    """The per-figure key, as a strip under the axes.

    Only the cases go here.  The asymptotic limit keeps its own entry inside the
    axes, next to the line it labels, because that is the one thing a reader
    checks against while looking at the curves rather than afterwards.
    """
    handles = [mlines.Line2D([], [], color=CASE_COLOR[pr.key], lw=LW,
                             solid_capstyle="round") for pr in cases]
    labels = [names[pr.key] for pr in cases]
    leg = fig.legend(handles, labels, loc="upper center", bbox_to_anchor=(0.5, y),
                     ncol=ncol, frameon=True, fontsize=FONT, handlelength=1.8,
                     columnspacing=1.2, handletextpad=0.5, borderpad=0.5,
                     labelspacing=0.4, borderaxespad=0.0)
    fr = leg.get_frame()
    fr.set_edgecolor(GRID)
    fr.set_linewidth(0.8)
    fr.set_facecolor("white")
    return leg


def benchmark_legend(ax):
    """The in-axes legend: the asymptotic limit only, always top right.

    Per-case identity is the strip under the axes (`case_legend`) plus the
    shared key in legend.png; only handles that were given a label reach this
    legend, and the case series are drawn unlabelled.
    """
    h, l = ax.get_legend_handles_labels()
    if h:
        # White backing: top right is fixed, so it may sit over a curve.
        leg = ax.legend(h, l, fontsize=FONT, frameon=True, loc="upper right",
                        handlelength=2.0, borderaxespad=0.3, borderpad=0.3,
                        framealpha=0.7, fancybox=False)
        leg.get_frame().set_linewidth(0)
        leg.set_zorder(10)


def save(fig, path, extra=()):
    fig.savefig(path, dpi=200, bbox_inches="tight", facecolor="white",
                bbox_extra_artists=tuple(extra))
    plt.close(fig)
    print(f"Saved: {path}")


def finish(fig, ax, path, extra=()):
    """Benchmark legend on the first axes, then save."""
    benchmark_legend(np.atleast_1d(ax).ravel()[0])
    save(fig, path, extra)


# -----------------------------------------------------------------------------
# Per-method figures: one image per case group, risk | decrement | penalty
# -----------------------------------------------------------------------------

NAMES = {"ridge": CASE_NAME, "dropout": CASE_NAME_DROP}


def panel_risk(ax, store, key, cases):
    res = store[f"{key}_risk"]
    grid = risk_grid(key)
    rows = [pr.i for pr in cases]
    mean = res["mean"][rows]
    have = np.any(np.isfinite(mean), axis=0)
    ng = grid[have]
    # The benchmark -- the only labelled handle, so the only in-axes entry.
    ax.plot(ng, SIGMA2 * D / ng, ls="--", lw=GUIDE_LW, color=RULE, zorder=1,
            label=r"$\sigma^2 d/n$")
    for pr in cases:
        series(ax, grid, res["mean"][pr.i], 1.96 * res["se"][pr.i], pr.key)
    style(ax, ylabel=YLAB_RISK)
    fin = np.isfinite(mean) & (mean > 0)
    ax.set_ylim(mean[fin].min() / 1.6, mean[fin].max() * 1.6)
    benchmark_legend(ax)


def panel_gap(ax, store, key, cases):
    res = store[f"{key}_gap"]
    # One power steeper than the n^-1 risk benchmark: differencing sigma^2 d/n
    # at n and n+1 gives sigma^2 d/(n(n+1)) ~ sigma^2 d/n^2.  Ridge and dropout
    # alike -- the exponent goes with the quantity, not the method.
    ax.plot(N_GAP, SIGMA2 * D / N_GAP ** 2.0, ls="--", lw=GUIDE_LW, color=RULE,
            zorder=1, label=r"$\sigma^2 d/n^2$")

    # Drop points whose 95% interval includes 0: not resolved from zero, and
    # no place on a log axis -- the ribbon's lower edge would be clipped to the
    # bottom of the panel.  (In the current data: dropout het.-Toeplitz at
    # n = 2, 63.7 +/- 77.1, a heavy-tailed decrement from a two-row design.)
    # Exact zeros carry no uncertainty and are kept.
    gaps = []
    for pr in cases:
        g = res["gap"][pr.i].copy()
        unres = np.isfinite(g) & (g != 0.0) & (np.abs(g) < 1.96 * res["gap_se"][pr.i])
        if unres.any():
            print(f"  note {key} {pr.key}: decrement not resolved from 0 "
                  f"(95% CI includes 0), not drawn at n = {list(N_GAP[unres])}")
            g[unres] = np.nan
        gaps.append(g)
    zeros = [np.isfinite(g) & (g == 0.0) for g in gaps]
    pos = np.concatenate([g[np.isfinite(g) & (g > 0)] for g in gaps])
    guide = SIGMA2 * D / N_GAP ** 2.0
    lo, hi = min(pos.min(), guide.min()), max(pos.max(), guide.max())

    # An exactly-zero decrement is the compactified endpoint showing through,
    # not a missing measurement: both n and n+1 are tuned to lambda = infinity,
    # so both risks are the same constant beta' Sigma beta.  Give 0 a real,
    # labelled row below a marked break in the scale.
    spec = endpoint_row(lo, hi, "bottom") if any(z.any() for z in zeros) else None
    y_zero = spec["y"] if spec else None

    for pr, g, z in zip(cases, gaps, zeros):
        y = np.where(z, y_zero, g) if y_zero is not None else g
        series(ax, N_GAP, y, 1.96 * res["gap_se"][pr.i], pr.key)
        if z.any():
            print(f"  note {key} {pr.key}: decrement exactly 0 (both tuned to "
                  f"lambda = inf) at n = {list(N_GAP[z])}")
        neg = np.isfinite(g) & (g < 0.0)
        if neg.any():
            print(f"  WARNING {key} {pr.key}: NEGATIVE decrement at n = {list(N_GAP[neg])}")
            ax.plot(N_GAP[neg], np.abs(g[neg]), ls="none", marker="x", ms=7,
                    mew=1.8, color="#e34948", zorder=6)
    style(ax, ylabel=YLAB_GAP, minor=spec is None)
    if spec is None:
        ax.set_ylim(lo / 2.0, hi * 2.0)
    apply_endpoint(ax, spec, r"$0$")
    benchmark_legend(ax)


def panel_lambda(ax, store, key, cases):
    res = store[f"{key}_risk"]
    grid = risk_grid(key)

    # dropout is tuned through rho = (1-gamma)/gamma; the raw penalty is n rho
    lams = [res["tune"][pr.i] * (grid if key == "dropout" else 1.0)
            for pr in cases]

    # For dropout, drop n = 1: the penalty is not informative there -- a single
    # design row gives a rank-one geometry diag(X'X) -- and one case lands five
    # decades above every other value, which would flatten the figure.  Ridge
    # keeps its n = 1 points.
    keep = grid >= 2 if key == "dropout" else np.ones(grid.size, bool)
    fin = np.concatenate([l[keep][np.isfinite(l[keep]) & (l[keep] > 0)]
                          for l in lams])
    limits = [pr.lam_drop if key == "dropout" else pr.lam_inf for pr in cases]
    lo, hi = min(fin.min(), min(limits)), max(fin.max(), max(limits))

    # lambda* = infinity is the zero estimator: an admissible tuning choice, not
    # a gap in the data.  Give it a labelled row above a marked break, so the
    # curve that reaches it stays one curve.
    infs = [np.isinf(l) & keep for l in lams]
    spec = endpoint_row(lo, hi, "top") if any(i.any() for i in infs) else None
    y_inf = spec["y"] if spec else None

    for pr, lam, inf in zip(cases, lams, infs):
        c = CASE_COLOR[pr.key]
        ax.axhline(pr.lam_drop if key == "dropout" else pr.lam_inf,
                   ls="--", lw=GUIDE_LW, color=c, alpha=0.55, zorder=1)
        y = np.where(inf, y_inf, lam) if y_inf is not None else lam
        y = np.where(keep, y, np.nan)              # drop n = 1
        series(ax, grid, y, None, pr.key)
        if np.isinf(lam).any():
            print(f"  note {key} {pr.key}: lambda* = inf (zero estimator is the "
                  f"oracle) at n = {list(grid[np.isinf(lam)])}")
    # The benchmark, in neutral ink: each case's own limit is drawn in its own
    # colour, and this one handle says what those dashed lines are.
    ax.plot([], [], ls="--", lw=GUIDE_LW, color=RULE,
            label=r"$\lambda_{\mathrm{drop}}$" if key == "dropout" else r"$\lambda_\infty$")
    style(ax, ylabel=YLAB_LAM[key], minor=spec is None)
    if spec is None:
        ax.set_ylim(lo / 2.5, hi * 2.5)
    apply_endpoint(ax, spec, r"$\infty$")
    benchmark_legend(ax)


PANELS = {"risk": (panel_risk, "_risk"), "gap": (panel_gap, "_gap"),
          "lambda": (panel_lambda, "_risk")}


def figure_method(store, key, cases, names, name, figdir,
                  which=("risk", "gap", "lambda"), ncol=3):
    """One image per case group: the chosen panels side by side, with the
    shared case key in a strip under the row.  No title."""
    panels = [PANELS[w][0] for w in which if f"{key}{PANELS[w][1]}" in store]
    if not panels:
        return
    rows = min(store[k][next(iter(store[k]))].shape[0]
               for k in (f"{key}_risk", f"{key}_gap") if k in store)
    if max(pr.i for pr in cases) >= rows:
        print(f"  skip {name}.png: the stored {key} results have {rows} cases; "
              f"rerun with --only {key} to simulate the new ones")
        return
    # Full width whatever the panel count: two panels get wider, not smaller.
    fig, axes = plt.subplots(1, len(panels), squeeze=False,
                             figsize=(FIG_W, PANEL_H))
    for ax, fn in zip(axes[0], panels):
        fn(ax, store, key, cases)
    fig.tight_layout(w_pad=1.0)
    leg = case_legend(fig, axes[0], cases, names, ncol=min(ncol, len(cases)),
                      y=0.0)
    save(fig, figdir / f"{name}.png", extra=[leg])


def figure_gcv(store, cases, figdir):
    g, o = store["gcv_risk"], store["ridge_risk"]
    fig, ax = plt.subplots(figsize=(FIG_W, 3.6))
    have = np.any(np.isfinite(g["mean"]), axis=0)
    ng = N_RISK[have]
    ax.plot(ng, SIGMA2 * D / ng, ls="--", lw=GUIDE_LW, color=RULE, zorder=1,
            label=r"$\sigma^2 d/n$")
    for pr in cases:
        series(ax, N_RISK, g["mean"][pr.i], 1.96 * g["se"][pr.i], pr.key)
        m = np.isfinite(g["mean"][pr.i])       # oracle shown on the same range
        series(ax, N_RISK[m], o["mean"][pr.i][m], None, pr.key,
               ls=(0, (1, 1.6)), lw=LW * 0.9)
    # No title: what solid and dotted mean goes in the top-right legend,
    # next to the benchmark.
    ax.plot([], [], color=RULE, lw=LW, label="GCV")
    ax.plot([], [], color=RULE, lw=LW * 0.9, ls=(0, (1, 1.6)), label="oracle")
    style(ax, ylabel=r"excess risk ($r_n$)")
    leg = case_legend(fig, ax, cases, CASE_NAME_RIDGE_G, ncol=2, y=-0.07)
    finish(fig, ax, figdir / "gcv_risk.png", extra=[leg])


def figure_conjecture(store, figdir):
    """conjecture_lambda.png: fixed lambda (left column) and lambda = lambda*_n
    (right column) in one image, rows Delta_M and E, one key underneath.

    Delta_H is still computed (E is built from it) and kept in the store, but
    not drawn.  The store keys keep the "Delta_G" name so existing
    case_figures.npz files still load.  Each column keeps its own y-axis: the
    two lambda choices put the quantities on different scales.
    """
    tags = [t for t in ("fixed", "optimal") if f"reduced_{t}" in store]
    if not tags:
        return
    rows = ("Delta_G", "E")
    labs = (r"$\Delta M_n(\eta, \lambda)$",
            r"$E=\Delta M_n(\eta, \lambda)-\Delta H_\lambda^n\,\frac{dM_n/d\lambda}{dH_n/d\lambda}$")
    fig, axes = plt.subplots(len(rows), len(tags), squeeze=False, sharex=True,
                             figsize=(FIG_W, 5.6))
    for c, tag in enumerate(tags):
        red = store[f"reduced_{tag}"]
        for r, (k, lab) in enumerate(zip(rows, labs)):
            ax = axes[r, c]
            for pr in CONJ_CASES:
                series(ax, N_CONJ, red[k][pr.i], 1.96 * red[f"{k}_se"][pr.i],
                       pr.key, logy=False)
            # The benchmark here is the sign threshold -- both reduction
            # conditions are "this quantity stays >= 0".  It needs no legend
            # entry: the symmetric-log axis already carries a 0 tick.
            ax.axhline(0, color=RULE, lw=GUIDE_LW, zorder=1)
            signed_log_axis(ax, red[k])
            last = r == len(rows) - 1
            style(ax, xlabel=XLAB if last else None,
                  ylabel=lab if c == 0 else None, logy=False)
            if not last:
                ax.tick_params(labelbottom=False)
    fig.tight_layout(w_pad=1.0)
    leg = case_legend(fig, axes, CONJ_CASES, CASE_NAME_CONJ, ncol=2, y=0.0)
    save(fig, figdir / "conjecture_lambda.png", extra=[leg])


# -----------------------------------------------------------------------------
# The standalone key
# -----------------------------------------------------------------------------

def figure_legend(figdir):
    """legend.png -- the compact key every figure is read against.

    Reduced relative to v2: three short columns side by side instead of two tall
    ones, abbreviated case names, and two convention lines instead of seven.
    Everything it drops is in PARAMETERS.md, which is where a reader who needs
    the full parameter table should be looking anyway.

    A colour and a marker together identify a *case*, not a slot, so the same
    blue curve is the same problem in ridge_G_identity.png and in dropout.png.
    """
    cols = [
        ("Oracle ridge & GCV      ridge_G_*,  gcv_risk",
         [(pr.key, CASE_SHORT[pr.key]) for pr in RIDGE_CASES]),
        ("Optimal dropout      dropout",
         [(pr.key, CASE_SHORT_DROP[pr.key]) for pr in DROPOUT_CASES]),
        (r"Reduced conjecture      conjecture_*   ($\Sigma=I$)",
         [(pr.key, CASE_SHORT_CONJ[pr.key]) for pr in CONJ_CASES]),
    ]
    nrows = 1.45 + max(len(c[1]) for c in cols) + 3.1

    # 11 pt text: the v4 layout (9 pt on 11 in) scaled up by 11/9.
    fig = plt.figure(figsize=(13.5, 0.31 * nrows + 0.3), facecolor="white")
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_axis_off()
    ax.set_xlim(0, 1)
    ax.set_ylim(nrows - 0.6, -0.4)           # y counted downward, in rows

    SW = 0.032                               # swatch width, figure fraction
    X = (0.010, 0.360, 0.690)                # the three column origins

    def swatch(x0, y, color, **kw):
        ax.plot([x0, x0 + SW], [y] * 2, color=color, clip_on=False,
                solid_capstyle="round", **kw)

    for (head, entries), x0 in zip(cols, X):
        ax.text(x0, 0.0, head, size=FONT, color=INK, weight="bold", va="center")
        y = 1.45
        for k, name in entries:
            swatch(x0, y, CASE_COLOR[k], lw=LW)
            ax.text(x0 + SW + 0.011, y, name, size=FONT, color=INK, va="center")
            y += 1.0

    y = 1.45 + max(len(c[1]) for c in cols) + 0.55
    row1 = [
        (dict(lw=LW), r"a case, and its $\pm1.96$ SE ribbon"),
        (dict(lw=LW * 0.9, ls=(0, (1, 1.6))), "its oracle counterpart (gcv_risk)"),
        (dict(lw=GUIDE_LW, ls="--"), "the asymptotic limit"),
    ]
    for (kw, txt), x0 in zip(row1, X):
        swatch(x0, y, RULE, **kw)
        ax.text(x0 + SW + 0.011, y, txt, size=FONT, color=INK, va="center")
    ax.fill_between([X[0], X[0] + SW], [y - 0.30] * 2, [y + 0.30] * 2,
                    color=RULE, alpha=BAND_ALPHA, lw=0)

    ax.text(X[0], y + 1.6,
            r"A labelled row beyond a break in the $y$ scale holds an endpoint of "
            r"the compactified tuning domain:  $\infty$ at the top of a $\lambda$ "
            r"axis is $\lambda^*_n=\infty$, the zero estimator;"
            "\n"
            r"$0$ at the bottom of a decrement axis is $r_n-r_{n+1}=0$ exactly.  "
            r"Each figure also repeats its own cases in a strip under the axes.",
            size=FONT, color=INK, va="center", linespacing=1.5)

    path = figdir / "legend.png"
    fig.savefig(path, dpi=200, bbox_inches="tight", facecolor="white")
    plt.close(fig)
    print(f"Saved: {path}")


# -----------------------------------------------------------------------------
# Computation and driver
# -----------------------------------------------------------------------------

def _grid_store(rows, cols, keys):
    return {k: np.full((rows, cols), np.nan) for k in keys}


def compute(which, quick):
    ns_risk = 20_000 if quick else NS_RISK
    ns_opt = 8_000 if quick else NS_OPT
    ns_gap = 40_000 if quick else NS_GAP
    ns_red = 30_000 if quick else NS_RED
    ss = np.random.SeedSequence(SEED)
    store = {}

    # --- risk and penalty curves, per method --------------------------------
    for key, cases, flag in (("ridge", RIDGE_CASES, {"ridge", "gcv", "conj"}),
                             ("dropout", DROPOUT_CASES, {"dropout"}),
                             ("gcv", GCV_CASES, {"gcv"})):
        if not (flag & which):
            continue
        grid = risk_grid(key)
        print(f"{key}: risk / penalty over n ... ({len(grid)} points, "
              f"n up to {grid[-1]})")
        seeds = ss.spawn(len(cases) * len(grid))
        tasks = [(ci, n, pr, seeds[ci * len(grid) + j], ns_risk, key)
                 for ci, pr in enumerate(cases) for j, n in enumerate(grid)]
        out = _grid_store(len(cases), len(grid), ("mean", "se", "tune"))
        for ci, n, (m, s, t) in run(tasks, _risk_task, f"{key}-risk"):
            j = int(np.where(grid == n)[0][0])
            out["mean"][ci, j], out["se"][ci, j], out["tune"][ci, j] = m, s, t
        store[f"{key}_risk"] = out

    # --- paired adjacent decrements -----------------------------------------
    for key, cases, flag in (("ridge", RIDGE_CASES, "ridge"),
                             ("dropout", DROPOUT_CASES, "dropout")):
        if flag not in which:
            continue
        print(f"{key}: paired adjacent decrements ...")
        seeds = ss.spawn(len(cases) * len(N_GAP))
        tasks = [(ci, n, pr, seeds[ci * len(N_GAP) + j], ns_opt, ns_gap, key)
                 for ci, pr in enumerate(cases) for j, n in enumerate(N_GAP)]
        out = _grid_store(len(cases), len(N_GAP), ("gap", "gap_se", "tune"))
        for ci, n, (g, s, t) in run(tasks, _gap_task, f"{key}-gap"):
            j = int(np.where(N_GAP == n)[0][0])
            out["gap"][ci, j], out["gap_se"][ci, j], out["tune"][ci, j] = g, s, t
        store[f"{key}_gap"] = out

    # --- reduced conjecture --------------------------------------------------
    if "conj" in which:
        print("reduced conjecture: oracle penalties for the Sigma=I cases ...")
        seeds = ss.spawn(len(CONJ_CASES) * len(N_CONJ))
        tasks = [(ci, n, pr, seeds[ci * len(N_CONJ) + j], ns_risk, "ridge")
                 for ci, pr in enumerate(CONJ_CASES) for j, n in enumerate(N_CONJ)]
        lam = np.full((len(CONJ_CASES), len(N_CONJ)), np.nan)
        for ci, n, (m, s, t) in run(tasks, _risk_task, "conj-lambda"):
            lam[ci, int(np.where(N_CONJ == n)[0][0])] = t
        store["conj_lambda"] = {"lam": lam}

        keys = ("Delta_G", "Delta_H", "E")
        for tag, optimal in (("fixed", False), ("optimal", True)):
            print(f"reduced conjecture ({tag} lambda) ...")
            seeds = ss.spawn(len(CONJ_CASES) * len(N_CONJ))
            tasks = [(ci, n, pr, (lam[ci, j] if optimal else FIXED_LAM),
                      seeds[ci * len(N_CONJ) + j], ns_red)
                     for ci, pr in enumerate(CONJ_CASES) for j, n in enumerate(N_CONJ)]
            out = _grid_store(len(CONJ_CASES), len(N_CONJ),
                              keys + tuple(f"{k}_se" for k in keys))
            for ci, n, r in run(tasks, _reduced_task, f"reduced-{tag}"):
                if r is None:
                    continue
                j = int(np.where(N_CONJ == n)[0][0])
                for k in keys:
                    out[k][ci, j], out[f"{k}_se"][ci, j] = r[k]
            store[f"reduced_{tag}"] = out
    return store


def flatten(store):
    return {f"{g}|{k}": v for g, d in store.items() for k, v in d.items()}


def unflatten(z):
    out = {}
    for key in z.files:
        if "|" in key:
            g, k = key.split("|", 1)
            out.setdefault(g, {})[k] = z[key]
    return out


FIGDIR = Path(__file__).resolve().parents[1] / "figures"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--only", default="all",
                    help="comma-separated subset of ridge,dropout,gcv,conj")
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--replot", action="store_true")
    args = ap.parse_args()
    which = ({"ridge", "dropout", "gcv", "conj"} if args.only == "all"
             else set(args.only.split(",")))

    figdir = FIGDIR
    figdir.mkdir(parents=True, exist_ok=True)
    store_path = figdir / "case_figures.npz"

    if args.replot:
        store = unflatten(np.load(store_path))
    else:
        print(f"{min(NPROC, cpu_count())} workers; computing {sorted(which)}")
        store = compute(which, args.quick)
        if store_path.exists():
            old = unflatten(np.load(store_path))
            old.update(store)
            store = old
        np.savez(store_path, **flatten(store))

    figure_legend(figdir)
    for name, cases, names, which, ncol in RIDGE_GROUPS:
        figure_method(store, "ridge", cases, names, name, figdir, which, ncol)
    figure_method(store, "dropout", DROPOUT_CASES, CASE_NAME_DROP, "dropout",
                  figdir)
    if "gcv_risk" in store and "ridge_risk" in store:
        figure_gcv(store, GCV_CASES, figdir)
    figure_conjecture(store, figdir)


if __name__ == "__main__":
    main()
