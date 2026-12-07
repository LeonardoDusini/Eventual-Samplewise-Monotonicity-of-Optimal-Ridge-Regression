"""Quantitative summary of the case figures: monotonicity, limits, convergence.

Everything a figure asserts visually is restated here as a number, including the
two things a figure can only show as a line against an axis edge: where the
oracle selects lambda = inf (the zero estimator) and where the adjacent decrement
is therefore exactly zero.
"""
import numpy as np
from pathlib import Path
from scipy.stats import norm
import plot_case_figures as P

z = np.load(P.FIGDIR / "case_figures.npz")
S = P.unflatten(z)
clean = lambda t: (t.replace("$", "").replace("\\", "").replace("mathbf{1}", "1")
                   .replace("{", "").replace("}", "").strip())

for key, cases in (("ridge", P.RIDGE_CASES), ("dropout", P.DROPOUT_CASES)):
    if f"{key}_risk" not in S:
        continue
    print(f"\n=== {key} ===")
    r = S[f"{key}_risk"]
    grid = P.risk_grid(key)          # dropout runs three decades further
    # "strictly dec." is judged only where the oracle sits at a finite penalty.
    # While it sits at lambda = inf the risk is the constant beta' Sigma beta by
    # construction, so it is flat there -- correctly, not as a failure.
    print(f"{'case':44s} {'r_n strictly dec.':>17s} {'n r_n/(s2 d) @max n':>20s}"
          f" {'penalty/limit @max n':>21s} {'lambda*=inf for n <=':>21s}")
    for i, pr in enumerate(cases):
        m = r["mean"][i]
        tune_fin = np.isfinite(r["tune"][i])
        ok = np.isfinite(m) & tune_fin
        dec = np.all(np.diff(m[ok]) < 0)
        scaled = grid[ok][-1] * m[ok][-1] / (pr.sigma2 * P.D)
        lim = pr.lam_drop if key == "dropout" else pr.lam_inf
        tune_all = r["tune"][i] * (grid if key == "dropout" else 1.0)
        fin = np.isfinite(tune_all)
        inf_n = grid[~fin]
        last_inf = str(inf_n.max()) if inf_n.size else "-"
        print(f"{clean(pr.label)[:44]:44s} {str(dec):>17s} {scaled:20.4f}"
              f" {tune_all[fin][-1]/lim:21.4f} {last_inf:>21s}")

    if f"{key}_gap" not in S:
        continue
    g = S[f"{key}_gap"]
    print(f"\n{'case':44s} {'all gaps >= 0':>14s} {'exactly 0 for n <=':>19s}"
          f" {'n^2 dr/(s2 d) @max n':>21s} {'+/- 1.96 SE':>12s}")
    for i, pr in enumerate(cases):
        gap, se = g["gap"][i], g["gap_se"][i]
        ok = np.isfinite(gap)
        sc = P.N_GAP[ok][-1] ** 2 * gap[ok][-1] / (pr.sigma2 * P.D)
        ese = P.N_GAP[ok][-1] ** 2 * se[ok][-1] / (pr.sigma2 * P.D)
        zero_n = P.N_GAP[ok & (gap == 0.0)]
        last_zero = str(zero_n.max()) if zero_n.size else "-"
        print(f"{clean(pr.label)[:44]:44s} {str(bool(np.all(gap[ok] >= 0))):>14s}"
              f" {last_zero:>19s} {sc:21.4f} {1.96*ese:12.4f}")

if "gcv_risk" in S and "ridge_risk" in S:
    print("\n=== gcv vs its oracle ===")
    g, o = S["gcv_risk"], S["ridge_risk"]
    print(f"{'case':44s} {'strictly dec.':>13s} {'gcv/oracle @first n':>20s} {'@max n':>9s}")
    for i, pr in enumerate(P.GCV_CASES):
        ok = np.isfinite(g["mean"][i])
        ratio = g["mean"][i][ok] / o["mean"][i][ok]
        print(f"{clean(pr.label)[:44]:44s} {str(bool(np.all(np.diff(g['mean'][i][ok]) < 0))):>13s}"
              f" {ratio[0]:20.4f} {ratio[-1]:9.4f}")

for tag in ("fixed", "optimal"):
    if f"reduced_{tag}" not in S:
        continue
    print(f"\n=== reduced conjecture, lambda {'= lambda*_n' if tag=='optimal' else f'= {P.FIXED_LAM}'} ===")
    for k in ("Delta_G", "Delta_H", "E"):
        for i, pr in enumerate(P.CONJ_CASES):
            m, se = S[f"reduced_{tag}"][k][i], S[f"reduced_{tag}"][f"{k}_se"][i]
            bad = P.N_CONJ[np.isfinite(m) & (m + 1.96 * se < 0)]
            if bad.size:
                print(f"  {k:8s} {clean(pr.label):34s} significantly < 0 at n = {list(bad[:10])}")
    print("  (nothing listed for a quantity means no significantly negative point)")
