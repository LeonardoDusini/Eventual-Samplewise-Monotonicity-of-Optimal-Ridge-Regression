"""Independent correctness check of the ill-conditioned Sigma case.

This is the case that looked wrong in the v1 figures: its adjacent decrement
appeared to dive negative below n = 11, and its optimal penalty appeared to not
exist at all there.  Everything the rest of the pipeline reports about it comes
through the whitened, analytically-integrated risk formula in monotone_lib, so
checking that case means checking that formula against something that shares no
code with it.

Six check groups (nine assertions), each against a reference the pipeline
does not use:

  1  brute force   r_n(lambda) by literally sampling X and eps, forming
                   beta_hat = (X'X + lambda G)^-1 X'y and averaging
                   (beta_hat - beta)' Sigma (beta_hat - beta).  Nothing is
                   integrated out; nothing is whitened.
  2  lambda -> inf  the compactified endpoint equals beta' Sigma beta exactly.
  3  lambda -> 0    OLS excess risk equals sigma^2 d/(n-d-1) for n > d+1, an
                   exact identity that holds for every Sigma.
  4  the claim      no finite lambda beats the zero estimator for n <= 10, and
                   one does at n = 11 -- with a Monte Carlo error bar on the
                   margin, so "no" is a statement and not a rounding artefact.
  5  the decrement  where both n and n+1 tune to lambda = inf, r_n - r_{n+1} is
                   bitwise zero in every replicate, hence never negative.
  6  asymptotics    n r_n -> sigma^2 d and lambda*_n -> lambda_inf = sigma^2 B_G/A_G.

Run:  python3 check_illcond.py            (a few minutes, single process)
Its output is kept in ../figures/ILLCOND_CHECK.md.
"""

import os

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
           "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_v, "1")

import numpy as np

import monotone_lib as ml
import plot_case_figures as pc

PR = pc.RIDGE_CASES[3]          # Sigma ill-conditioned, G = I, beta = e1
D = pc.D
S2 = pc.SIGMA2
OK = []


def report(name, ok, detail):
    OK.append(bool(ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}\n         {detail}")


# -----------------------------------------------------------------------------
# 1. brute force, sharing no code with the whitened formula
# -----------------------------------------------------------------------------

def brute_force_risk(rng, n, pr, lam, n_samples, batch=2_000):
    """r_n(lambda) by direct simulation of (X, eps). Returns (mean, se)."""
    Sh = pr.Sh                                    # Sigma^{1/2}
    tot = tot2 = 0.0
    count = 0
    left = n_samples
    while left > 0:
        b = min(batch, left)
        X = rng.standard_normal((b, n, D)) @ Sh   # rows ~ N(0, Sigma)
        eps = np.sqrt(pr.sigma2) * rng.standard_normal((b, n))
        y = X @ pr.beta + eps
        XtX = np.einsum('bni,bnj->bij', X, X)
        Xty = np.einsum('bni,bn->bi', X, y)
        M = XtX + lam * pr.G
        # NumPy 2 reads a 2-D rhs as a matrix stack, so give it an
        # explicit column axis to keep this a batch of vector solves.
        bh = np.linalg.solve(M, Xty[..., None])[..., 0]
        e = bh - pr.beta
        r = np.einsum('bi,ij,bj->b', e, pr.Sigma, e)
        tot += r.sum(); tot2 += (r ** 2).sum(); count += b
        left -= b
    mean = tot / count
    var = (tot2 - count * mean ** 2) / (count - 1)
    return mean, np.sqrt(max(var, 0.0) / count)


def pipeline_risk(rng, n, pr, lam, n_samples, batch=20_000):
    """The same quantity through the whitened formula the figures use."""
    vals = []
    left = n_samples
    while left > 0:
        b = min(batch, left)
        W = ml.wishart_batch(rng, n, D, b)
        s, R, w, _ = ml.summary(W, pr.Qh, pr.Qh_inv, pr.Qinv, pr.theta)
        vals.append(ml.risk_at(s, R, w, lam, pr.sigma2))
        left -= b
    v = np.concatenate(vals)
    return v.mean(), v.std(ddof=1) / np.sqrt(v.size)


def check_brute_force():
    print("\n1. brute force vs the whitened formula  (excess risk, Sigma metric)")
    print(f"{'n':>5} {'lambda':>10} {'brute force':>14} {'+/-1.96SE':>11}"
          f" {'pipeline':>14} {'z':>7}")
    worst = 0.0
    for n in (6, 11, 25, 120):
        for lam in (0.05, 1.16465, 20.0, 500.0):
            r1, s1 = brute_force_risk(np.random.default_rng([1, n, int(lam * 1e3)]),
                                      n, PR, lam, 60_000)
            r2, s2 = pipeline_risk(np.random.default_rng([2, n, int(lam * 1e3)]),
                                   n, PR, lam, 400_000)
            z = (r1 - r2) / np.hypot(s1, s2)
            worst = max(worst, abs(z))
            print(f"{n:5d} {lam:10.5f} {r1:14.6f} {1.96*s1:11.6f} {r2:14.6f} {z:+7.2f}")
    report("brute force agrees with the whitened formula",
           worst < 4.0, f"worst |z| over 16 (n, lambda) pairs = {worst:.2f}  (< 4)")


# -----------------------------------------------------------------------------
# 2-3. the two endpoints of the compactified path
# -----------------------------------------------------------------------------

def check_endpoints():
    print("\n2. lambda -> infinity endpoint  (the zero estimator)")
    zero = float(PR.beta @ PR.Sigma @ PR.beta)
    r_big, s_big = pipeline_risk(np.random.default_rng(3), 11, PR, 1e12, 200_000)
    report("risk at lambda = 1e12 equals beta' Sigma beta",
           abs(r_big - zero) < 1e-6 * max(zero, 1.0),
           f"beta' Sigma beta = {zero:.10f};  risk(1e12) = {r_big:.10f};  "
           f"|diff| = {abs(r_big - zero):.3e}")
    report("pr.theta_sq is that same constant",
           abs(PR.theta_sq - zero) < 1e-12,
           f"pr.theta_sq = {PR.theta_sq:.12f}")

    print("\n3. lambda -> 0 endpoint  (OLS: exact identity sigma^2 d/(n-d-1))")
    print(f"{'n':>5} {'simulated':>14} {'+/-1.96SE':>11} {'s2 d/(n-d-1)':>14} {'z':>7}")
    worst = 0.0
    for n in (8, 11, 25, 120):
        r, s = pipeline_risk(np.random.default_rng([4, n]), n, PR, 1e-9, 400_000)
        exact = S2 * D / (n - D - 1)
        z = (r - exact) / s
        worst = max(worst, abs(z))
        print(f"{n:5d} {r:14.6f} {1.96*s:11.6f} {exact:14.6f} {z:+7.2f}")
    report("OLS endpoint matches the exact identity",
           worst < 4.0, f"worst |z| = {worst:.2f}  (< 4).  Holds for every Sigma, "
                        f"so it also checks the Sigma metric is applied correctly")


# -----------------------------------------------------------------------------
# 4. the claim the figures make: lambda* = infinity for n <= 10
# -----------------------------------------------------------------------------

def check_lambda_star():
    print("\n4. is the zero estimator really unbeatable for n <= 10?")
    zero = PR.theta_sq
    grid = np.geomspace(1e-6, 1e6, 241)
    print(f"{'n':>5} {'best finite-lam risk':>21} {'+/-1.96SE':>11} {'margin vs 1':>13}"
          f" {'beaten?':>9}")
    crossing = None
    for n in range(3, 16):
        accum = []
        left = 400_000
        rng = np.random.default_rng([5, n])
        while left > 0:
            b = min(20_000, left)
            W = ml.wishart_batch(rng, n, D, b)
            s, R, w, _ = ml.summary(W, PR.Qh, PR.Qh_inv, PR.Qinv, PR.theta)
            accum.append(np.stack([ml.risk_at(s, R, w, l, S2) for l in grid], 1))
            left -= b
        per_lam = np.concatenate(accum)               # (draws, len(grid))
        means = per_lam.mean(0)
        j = int(np.argmin(means))
        best = means[j]
        # paired SE of (best finite-lambda risk - zero-estimator risk): the zero
        # estimator is the deterministic constant `zero`, so this is just the SE
        # of the column mean at the argmin.
        se = per_lam[:, j].std(ddof=1) / np.sqrt(per_lam.shape[0])
        beaten = best + 1.96 * se < zero
        if crossing is None and beaten:
            crossing = n
        print(f"{n:5d} {best:21.6f} {1.96*se:11.6f} {best - zero:+13.6f}"
              f" {str(beaten):>9}")
    report("no finite lambda beats the zero estimator below n = 11, one does at 11",
           crossing == 11,
           f"first n where the best finite-lambda risk is significantly below "
           f"beta' Sigma beta = {zero:g} is n = {crossing}  (expected 11)")


# -----------------------------------------------------------------------------
# 5. the decrement where both endpoints are lambda = infinity
# -----------------------------------------------------------------------------

def check_decrement():
    print("\n5. the adjacent decrement where both n and n+1 tune to lambda = inf")
    worst = 0.0
    for n in (2, 5, 9):
        g, se = ml.paired_gap(np.random.default_rng([6, n]), n, PR, "ridge",
                              np.inf, np.inf, 200_000)
        worst = max(worst, abs(g) + se)
        print(f"  n = {n:2d}:  r_n - r_(n+1) = {g!r},  SE = {se!r}")
    report("decrement is bitwise zero there, so never negative",
           worst == 0.0,
           "both risks are the same deterministic constant beta' Sigma beta, so "
           "every replicate differences to exactly 0.0")

    # And it is strictly positive once a finite penalty takes over.
    t1 = ml.oracle_curve_point(np.random.default_rng(7), 11, PR, 200_000,
                               methods=("ridge",))["ridge"][2]
    t2 = ml.oracle_curve_point(np.random.default_rng(8), 12, PR, 200_000,
                               methods=("ridge",))["ridge"][2]
    g, se = ml.paired_gap(np.random.default_rng(9), 11, PR, "ridge", t1, t2, 400_000)
    report("decrement is significantly positive at n = 11",
           g - 1.96 * se > 0,
           f"r_11 - r_12 = {g:.6g} +/- {1.96*se:.2g}   "
           f"(lambda*_11 = {t1:.5g}, lambda*_12 = {t2:.5g})")


# -----------------------------------------------------------------------------
# 6. large-n asymptotics
# -----------------------------------------------------------------------------

def check_asymptotics():
    print("\n6. large-n limits  (Theorem 4.1 / eq. 4.2)")
    print(f"{'n':>6} {'n r_n / (s2 d)':>16} {'lambda*_n':>12} {'lambda*_n/lam_inf':>19}")
    last = {}
    for n in (100, 300, 1000):
        r, _se, lam = ml.oracle_curve_point(np.random.default_rng([10, n]), n, PR,
                                            300_000, methods=("ridge",))["ridge"]
        last = {"n": n, "scaled": n * r / (S2 * D), "ratio": lam / PR.lam_inf}
        print(f"{n:6d} {last['scaled']:16.4f} {lam:12.5f} {last['ratio']:19.4f}")
    report("n r_n -> sigma^2 d",
           abs(last["scaled"] - 1) < 0.02,
           f"at n = {last['n']}:  n r_n / (sigma^2 d) = {last['scaled']:.4f}  (target 1)")
    report("lambda*_n -> lambda_inf",
           abs(last["ratio"] - 1) < 0.02,
           f"at n = {last['n']}:  lambda*_n / lambda_inf = {last['ratio']:.4f}  "
           f"(lambda_inf = sigma^2 B_G/A_G = {PR.lam_inf:.6f})")


def main():
    print("Correctness check: Sigma ill-conditioned, G = I, beta = e_1")
    print(f"  diag(Sigma)      = {np.diag(PR.Sigma)}")
    print(f"  cond(Sigma)      = {np.linalg.cond(PR.Sigma):.1f}")
    print(f"  tr(Sigma)        = {np.trace(PR.Sigma):.4f}")
    print(f"  beta             = {PR.beta}")
    print(f"  beta' Sigma beta = {PR.theta_sq:.6f}   (the lambda = inf risk)")
    print(f"  A_G = ||Q theta||^2 = {PR.A_G:.6f},  B_G = tr(Q) = {PR.B_G:.6f}")
    print(f"  lambda_inf       = {PR.lam_inf:.6f}")

    check_brute_force()
    check_endpoints()
    check_lambda_star()
    check_decrement()
    check_asymptotics()

    print(f"\n{sum(OK)}/{len(OK)} checks passed.")
    raise SystemExit(0 if all(OK) else 1)


if __name__ == "__main__":
    main()
