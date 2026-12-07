"""Shared Monte Carlo machinery for the optimally tuned / reduced-conjecture figures.

Model: x_i ~ N(0, Sigma) iid, y = X beta + eps, eps ~ N(0, sigma^2 I).  Generalized
ridge with a positive-definite penalty geometry G,

    beta_hat(lambda) = (X^T X + lambda G)^{-1} X^T y,

and *excess* prediction risk r_n = E[(beta_hat - beta)^T Sigma (beta_hat - beta)],
so r_n ~ sigma^2 d/n for every Sigma and G (Theorem 4.1 of the draft).

Whitening.  With Z = X Sigma^{-1/2}, W = Z^T Z ~ Wishart_d(n, I),
Q = Sigma^{-1/2} G Sigma^{-1/2} and theta = Sigma^{1/2} beta, one has
theta_hat = (W + lambda Q)^{-1} Z^T y and r_n = E||theta_hat - theta||^2.  Every
routine below therefore works in whitened coordinates, where the design law is
free of Sigma and the whole Sigma-dependence sits in (Q, theta).  Note that Q is a
full matrix even when G is diagonal, which is why nothing here assumes diagonality.

Risk along the path.  Given the generalized eigendecomposition

    Q^{-1/2} W Q^{-1/2} = O diag(s) O^T,
    R = O^T Q^{-1} O,   w = O^T Q^{1/2} theta,

the exact risk *conditional on the design* is the scalar formula

    r_i(lambda) = lambda^2 v^T R v + sigma^2 sum_j s_j R_jj/(s_j+lambda)^2,
    v_j = w_j/(s_j+lambda),

with the response noise and the test point integrated out analytically.  The only
expectation estimated by averaging is the one over designs; that average is the
sole source of the plotted uncertainty bars.  There is no exact closed form for
the design expectation at general lambda, which is why it is simulated.

Reduced-conjecture side (repo convention, matching test_conjecture2_pytorch_v8.py
and the README) is stated for Sigma = I and A = X^T X, M = A + lambda Q:

    G_n^lambda = lambda^2 E[M^{-2}],   H_n^lambda = E[tr(A M^{-2})],
    Delta_G = beta^T (G_n - G_{n+1}) beta,   Delta_H = H_n - H_{n+1},
    E = Delta_G - Delta_H (beta^T dG_n/dlambda beta)/(dH_n/dlambda).

All formulas are checked against direct matrix evaluations in test_monotone_lib.py.
"""

from dataclasses import dataclass, field

import numpy as np
from scipy.optimize import minimize_scalar

# Oracle penalty search: coarse global bracket, then a scalar refinement.
# The bracket is on the *raw* penalty -- lambda for ridge, n*rho for dropout --
# because that is the quantity with an O(1) limit (lambda_inf, lambda_drop).
# Dropout's own tuning parameter rho = (1-gamma)/gamma shrinks like lam_drop/n,
# so searching rho over a fixed bracket silently clamps it at the floor once n
# is large: for the ill-conditioned case lam_drop = 0.00859, so rho* drops below
# 1e-6 at n > 8586 and the reported n*rho* then grows linearly with n, which is
# an artefact of the grid and not a property of the estimator.  Callers scale
# the bracket by passing `bracket=(LAM_MIN/n, LAM_MAX/n)`.
LAM_MIN, LAM_MAX, N_LAM_GRID = 1e-6, 1e6, 97
# Per-design GCV minimisation is a pure grid search over the compactified path.
GCV_GRID = np.concatenate(([0.0], np.geomspace(1e-5, 1e5, 201), [np.inf]))


# -----------------------------------------------------------------------------
# Problem specification
# -----------------------------------------------------------------------------

def psd_powers(M):
    """(M^{1/2}, M^{-1/2}, M^{-1}) for a symmetric PD matrix, batched or not."""
    tau, U = np.linalg.eigh(M)
    tau = np.maximum(tau, np.finfo(float).tiny)
    mk = lambda p: (U * tau[..., None, :] ** p) @ np.swapaxes(U, -1, -2)
    return mk(0.5), mk(-0.5), mk(-1.0)


@dataclass
class Problem:
    """A (Sigma, G, beta, sigma^2) instance, with its whitened summaries."""
    Sigma: np.ndarray
    G: np.ndarray
    beta: np.ndarray
    sigma2: float
    label: str = ""
    d: int = field(init=False)

    def __post_init__(self):
        self.d = self.Sigma.shape[0]
        self.Sh, self.Sh_inv, _ = psd_powers(self.Sigma)
        self.theta = self.Sh @ self.beta
        self.theta_sq = float(self.theta @ self.theta)     # = beta^T Sigma beta
        self.Q = self.Sh_inv @ self.G @ self.Sh_inv
        self.Qh, self.Qh_inv, self.Qinv = psd_powers(self.Q)

    # --- population constants of Theorem 4.1 / Corollary 6.4 ----------------
    @property
    def A_G(self):
        return float(self.theta @ (self.Q @ self.Q @ self.theta))   # ||Q theta||^2

    @property
    def B_G(self):
        return float(np.trace(self.Q))

    @property
    def lam_inf(self):
        return self.sigma2 * self.B_G / self.A_G

    @property
    def lam_drop(self):
        """sigma^2 tr(Sigma^{-1} D_Sigma) / beta^T D_Sigma Sigma^{-1} D_Sigma beta."""
        D = np.diag(np.diag(self.Sigma))
        Si = np.linalg.inv(self.Sigma)
        return self.sigma2 * np.trace(Si @ D) / float(self.beta @ D @ Si @ D @ self.beta)


# -----------------------------------------------------------------------------
# Per-design summaries and the exact conditional risk
# -----------------------------------------------------------------------------

def summary(W, Qh, Qh_inv, Qinv, theta):
    """s, R, w, O for a whitened geometry Q given as its matrix powers.

    Qh/Qh_inv/Qinv may be a single (d, d) matrix (deterministic geometry) or a
    batch of them (data-dependent geometry such as dropout).
    """
    C = Qh_inv @ W @ Qh_inv
    C = 0.5 * (C + np.swapaxes(C, -1, -2))            # symmetrise against roundoff
    s, O = np.linalg.eigh(C)
    s = np.maximum(s, 0.0)                            # W is singular for n < d
    Ot = np.swapaxes(O, -1, -2)
    R = Ot @ Qinv @ O
    w = np.einsum('...ji,...j->...i', O, np.einsum('...ij,j->...i', Qh, theta))
    return s, R, w, O


def risk_at(s, R, w, lam, sigma2):
    """Exact conditional excess risk at one lambda, per design. Shape (b,)."""
    denom = s + lam
    v = w / denom
    bias = lam ** 2 * np.einsum('bi,bij,bj->b', v, R, v)
    Rdiag = np.einsum('bii->bi', R)
    var = (s * Rdiag / denom ** 2).sum(axis=1)
    return bias + sigma2 * var


def optimize_lambda(s, R, w, sigma2, zero_risk, bracket=(LAM_MIN, LAM_MAX)):
    """Oracle penalty over the compactified path. Returns (mean, se, lambda).

    `zero_risk` is the risk of the zero estimator, beta^T Sigma beta, i.e. the
    lambda = infinity endpoint of the compactified tuning domain.

    `bracket` is the search range for the penalty this call tunes.  It must
    bracket the optimum with room to spare: the returned value is the grid
    minimum refined by a bounded scalar search, so an optimum outside the
    bracket comes back silently clamped to an endpoint rather than flagged.
    """
    log_grid = np.log(np.geomspace(bracket[0], bracket[1], N_LAM_GRID))
    means = np.array([risk_at(s, R, w, np.exp(ll), sigma2).mean() for ll in log_grid])
    best = int(np.argmin(means))
    lo = log_grid[max(best - 1, 0)]
    hi = log_grid[min(best + 1, len(log_grid) - 1)]
    res = minimize_scalar(lambda ll: risk_at(s, R, w, np.exp(ll), sigma2).mean(),
                          bounds=(lo, hi), method="bounded")
    lam = np.exp(res.x) if res.success and res.fun <= means[best] else np.exp(log_grid[best])

    vals = risk_at(s, R, w, lam, sigma2)
    if vals.mean() > zero_risk:
        return zero_risk, 0.0, np.inf
    return vals.mean(), vals.std(ddof=1) / np.sqrt(vals.size), lam


def gcv_risk_per_design(n, d, s, R, w, eta, A_n, chunk=5_000):
    """Realised excess risk of the GCV-tuned estimator, per design. Shape (b,).

    Reduced criterion (Proposition 7.1 of the draft), which holds verbatim for a
    general Sigma in whitened coordinates:
        GCV_n(lam) = n {A_n + lam^2 B_n(lam)} / D_n(lam)^2,
        B_n = sum_j s_j eta_j^2/(s_j+lam)^2,  D_n = n - d + lam t_n(lam).
    The smallest global minimiser over {0} u grid u {inf} is selected.
    """
    lam_f = GCV_GRID[np.isfinite(GCV_GRID)]           # includes 0.0
    out = np.empty(s.shape[0])
    for start in range(0, s.shape[0], chunk):
        sl = slice(start, start + chunk)
        sc, Rc, wc, ec, Ac = s[sl], R[sl], w[sl], eta[sl], A_n[sl]
        denom = sc[:, None, :] + lam_f[None, :, None]
        Bn = (sc[:, None, :] * ec[:, None, :] ** 2 / denom ** 2).sum(axis=2)
        tn = (1.0 / denom).sum(axis=2)
        score = n * (Ac[:, None] + lam_f[None, :] ** 2 * Bn) / (n - d + lam_f[None, :] * tn) ** 2
        score_inf = (Ac + (sc * ec ** 2).sum(axis=1)) / n     # ||y||^2/n
        pick = np.argmin(np.concatenate([score, score_inf[:, None]], axis=1), axis=1)
        shrink = np.where(pick[:, None] < lam_f.size,
                          sc / (sc + lam_f[np.minimum(pick, lam_f.size - 1)][:, None]), 0.0)
        u = shrink * ec - wc
        out[sl] = np.einsum('bi,bij,bj->b', u, Rc, u)
    return out


# -----------------------------------------------------------------------------
# Exact O(d^2) design sampling
# -----------------------------------------------------------------------------
# Nothing downstream needs X itself, only W = Z^T Z and (for GCV) the whitened
# OLS coefficient and residual sum of squares, whose exact joint law is
#
#   W ~ Wishart_d(n, I)                        (Bartlett decomposition, n >= d)
#   theta_tilde | W ~ N(theta, sigma^2 W^{-1})
#   A_n = ||(I-P_Z)y||^2 ~ sigma^2 chi^2_{n-d} (independent of W, theta_tilde)
#
# so the cost per design is independent of n.  The nested coupling behind every
# adjacent-sample difference is exactly W_{n+1} = W_n + z z^T, z ~ N(0, I_d).

def wishart_batch(rng, n, d, b):
    """Exact draws of W = Z^T Z, Z ~ (n x d) iid N(0,1). Shape (b, d, d)."""
    if n < d:                                   # singular; direct is cheap anyway
        Z = rng.standard_normal((b, n, d))
        return np.einsum('bni,bnj->bij', Z, Z)
    T = np.zeros((b, d, d))
    idx = np.tril_indices(d, -1)
    T[:, idx[0], idx[1]] = rng.standard_normal((b, len(idx[0])))
    for i in range(d):
        T[:, i, i] = np.sqrt(rng.chisquare(n - i, size=b))
    return T @ np.swapaxes(T, 1, 2)


def nested_pair(rng, n, d, b):
    """(W_n, W_{n+1}) from the same design: W_{n+1} = W_n + z z^T."""
    W1 = wishart_batch(rng, n, d, b)
    z = rng.standard_normal((b, d))
    return W1, W1 + z[:, :, None] * z[:, None, :]


def sample_ols(rng, W, theta, sigma2, n, d):
    """theta_tilde ~ N(theta, sigma^2 W^{-1}) and A_n ~ sigma^2 chi^2_{n-d}."""
    L = np.linalg.cholesky(W)                   # W = L L^T => W^{-1} = L^{-T} L^{-1}
    z = rng.standard_normal((W.shape[0], d, 1))
    th = theta + np.sqrt(sigma2) * np.linalg.solve(np.swapaxes(L, 1, 2), z)[..., 0]
    return th, sigma2 * rng.chisquare(n - d, size=W.shape[0])


# -----------------------------------------------------------------------------
# Geometries
# -----------------------------------------------------------------------------

def dropout_geometry(pr, W):
    """Whitened dropout geometry Q_n = Sigma^{-1/2} diag(X^T X) Sigma^{-1/2}.

    X^T X = Sigma^{1/2} W Sigma^{1/2}, so the random diagonal penalty induced by
    inverted dropout is available from W alone.  The penalty coefficient is then
    rho = (1-gamma)/gamma, and n rho -> lam_drop.
    """
    XtX = pr.Sh @ W @ pr.Sh
    g = np.einsum('bii->bi', XtX)
    Gn = np.zeros_like(W)
    i = np.arange(pr.d)
    Gn[:, i, i] = g
    return pr.Sh_inv @ Gn @ pr.Sh_inv


# -----------------------------------------------------------------------------
# Sampling drivers
# -----------------------------------------------------------------------------

def oracle_curve_point(rng, n, pr, n_samples, batch=10_000,
                       methods=("ridge",), gcv_min_n=None):
    """Optimally tuned excess risk at one n, for ridge / dropout / gcv.

    Returns {method: (mean, se, tuning)} with `tuning` the oracle lambda* for
    ridge, the dropout coefficient rho* = (1-gamma*)/gamma* for dropout, and nan
    for GCV (whose penalty is selected separately for every design).
    """
    d = pr.d
    gcv_min_n = d + 4 if gcv_min_n is None else gcv_min_n
    need_ridge = "ridge" in methods
    need_gcv = "gcv" in methods and n >= gcv_min_n
    acc = {k: [] for k in ("sQ", "RQ", "wQ", "sD", "RD", "wD", "eta", "An")}

    remaining = n_samples
    while remaining > 0:
        b = min(batch, remaining)
        W = wishart_batch(rng, n, d, b)
        if need_ridge or need_gcv:
            s, R, w, O = summary(W, pr.Qh, pr.Qh_inv, pr.Qinv, pr.theta)
            acc["sQ"].append(s); acc["RQ"].append(R); acc["wQ"].append(w)
        if "dropout" in methods:
            Qn = dropout_geometry(pr, W)
            Qh, Qh_inv, Qinv = psd_powers(Qn)
            s2, R2, w2, _ = summary(W, Qh, Qh_inv, Qinv, pr.theta)
            acc["sD"].append(s2); acc["RD"].append(R2); acc["wD"].append(w2)
        if need_gcv:
            th, A_n = sample_ols(rng, W, pr.theta, pr.sigma2, n, d)
            acc["An"].append(A_n)
            # eta = O^T Q^{1/2} theta_tilde, the OLS analogue of w
            acc["eta"].append(np.einsum('bji,bj->bi', O,
                                        np.einsum('ij,bj->bi', pr.Qh, th)))
        remaining -= b
    cat = {k: (np.concatenate(v) if v else None) for k, v in acc.items()}

    out = {}
    if need_ridge:
        out["ridge"] = optimize_lambda(cat["sQ"], cat["RQ"], cat["wQ"],
                                       pr.sigma2, pr.theta_sq)
    if "dropout" in methods:
        # rho* ~ lam_drop/n, so bracket n*rho over the same range ridge uses for
        # lambda.  A fixed bracket on rho clamps the optimum at large n.
        out["dropout"] = optimize_lambda(cat["sD"], cat["RD"], cat["wD"],
                                         pr.sigma2, pr.theta_sq,
                                         bracket=(LAM_MIN / n, LAM_MAX / n))
    if "gcv" in methods:
        if need_gcv:
            v = gcv_risk_per_design(n, d, cat["sQ"], cat["RQ"], cat["wQ"],
                                    cat["eta"], cat["An"])
            out["gcv"] = (v.mean(), v.std(ddof=1) / np.sqrt(v.size), np.nan)
        else:
            out["gcv"] = (np.nan, np.nan, np.nan)
    return out


def paired_gap(rng, n, pr, method, lam_n, lam_np1, n_samples, batch=10_000):
    """Paired estimate of r_n(lam_n) - r_{n+1}(lam_np1) on nested designs.

    W_n is the leading part of the same draw as W_{n+1}, so the adjacent
    difference is paired and its variance collapses by orders of magnitude --
    essential once the gap is O(n^-2).
    """
    tot = tot2 = 0.0
    count = 0
    remaining = n_samples
    while remaining > 0:
        b = min(batch, remaining)
        W1, W2 = nested_pair(rng, n, pr.d, b)
        rs = []
        for W, lam in ((W1, lam_n), (W2, lam_np1)):
            if method == "dropout":
                Qh, Qh_inv, Qinv = psd_powers(dropout_geometry(pr, W))
            else:
                Qh, Qh_inv, Qinv = pr.Qh, pr.Qh_inv, pr.Qinv
            s, R, w, _ = summary(W, Qh, Qh_inv, Qinv, pr.theta)
            rs.append(np.full(b, pr.theta_sq) if not np.isfinite(lam)
                      else risk_at(s, R, w, lam, pr.sigma2))
        diff = rs[0] - rs[1]
        tot += diff.sum(); tot2 += (diff ** 2).sum(); count += b
        remaining -= b
    mean = tot / count
    var = (tot2 - count * mean ** 2) / (count - 1)
    return mean, np.sqrt(max(var, 0.0) / count)


def reduced_conjecture(rng, n, d, Q, beta, lam, n_samples, batch=10_000):
    """Delta_G, Delta_H and E at one (n, lambda), in the Sigma = I convention.

    M_n and M_{n+1} are paired through nested designs.  The derivatives are taken
    at sample size n, following test_conjecture2_pytorch_v8.py.  Standard errors
    for E come from the delta method applied to the four sample means, which
    share the same designs and are therefore strongly correlated.
    """
    cols = np.zeros((4, 4))
    tot = np.zeros(4)
    count = 0
    remaining = n_samples
    while remaining > 0:
        b = min(batch, remaining)
        A1, A2 = nested_pair(rng, n, d, b)

        Mi1 = np.linalg.inv(A1 + lam * Q)
        Mi2m = np.linalg.inv(A2 + lam * Q)
        S1, S2 = Mi1 @ Mi1, Mi2m @ Mi2m

        g1 = lam ** 2 * np.einsum('i,bij,j->b', beta, S1, beta)
        g2 = lam ** 2 * np.einsum('i,bij,j->b', beta, S2, beta)
        h1 = np.einsum('bij,bji->b', A1, S1)
        h2 = np.einsum('bij,bji->b', A2, S2)

        MiQ1 = Mi1 @ Q
        dg = (2 * lam * np.einsum('i,bij,j->b', beta, S1, beta)
              - 2 * lam ** 2 * np.einsum('i,bij,bjk,k->b', beta, MiQ1, S1, beta))
        dh = -2 * np.einsum('bij,bjk,bkl,bli->b', A1, S1, Q[None], Mi1)

        v = np.stack([g1 - g2, h1 - h2, dg, dh], axis=1)
        tot += v.sum(axis=0); cols += v.T @ v; count += b
        remaining -= b

    mean = tot / count
    cov = (cols - count * np.outer(mean, mean)) / (count - 1)
    dG, dH, c, dd = mean
    E = dG - dH * c / dd
    grad = np.array([1.0, -c / dd, -dH / dd, dH * c / dd ** 2])
    se_E = np.sqrt(max(grad @ cov @ grad, 0.0) / count)
    se = np.sqrt(np.maximum(np.diag(cov), 0.0) / count)
    return {"Delta_G": (dG, se[0]), "Delta_H": (dH, se[1]), "E": (E, se_E),
            "dG_dlam": (c, se[2]), "dH_dlam": (dd, se[3])}
