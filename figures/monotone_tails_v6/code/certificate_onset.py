"""One-shot monotone-tail certificate of Theorem 4.4, and the smallest N it certifies.

Inputs are the five reduced population summaries of Section 4.2,

    d,  sigma^2,  A_G = beta^T G Sigma^{-1} G beta,  B_G = tr(Sigma^{-1} G),
    q_G = ||Sigma^{-1/2} G Sigma^{-1/2}||_op,

and the check is the three groups of scalar inequalities (4.12)-(4.14).  Because
Lemmas B.3-B.4 make every group persistent, the smallest certified integer is
found by a doubling search followed by a bisection.

The inverse-Wishart coefficients c_n, mu_n and the gap D_n = c_n - c_{n+1} are
evaluated in exact rational arithmetic: at N ~ 1e9 the difference c_n - c_{n+1}
is ~1e-27 against terms of size ~1e-18, which double precision would shred.
"""

from fractions import Fraction as F
import numpy as np

SEARCH_LIMIT = 10 ** 9


# --- exact inverse-Wishart coefficients, eq. (4.6) ---------------------------

def c_n(n, d):
    return F(n - 1, (n - d) * (n - d - 1) * (n - d - 3))


def mu_n(n, d):
    return F(d * (n - 1) * (n + d - 1),
             (n - d - 5) * (n - d - 3) * (n - d - 1) * (n - d) * (n - d + 1))


def summaries(Sigma, G, beta):
    """(A_G, B_G, q_G) for a covariance, a penalty geometry and a signal."""
    Si = np.linalg.inv(Sigma)
    evals, evecs = np.linalg.eigh(Sigma)
    Sinv_half = evecs @ np.diag(evals ** -0.5) @ evecs.T
    A_G = float(beta @ G @ Si @ G @ beta)
    B_G = float(np.trace(Si @ G))
    q_G = float(np.linalg.norm(Sinv_half @ G @ Sinv_half, 2))
    return A_G, B_G, q_G


def check(N, d, sigma2, A, B, q, verbose=False):
    """Evaluate (4.12)-(4.14) at a single N.  Returns (certified, diagnostics)."""
    if N <= d + 5:
        return False, {}
    lam_inf = sigma2 * B / A
    cN, muN = float(c_n(N, d)), float(mu_n(N, d))
    sN = (np.sqrt(N) + np.sqrt(d)) ** 2 + 1
    kapN = sN / N

    # --- smaller positive root of H_N, i.e. of  k(s + q lam)^2 - A lam = 0 ---
    k = 2 * sigma2 * B * cN
    a2, b1, c0 = k * q * q, 2 * k * sN * q - A, k * sN * sN
    disc = b1 * b1 - 4 * a2 * c0
    if disc <= 0 or -b1 <= 0:
        return False, {"reason": "H_N has no two positive roots"}
    ell = 2 * c0 / (-b1 + np.sqrt(disc))          # stable form of the small root

    # --- localization (4.12) ------------------------------------------------
    lhs = A / (q * q * (kapN + 1) ** 2)
    loc1 = 2 * lam_inf < ell < N / q
    loc2 = lhs > 2 * sigma2 * (B / q) * N * cN
    loc3 = lhs > sigma2 * d / (N - d - 1)

    # --- proxy accuracy (4.13): minimise Psi_N over [2 lam_inf, ell] --------
    E_G = 3 * sigma2 * q ** 2 * lam_inf ** 2 + 2 * q * A * lam_inf ** 3
    rho = muN / cN
    Psi = lambda l: A * (l - lam_inf) ** 2 - rho * (2 * q * A * l ** 3 + E_G)
    pts = [2 * lam_inf, ell]
    # interior stationary points solve 3 q rho lam^2 - lam + lam_inf = 0
    disc_s = 1 - 12 * q * rho * lam_inf
    if disc_s > 0:
        r = np.sqrt(disc_s)
        pts += [x for x in ((1 - r) / (6 * q * rho), (1 + r) / (6 * q * rho))
                if 2 * lam_inf <= x <= ell]
    minPsi = min(Psi(x) for x in pts)

    # --- gap dominance (4.14) ----------------------------------------------
    DN = float(c_n(N, d) - c_n(N + 1, d))
    dOLS = sigma2 * d / ((N - d - 1) * (N - d))
    K_G = sigma2 ** 2 * B ** 2 / A
    C_G = 18 * q * A * lam_inf ** 3 + 3 * sigma2 * q ** 2 * lam_inf ** 2
    gap1, gap2 = K_G * DN <= 0.5 * dOLS, C_G * muN <= 0.25 * dOLS

    diag = {"ell_N": ell, "min_Psi_N": minPsi, "K_G D_N / Delta": K_G * DN / dOLS,
            "C_G mu_N / Delta": C_G * muN / dOLS, "lam_inf": lam_inf,
            "loc": (loc1, loc2, loc3), "proxy": minPsi > 0, "gap": (gap1, gap2)}
    ok = loc1 and loc2 and loc3 and minPsi > 0 and gap1 and gap2
    if verbose:
        print(f"    N={N}: loc={diag['loc']} proxy={diag['proxy']} gap={diag['gap']}")
    return ok, diag


def certified_onset(d, sigma2, A, B, q, limit=SEARCH_LIMIT):
    """Smallest N passing the certificate; persistence licenses doubling+bisection."""
    lo = d + 6
    if check(lo, d, sigma2, A, B, q)[0]:
        return lo
    hi = lo
    while hi <= limit:
        hi *= 2
        if check(hi, d, sigma2, A, B, q)[0]:
            break
    else:
        return None
    lo = hi // 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if check(mid, d, sigma2, A, B, q)[0]:
            hi = mid
        else:
            lo = mid
    return hi


# --- Corollary 4.6: dimension-uniform multiplier C_star, eqs. (C.3)-(C.8) ----

def C_star(s_lo, s_hi, al_lo, al_hi, chi_hi, limit=10 ** 7):
    """Smallest admissible onset multiplier for a regular problem family."""
    L_plus = s_hi / al_lo
    K_Psi = 56 * chi_hi * L_plus + 3 * s_hi * chi_hi ** 2 / al_lo
    K_E = 18 * chi_hi * al_hi * L_plus ** 3 + 3 * s_hi * chi_hi ** 2 * L_plus ** 2

    def admissible(C):
        kap = 1 + 2 / np.sqrt(C) + 2 / C
        om = (1 - 1 / C) * (1 - 2 / C) * (1 - 4 / C)
        Phi = (kap + 3 * chi_hi * L_plus / C) ** 2 / om
        rhs = al_lo / (chi_hi ** 2 * (kap + 1) ** 2)
        return (C > 3 * chi_hi * L_plus and Phi < 1.5
                and 4 * s_hi / C < rhs and s_hi / (C - 2) < rhs
                and 3 * K_Psi / C < 1
                and 64 * al_hi * L_plus ** 2 / (s_lo * C) <= 0.5
                and 4 * K_E / (s_lo * C) <= 0.25)

    C = 12
    while C <= limit:
        if admissible(C):
            return C
        C += 1
    return None
