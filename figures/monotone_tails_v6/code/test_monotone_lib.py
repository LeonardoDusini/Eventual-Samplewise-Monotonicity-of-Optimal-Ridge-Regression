"""Correctness checks for monotone_lib under general Sigma and general G."""
import numpy as np
import monotone_lib as ml

rng = np.random.default_rng(0)
d = 5


def toeplitz(rho, d=d):
    i = np.arange(d)
    return rho ** np.abs(i[:, None] - i[None, :])


SIGMAS = [("I", np.eye(d)),
          ("toeplitz .9", toeplitz(0.9)),
          ("illcond", np.diag(np.geomspace(1., 2500., d))),
          ("het-toep", np.diag(np.geomspace(1., 100., d)) ** 0.5
           @ toeplitz(0.9) @ np.diag(np.geomspace(1., 100., d)) ** 0.5)]
GEOMS = [("I", np.eye(d)),
         ("spike", np.diag([1000., 1, 1, 1, 1])),
         ("graded", np.diag(np.geomspace(1., 1000., d)))]
BETAS = [np.eye(d)[0], np.ones(d) / np.sqrt(d), np.array([.2, -.7, .1, .5, -.4])]

print("1. conditional excess risk vs direct matrix computation (general Sigma, G)")
for n in (2, 5, 9, 20):
    for sname, Sig in SIGMAS:
        for gname, G in GEOMS:
            for beta in BETAS:
                for sig2 in (0.25, 1.0, 4.0):
                    pr = ml.Problem(Sig, G, beta, sig2)
                    W = ml.wishart_batch(rng, n, d, 200)
                    s, R, w, O = ml.summary(W, pr.Qh, pr.Qh_inv, pr.Qinv, pr.theta)
                    # direct: work in original coordinates with A = Sigma^{1/2} W Sigma^{1/2}
                    A = pr.Sh @ W @ pr.Sh
                    for lam in (1e-3, 0.05, 3.0, 100.0):
                        fast = ml.risk_at(s, R, w, lam, sig2)
                        Mi = np.linalg.inv(A + lam * G)
                        bv = -lam * np.einsum('bij,j->bi', Mi, G @ beta)
                        bias = np.einsum('bi,ij,bj->b', bv, Sig, bv)
                        var = np.trace(Sig @ Mi @ A @ Mi, axis1=1, axis2=2)
                        slow = bias + sig2 * var
                        rel = np.abs(fast - slow).max() / np.abs(slow).max()
                        # Both routes lose precision as A + lambda G becomes
                        # ill-conditioned (empirically ~cond x 1e-12); the exact
                        # rational check below pins down the truth where it bites.
                        cond = np.median(np.linalg.cond(A + lam * G))
                        assert rel < max(1e-10, 1e-11 * cond), (n, sname, gname, lam, rel, cond)
print(f"   OK for 4 n x {len(SIGMAS)} Sigma x {len(GEOMS)} G x 3 beta x 3 sigma^2 x 4 lambda\n")

print("1b. exact rational reference in the worst-conditioned corner")
from fractions import Fraction as Fr

def _inv_exact(M):
    m = len(M)
    a = [row[:] + [Fr(int(i == j)) for j in range(m)] for i, row in enumerate(M)]
    for c in range(m):
        piv = next(r for r in range(c, m) if a[r][c] != 0)
        a[c], a[piv] = a[piv], a[c]
        pv = a[c][c]
        a[c] = [x / pv for x in a[c]]
        for r in range(m):
            if r != c and a[r][c] != 0:
                f = a[r][c]
                a[r] = [x - f * y for x, y in zip(a[r], a[c])]
    return [row[m:] for row in a]


def _exact_risk(A, G, Sig, beta, lam, sig2):
    F2 = lambda X: [[Fr(x) for x in row] for row in X]
    mul = lambda X, Y: [[sum(X[i][k] * Y[k][j] for k in range(len(Y)))
                         for j in range(len(Y[0]))] for i in range(len(X))]
    Af, Gf, Sf, Lf = F2(A), F2(G), F2(Sig), Fr(lam)
    M = [[Af[i][j] + Lf * Gf[i][j] for j in range(d)] for i in range(d)]
    Mif = _inv_exact(M)
    bf = [Fr(x) for x in beta]
    Gb = [sum(Gf[i][k] * bf[k] for k in range(d)) for i in range(d)]
    bv = [-Lf * sum(Mif[i][k] * Gb[k] for k in range(d)) for i in range(d)]
    bias = sum(bv[i] * Sf[i][j] * bv[j] for i in range(d) for j in range(d))
    T = mul(mul(mul(Sf, Mif), Af), Mif)
    return float(bias + Fr(sig2) * sum(T[i][i] for i in range(d)))

# n >> d with a well-conditioned M: the spectral route should be near machine exact
prc = ml.Problem(np.diag(np.geomspace(1., 2500., d)), np.eye(d), BETAS[1], 1.0)
for n in (20, 2000):
    W1, W2 = ml.nested_pair(np.random.default_rng(1), n, d, 8)
    A1 = prc.Sh @ W1 @ prc.Sh
    A2 = prc.Sh @ W2 @ prc.Sh
    lam = prc.lam_inf
    f1 = ml.risk_at(*ml.summary(W1, prc.Qh, prc.Qh_inv, prc.Qinv, prc.theta)[:3], lam, 1.0)
    f2 = ml.risk_at(*ml.summary(W2, prc.Qh, prc.Qh_inv, prc.Qinv, prc.theta)[:3], lam, 1.0)
    e1 = np.array([_exact_risk(A1[b], np.eye(d), prc.Sigma, prc.beta, lam, 1.0) for b in range(8)])
    e2 = np.array([_exact_risk(A2[b], np.eye(d), prc.Sigma, prc.beta, lam, 1.0) for b in range(8)])
    rel = np.abs(f1 - e1).max() / np.abs(e1).max()
    grel = np.abs((f1 - f2) - (e1 - e2)).max() / np.abs(e1 - e2).mean()
    print(f"   n={n:5d}: risk rel err {rel:.2e}, paired-gap rel err {grel:.2e}")
    assert rel < 1e-12 and grel < 1e-8, (n, rel, grel)
print()

print("2. dropout geometry: whitened Q_n equals Sigma^{-1/2} diag(X^T X) Sigma^{-1/2}")
for sname, Sig in SIGMAS:
    pr = ml.Problem(Sig, np.eye(d), BETAS[1], 1.0)
    n, b = 12, 500
    r = np.random.default_rng(3)
    X = r.multivariate_normal(np.zeros(d), Sig, size=(b, n))
    A = np.einsum('bni,bnj->bij', X, X)
    W = pr.Sh_inv @ A @ pr.Sh_inv
    Qn = ml.dropout_geometry(pr, W)
    Dg = np.zeros_like(A); i = np.arange(d); Dg[:, i, i] = np.einsum('bii->bi', A)
    assert np.abs(Qn - pr.Sh_inv @ Dg @ pr.Sh_inv).max() < 1e-8 * np.abs(Qn).max()
print("   OK\n")

print("3. zero-estimator endpoint equals beta^T Sigma beta")
for sname, Sig in SIGMAS:
    pr = ml.Problem(Sig, np.eye(d), BETAS[2], 1.0)
    assert abs(pr.theta_sq - float(BETAS[2] @ Sig @ BETAS[2])) < 1e-10
    W = ml.wishart_batch(rng, 30, d, 2000)
    s, R, w, _ = ml.summary(W, pr.Qh, pr.Qh_inv, pr.Qinv, pr.theta)
    huge = ml.risk_at(s, R, w, 1e12, 1.0).mean()
    assert abs(huge - pr.theta_sq) / pr.theta_sq < 1e-6, (sname, huge, pr.theta_sq)
print("   OK\n")

print("4. GCV reduced criterion vs the direct definition (general Sigma, G)")
n, ns = 15, 300
for sname, Sig in SIGMAS[:3]:
    for gname, G in GEOMS[:2]:
        pr = ml.Problem(Sig, G, BETAS[1], 1.0)
        r = np.random.default_rng(9)
        X = r.multivariate_normal(np.zeros(d), Sig, size=(ns, n))
        y = np.einsum('bni,i->bn', X, pr.beta) + r.standard_normal((ns, n))
        A = np.einsum('bni,bnj->bij', X, X)
        W = pr.Sh_inv @ A @ pr.Sh_inv
        Z = np.einsum('bni,ij->bnj', X, pr.Sh_inv)
        Zty = np.einsum('bni,bn->bi', Z, y)
        th = np.linalg.solve(W, Zty[..., None])[..., 0]
        An = (y ** 2).sum(1) - np.einsum('bi,bi->b', Zty, th)
        s, R, w, O = ml.summary(W, pr.Qh, pr.Qh_inv, pr.Qinv, pr.theta)
        eta = np.einsum('bji,bj->bi', O, np.einsum('ij,bj->bi', pr.Qh, th))
        for lam in (1e-3, 0.05, 3.0):
            Bn = (s * eta ** 2 / (s + lam) ** 2).sum(1)
            tn = (1 / (s + lam)).sum(1)
            red = n * (An + lam ** 2 * Bn) / (n - d + lam * tn) ** 2
            Mi = np.linalg.inv(A + lam * G)
            L = np.einsum('bni,bij,bmj->bnm', X, Mi, X)
            resid = y - np.einsum('bnm,bm->bn', L, y)
            direct = (resid ** 2).sum(1) / n / (1 - np.trace(L, axis1=1, axis2=2) / n) ** 2
            assert np.abs(red - direct).max() / np.abs(direct).max() < 1e-8, (sname, gname, lam)
            # realised risk at that lambda
            u = (s / (s + lam)) * eta - w
            fast = np.einsum('bi,bij,bj->b', u, R, u)
            bh = np.einsum('bij,bj->bi', Mi, np.einsum('bni,bn->bi', X, y))
            slow = np.einsum('bi,ij,bj->b', bh - pr.beta, Sig, bh - pr.beta)
            assert np.abs(fast - slow).max() / np.abs(slow).max() < 1e-7
print("   OK\n")

print("5. exact OLS law: E||theta~-theta||^2 = sigma^2 d/(n-d-1),  E A_n = sigma^2 (n-d)")
n = 20
for sname, Sig in SIGMAS[:2]:
    pr = ml.Problem(Sig, np.eye(d), BETAS[1], 2.0)
    r = np.random.default_rng(41)
    W = ml.wishart_batch(r, n, d, 400_000)
    th, An = ml.sample_ols(r, W, pr.theta, pr.sigma2, n, d)
    print(f"   {sname:12s} {((th-pr.theta)**2).sum(1).mean():.5f} vs "
          f"{pr.sigma2*d/(n-d-1):.5f} ;  {An.mean():.3f} vs {pr.sigma2*(n-d):.3f}")
print()

print("6. second-order constants vs the draft, general Sigma and G")
print(f"   {'Sigma':12s} {'G':7s} {'beta':6s} {'s2':>5s} {'ridge c':>10s} {'pred':>10s}"
      f" {'lam*':>9s} {'pred':>9s} {'n rho':>8s} {'pred':>8s}")
n = 400
for sname, Sig in SIGMAS:
    for gname, G in GEOMS[:2]:
        for bn, beta in (("e1", BETAS[0]), ("ones", BETAS[1])):
            for sig2 in (1.0,):
                pr = ml.Problem(Sig, G, beta, sig2)
                pred = sig2 * d * (d + 1) - sig2 ** 2 * pr.B_G ** 2 / pr.A_G
                o = ml.oracle_curve_point(np.random.default_rng(abs(hash((sname, gname, bn))) % 2**31),
                                          n, pr, 150_000, methods=("ridge", "dropout"))
                ch = (o["ridge"][0] - sig2 * d / n) * n * n
                print(f"   {sname:12s} {gname:7s} {bn:6s} {sig2:5.2f} {ch:10.2f} {pred:10.2f}"
                      f" {o['ridge'][2]:9.5f} {pr.lam_inf:9.5f}"
                      f" {n*o['dropout'][2]:8.3f} {pr.lam_drop:8.3f}")
