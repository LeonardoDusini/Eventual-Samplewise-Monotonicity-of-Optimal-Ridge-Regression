# Ill-conditioned `Σ` — correctness check

Output of `../code/check_illcond.py`, run 2026-09-24. **9/9 assertions passed.**

This case has looked wrong twice, for two different drawing reasons, and been
correct both times:

- in **v1** the adjacent decrement appeared to dive negative below `n = 11` — it
  was exactly zero, and matplotlib was bridging the dropped points;
- in **v3** the penalty appeared to start at `n = 11` with a second asymptote
  above it — that was `λ*_n = ∞` pressed against the top edge, because a log
  axis has nowhere to put it. v4 gives `∞` a labelled row.

Both were artefacts of a logarithmic axis. The numbers below are what is
actually there, and they have not changed across v1–v4.

Everything the figure pipeline reports about this case comes through the
whitened, analytically-integrated risk formula in `monotone_lib.py`. Each check
below compares it against a reference that shares no code with it:

| # | check | reference |
|---|---|---|
| 1 | excess risk at assorted `(n, λ)` | brute force: sample `X` and `ε`, form `β̂ = (XᵀX + λG)⁻¹Xᵀy`, average `(β̂−β)ᵀΣ(β̂−β)` |
| 2 | `λ → ∞` endpoint | the constant `βᵀΣβ` |
| 3 | `λ → 0` endpoint | the exact identity `σ²d/(n−d−1)`, which holds for every `Σ` |
| 4 | "no finite `λ` beats `β̂ = 0` for `n ≤ 10`" | a 241-point `λ` grid with a Monte Carlo error bar on the margin |
| 5 | the decrement where both endpoints are `λ = ∞` | bitwise comparison against `0.0` |
| 6 | large-`n` limits | `σ²d` and `λ_∞ = σ²B_G/A_G` |

## What the numbers say

**The decrement is not negative — it is exactly zero** (check 5). Where the
oracle picks `λ = ∞` at both `n` and `n+1`, both risks are the same
deterministic constant `βᵀΣβ`, so every replicate differences to bitwise `0.0`
and the standard error is `0.0` too. It is a structural zero, not a small noisy
number.

**`λ*` does not "start" at `n ≈ 10` — it is `∞` below that** (check 4), and not
because `β̂ = 0` wins by a margin. No finite `λ` beats it at all: the best
finite-`λ` risk stays *above* `βᵀΣβ = 1` for every `n ≤ 10`, approaching it only
from above as `λ → ∞` (the margins are `+3.1e-5` at `n = 3` rising to `+1.0e-4`
at `n = 10`). At `n = 11` the margin flips hard, to `−0.103 ± 0.001`.

Why `n = 11` and not somewhere else: the `λ → 0` end of the path has excess risk
exactly `σ²d/(n−d−1)`, which falls to `βᵀΣβ = 1` at

```
n = d + 1 + σ²d/(βᵀΣβ) = 5 + 1 + 5 = 11,
```

and check 3 measures the simulated OLS risk at `n = 11` as `0.9999 ± 0.0015`. So
for this case the first sample size at which *some* penalty beats the zero
estimator is the same one at which the *unpenalised* estimator does. That is an
observation about this case, not a theorem — nothing forces the interior optimum
and the `λ → 0` endpoint to cross the threshold together — but it lands exactly.

**The mechanism.** The signal sits in the lowest-variance direction of `Σ` while
the risk is measured in the `Σ` metric, so the variance the estimator must pay
for carries `tr(Σ) = 2911.6` while the entire signal is worth `βᵀΣβ = 1`.
Shrinking hard enough to control that variance also erases the signal.

## Full output

```
Correctness check: Sigma ill-conditioned, G = I, beta = e_1
  diag(Sigma)      = [1.00000000e+00 7.07106781e+00 5.00000000e+01 3.53553391e+02
 2.50000000e+03]
  cond(Sigma)      = 2500.0
  tr(Sigma)        = 2911.6245
  beta             = [1. 0. 0. 0. 0.]
  beta' Sigma beta = 1.000000   (the lambda = inf risk)
  A_G = ||Q theta||^2 = 1.000000,  B_G = tr(Q) = 1.164650
  lambda_inf       = 1.164650

1. brute force vs the whitened formula  (excess risk, Sigma metric)
    n     lambda    brute force   +/-1.96SE       pipeline       z
    6    0.05000       8.207414    0.206568       8.020175   +1.74
    6    1.16465       3.713326    0.047147       3.692219   +0.86
    6   20.00000       2.825723    0.021957       2.830177   -0.39
    6  500.00000       1.728923    0.007521       1.722959   +1.52
   11    0.05000       0.988929    0.008915       0.989139   -0.05
   11    1.16465       0.890169    0.007138       0.896757   -1.79
   11   20.00000       1.339500    0.006293       1.338728   +0.24
   11  500.00000       1.405753    0.003759       1.406691   -0.48
   25    0.05000       0.263286    0.001574       0.262768   +0.64
   25    1.16465       0.256479    0.001516       0.258350   -2.41
   25   20.00000       0.493653    0.001951       0.497055   -3.37
   25  500.00000       1.126282    0.001505       1.126498   -0.28
  120    0.05000       0.043717    0.000228       0.043849   -1.13
  120    1.16465       0.043815    0.000227       0.043747   +0.59
  120   20.00000       0.064059    0.000298       0.064022   +0.24
  120  500.00000       0.705394    0.000447       0.705113   +1.19
  [PASS] brute force agrees with the whitened formula
         worst |z| over 16 (n, lambda) pairs = 3.37  (< 4)

2. lambda -> infinity endpoint  (the zero estimator)
  [PASS] risk at lambda = 1e12 equals beta' Sigma beta
         beta' Sigma beta = 1.0000000000;  risk(1e12) = 1.0000000000;  |diff| = 2.196e-11
  [PASS] pr.theta_sq is that same constant
         pr.theta_sq = 1.000000000000

3. lambda -> 0 endpoint  (OLS: exact identity sigma^2 d/(n-d-1))
    n      simulated   +/-1.96SE   s2 d/(n-d-1)       z
    8       2.545954    0.100007       2.500000   +0.90
   11       0.999900    0.001455       1.000000   -0.13
   25       0.263224    0.000137       0.263158   +0.94
  120       0.043849    0.000008       0.043860   -2.48
  [PASS] OLS endpoint matches the exact identity
         worst |z| = 2.48  (< 4).  Holds for every Sigma, so it also checks the Sigma metric is applied correctly

4. is the zero estimator really unbeatable for n <= 10?
    n  best finite-lam risk   +/-1.96SE   margin vs 1   beaten?
    3              1.000031    0.000000     +0.000031     False
    4              1.000041    0.000000     +0.000041     False
    5              1.000052    0.000000     +0.000052     False
    6              1.000062    0.000000     +0.000062     False
    7              1.000071    0.000000     +0.000071     False
    8              1.000081    0.000000     +0.000081     False
    9              1.000091    0.000000     +0.000091     False
   10              1.000100    0.000000     +0.000100     False
   11              0.896662    0.001014     -0.103338      True
   12              0.766373    0.000782     -0.233627      True
   13              0.666931    0.000623     -0.333069      True
   14              0.590290    0.000506     -0.409710      True
   15              0.529731    0.000424     -0.470269      True
  [PASS] no finite lambda beats the zero estimator below n = 11, one does at 11
         first n where the best finite-lambda risk is significantly below beta' Sigma beta = 1 is n = 11  (expected 11)

5. the adjacent decrement where both n and n+1 tune to lambda = inf
  n =  2:  r_n - r_(n+1) = np.float64(0.0),  SE = np.float64(0.0)
  n =  5:  r_n - r_(n+1) = np.float64(0.0),  SE = np.float64(0.0)
  n =  9:  r_n - r_(n+1) = np.float64(0.0),  SE = np.float64(0.0)
  [PASS] decrement is bitwise zero there, so never negative
         both risks are the same deterministic constant beta' Sigma beta, so every replicate differences to exactly 0.0
  [PASS] decrement is significantly positive at n = 11
         r_11 - r_12 = 0.130596 +/- 0.00049   (lambda*_11 = 1.3641, lambda*_12 = 1.3175)

6. large-n limits  (Theorem 4.1 / eq. 4.2)
     n   n r_n / (s2 d)    lambda*_n   lambda*_n/lam_inf
   100           1.0606      1.17028              1.0048
   300           1.0195      1.16645              1.0015
  1000           1.0057      1.16515              1.0004
  [PASS] n r_n -> sigma^2 d
         at n = 1000:  n r_n / (sigma^2 d) = 1.0057  (target 1)
  [PASS] lambda*_n -> lambda_inf
         at n = 1000:  lambda*_n / lambda_inf = 1.0004  (lambda_inf = sigma^2 B_G/A_G = 1.164650)

9/9 checks passed.
```
