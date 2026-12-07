"""Check the case palette against the computable accessibility gates.

The figures carry no per-case legend, so colour (backed by marker shape) is how
a reader tells five series apart.  That makes the palette load-bearing, and the
numbers PARAMETERS.md quotes for it should be reproducible rather than asserted.
This script recomputes them from `case_palette.py`.

What is checked, per *figure* rather than over all ten cases at once -- no figure
shows more than five, so the gates apply to each figure's own colour set:

  lightness band   OKLCH L inside the mode's band
  chroma floor     OKLCH C >= 0.10 (below it a hue reads as grey)
  CVD separation   OKLab dE x100 between every pair under simulated protanopia
                   and deuteranopia (the worse of the two); target >= 8
  normal vision    the same dE unsimulated; hard floor 15
  contrast         WCAG ratio against the chart surface; < 3:1 obliges a visible
                   label, which `legend.png` supplies
  markers          distinct within every figure -- the non-colour channel that
                   discharges the contrast warning

The CVD transforms are Machado, Oliveira & Fernandes (2009) at severity 1.0.
All pairs are compared, not just adjacent ones: these are overlapping line
series, so any two can end up side by side.

Run:  python3 validate_palette.py          (exit 0 iff every gate passes)
"""

import itertools
import math
import sys

from case_palette import CASE_COLOR, CASE_MARKER, CASE_SHORT, G_FAMILY

BAND = {"light": (0.43, 0.77), "dark": (0.48, 0.67)}    # OKLCH L
CHROMA_FLOOR = 0.10
CVD_TARGET, CVD_FLOOR = 8.0, 6.0
NORMAL_FLOOR = 15.0
CONTRAST_MIN = 3.0
SURFACE = {"light": "#fcfcfb", "dark": "#1a1a19"}

# Figures whose colours are deliberately grouped: pairs inside a family are
# meant to look alike, so they get a lower floor (still tellable apart), and
# the usual gates apply only between families.
FAMILIES = {"ridge_G_general.png": G_FAMILY}
FAMILY_NORMAL_FLOOR, FAMILY_CVD_FLOOR = 8.0, 5.0

MACHADO = {
    "protan": [[0.152286, 1.052583, -0.204868],
               [0.114503, 0.786281, 0.099216],
               [-0.003882, -0.048116, 1.051998]],
    "deutan": [[0.367322, 0.860646, -0.227968],
               [0.280085, 0.672501, 0.047413],
               [-0.011820, 0.042940, 0.968881]],
}

# Which case keys appear together in which figure.
FIGURES = {
    "ridge_G_identity.png": [
        ("I", "I", "ones"), ("toep", "-", "e1"), ("ill", "-", "e1")],
    "ridge_G_general.png": [
        ("I", "I", "ones"), ("I", "spike", "ones"), ("het", "-", "ones"),
        ("toep", "spike", "ones"), ("ill", "graded", "ones"),
        ("ill", "revgraded", "ones")],
    "gcv_risk.png": [
        ("I", "I", "ones"), ("I", "spike", "ones"), ("toep", "-", "e1"),
        ("ill", "-", "e1"), ("het", "-", "ones")],
    "dropout_*.png": [
        ("I", "I", "ones"), ("toep", "-", "ones"), ("ill", "-", "ones"),
        ("het", "-", "ones"), ("toep", "-", "e1")],
    "conjecture_*.png": [
        ("I", "spike", "e1"), ("I", "spike", "ones"), ("I", "graded", "ones"),
        ("I", "I", "e1")],
}


def _s2lin(c):
    return c / 12.92 if c <= 0.04045 else ((c + 0.055) / 1.055) ** 2.4


def lin(h):
    h = h.strip().lstrip("#")
    return [_s2lin(int(h[i:i + 2], 16) / 255) for i in (0, 2, 4)]


def contrast(a, b):
    def lum(h):
        r, g, bb = lin(h)
        return 0.2126 * r + 0.7152 * g + 0.0722 * bb
    hi, lo = sorted((lum(a), lum(b)), reverse=True)
    return (hi + 0.05) / (lo + 0.05)


def oklab_from_lin(rgb):
    r, g, b = rgb
    l = (0.4122214708 * r + 0.5363325363 * g + 0.0514459929 * b) ** (1 / 3)
    m = (0.2119034982 * r + 0.6806995451 * g + 0.1073969566 * b) ** (1 / 3)
    s = (0.0883024619 * r + 0.2817188376 * g + 0.6299787005 * b) ** (1 / 3)
    return (0.2104542553 * l + 0.7936177850 * m - 0.0040720468 * s,
            1.9779984951 * l - 2.4285922050 * m + 0.4505937099 * s,
            0.0259040371 * l + 0.7827717662 * m - 0.8086757660 * s)


def oklch(h):
    L, a, b = oklab_from_lin(lin(h))
    return L, math.hypot(a, b)


def simulate(h, kind):
    r, g, b = lin(h)
    M = MACHADO[kind]
    return [min(1.0, max(0.0, M[i][0] * r + M[i][1] * g + M[i][2] * b))
            for i in range(3)]


def delta_e(h1, h2, kind=None):
    a = oklab_from_lin(simulate(h1, kind) if kind else lin(h1))
    b = oklab_from_lin(simulate(h2, kind) if kind else lin(h2))
    return 100 * math.dist(a, b)


def check_figure(name, keys, mode="light"):
    palette = [CASE_COLOR[k] for k in keys]
    surface = SURFACE[mode]
    lo, hi = BAND[mode]
    ok = True
    print(f"\n=== {name}   ({len(keys)} cases, all pairs, {mode}) ===")

    off = [(c, round(oklch(c)[0], 3)) for c in palette
           if not (lo <= oklch(c)[0] <= hi)]
    ok &= not off
    print(f"  {'PASS' if not off else 'FAIL'}  lightness band   "
          + (f"outside L {lo}-{hi}: {off}" if off else f"all inside L {lo}-{hi}"))

    lowc = [(c, round(oklch(c)[1], 3)) for c in palette
            if oklch(c)[1] < CHROMA_FLOOR]
    ok &= not lowc
    print(f"  {'PASS' if not lowc else 'FAIL'}  chroma floor     "
          + (f"below {CHROMA_FLOOR}: {lowc}" if lowc else f"all >= {CHROMA_FLOOR}"))

    pairs = list(itertools.combinations(range(len(palette)), 2))
    fam = FAMILIES.get(name)
    if fam:
        same = [(i, j) for i, j in pairs if fam[keys[i]] == fam[keys[j]]]
        pairs = [(i, j) for i, j in pairs if fam[keys[i]] != fam[keys[j]]]
        for i, j in same:
            dn = delta_e(palette[i], palette[j])
            dc = min(delta_e(palette[i], palette[j], "protan"),
                     delta_e(palette[i], palette[j], "deutan"))
            good = dn >= FAMILY_NORMAL_FLOOR and dc >= FAMILY_CVD_FLOOR
            ok &= good
            print(f"  {'PASS' if good else 'FAIL'}  same-G family   "
                  f"{CASE_SHORT[keys[i]]!r} vs {CASE_SHORT[keys[j]]!r}: "
                  f"dE {dn:.1f} (>= {FAMILY_NORMAL_FLOOR}), CVD {dc:.1f} "
                  f"(>= {FAMILY_CVD_FLOOR})")

    worst, wp = math.inf, None
    for i, j in pairs:
        d = min(delta_e(palette[i], palette[j], "protan"),
                delta_e(palette[i], palette[j], "deutan"))
        if d < worst:
            worst, wp = d, (keys[i], keys[j])
    verdict = ("PASS" if worst >= CVD_TARGET
               else "WARN" if worst >= CVD_FLOOR else "FAIL")
    ok &= worst >= CVD_FLOOR
    print(f"  {verdict}  CVD separation   worst dE = {worst:.1f} "
          f"(target >= {CVD_TARGET}) between {CASE_SHORT[wp[0]]!r} and "
          f"{CASE_SHORT[wp[1]]!r}")

    worst, wp = math.inf, None
    for i, j in pairs:
        d = delta_e(palette[i], palette[j])
        if d < worst:
            worst, wp = d, (keys[i], keys[j])
    ok &= worst >= NORMAL_FLOOR
    print(f"  {'PASS' if worst >= NORMAL_FLOOR else 'FAIL'}  normal vision    "
          f"worst dE = {worst:.1f} (floor {NORMAL_FLOOR})")

    low = [(c, round(contrast(c, surface), 2)) for c in palette
           if contrast(c, surface) < CONTRAST_MIN]
    print(f"  {'PASS' if not low else 'WARN'}  contrast         "
          + (f"below {CONTRAST_MIN}:1 vs {surface}: {low}"
             if low else f"all >= {CONTRAST_MIN}:1 vs {surface}"))

    marks = [CASE_MARKER[k] for k in keys]
    distinct = len(set(marks)) == len(marks)
    ok &= distinct
    print(f"  {'PASS' if distinct else 'FAIL'}  markers          {marks}")
    return ok


def main():
    print("Case palette gates, recomputed from case_palette.py")
    print("A contrast WARN is discharged by the per-case markers and by "
          "legend.png\nbeing a visible labelled key -- identity is never "
          "colour-alone here.")
    ok = all([check_figure(n, k) for n, k in FIGURES.items()])
    seen = {k for ks in FIGURES.values() for k in ks}
    missing = set(CASE_COLOR) - seen
    if missing:
        print(f"\n  NOTE: registry entries in no figure: {sorted(missing)}")
    print(f"\n{'ALL GATES PASS' if ok else 'GATE FAILURE'}")
    raise SystemExit(0 if ok else 1)


if __name__ == "__main__":
    main()
