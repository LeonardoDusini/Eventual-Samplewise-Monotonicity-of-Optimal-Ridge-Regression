"""One colour per case, shared by every figure in this folder.

The v1 figures coloured curves by their position in a per-method case list, so
"Sigma ill-conditioned" was slot 3 among the ridge cases and slot 2 among the
dropout ones and came out a different colour in each figure.  Here a case is
identified by *what it is* -- the triple (Sigma, penalty geometry, beta) -- and
that identity carries its colour into every figure it appears in.  The blue
curve is the same problem in `ridge_risk.png` and in `dropout_risk.png`.

Ten distinct case identities appear across the three figure families:

    family            figures                              cases
    Sigma-varying     ridge_*.png, gcv_risk.png            5
    dropout           dropout_*.png                        5   (3 shared with ridge)
    reduced conj.     conjecture_*.png                     4   (1 shared with ridge)

No figure shows more than five at once, so the accessibility gates are applied
to each *figure's* colour set rather than to all ten together.  The assignment
below was chosen by search over a candidate pool to maximise the worst pair
separation within every figure, and each of the three sets clears, on the
all-pairs list:

    CVD separation (OKLab dE x100, min over protan/deutan, target >= 8)
        ridge/gcv 11.9      dropout 13.0      conjecture 13.7
    normal vision (OKLab dE x100, hard floor 15)
        ridge/gcv 16.3      dropout 16.3      conjecture 16.3

Three hues sit below 3:1 contrast on a white surface, so the relief rule
applies.  Identity is never colour-alone here: every case also carries its own
marker shape (CASE_MARKER below), and `legend.png` is a visible, labelled key.
That is what lets the figures themselves drop the per-case legend and keep only
the asymptotic-limit entry.
"""

INK = "#0b0b0b"      # primary text
RULE = "#52514e"     # secondary text, theorem guides, zero lines
GRID = "#c9c8c4"

# case key -> colour.  Keys are (Sigma tag, geometry tag, beta tag); the
# geometry tag is "-" wherever the geometry is not a free parameter of the case
# (dropout, whose penalty is the data-determined diag(X^T X)).
CASE_COLOR = {
    # -- appear in the ridge / GCV figures -----------------------------------
    ("I",    "I",      "ones"): "#2a78d6",   # blue     also dropout case 1
    ("I",    "spike",  "ones"): "#c2185b",   # rose     also conjecture case 2
    ("toep", "-",      "e1"):   "#e87ba4",   # magenta  also dropout case 5
    ("ill",  "-",      "e1"):   "#5aa02c",   # lime
    ("het",  "-",      "ones"): "#4a3aa7",   # violet   also dropout case 4
    # -- ridge, Sigma != I and G != I (ridge_G_general.png) --------------------
    # Coloured by G family there: G spike = reds (rose + this light rose),
    # G graded = violets (violet + this indigo), reverse graded = ochre.
    # Only these three were recoloured; the shared cases keep their colours,
    # so they still match every other figure.
    ("toep", "spike",  "ones"): "#ec6a8c",   # light rose   (G spike family)
    ("ill",  "graded", "ones"): "#2406ea",   # indigo       (G graded family)
    ("ill",  "revgraded", "ones"): "#b8812e",  # ochre      (G reverse graded)
    # -- dropout-only ---------------------------------------------------------
    ("toep", "-",      "ones"): "#eda100",   # yellow
    ("ill",  "-",      "ones"): "#b5561b",   # rust
    # -- conjecture-only (Sigma = I throughout; the geometry Q is what varies) -
    ("I",    "spike",  "e1"):   "#8e44ad",   # purple
    ("I",    "graded", "ones"): "#00a3c4",   # cyan
    ("I",    "I",      "e1"):   "#eb6834",   # orange
}

# case key -> marker.  A second, non-colour channel for the same identity, so a
# reader who cannot separate two hues can still separate two series, and so a
# curve stays identifiable in greyscale print.
CASE_MARKER = {
    ("I",    "I",      "ones"): "o",
    ("I",    "spike",  "ones"): "s",
    ("toep", "-",      "e1"):   "^",
    ("ill",  "-",      "e1"):   "D",
    ("het",  "-",      "ones"): "v",
    ("toep", "spike",  "ones"): "h",
    ("ill",  "graded", "ones"): "p",
    ("ill",  "revgraded", "ones"): "*",
    ("toep", "-",      "ones"): "P",
    ("ill",  "-",      "ones"): "X",
    ("I",    "spike",  "e1"):   "o",
    ("I",    "graded", "ones"): "^",
    ("I",    "I",      "e1"):   "D",
}

# Human-readable case names for legend.png, in the same key space.
CASE_NAME = {
    ("I",    "I",      "ones"): r"$\Sigma=I$,  $G=I$,  $\beta=\mathbf{1}/\sqrt{d}$",
    ("I",    "spike",  "ones"): r"$\Sigma=I$,  $G$ spike,  $\beta=\mathbf{1}/\sqrt{d}$",
    ("toep", "-",      "e1"):   r"$\Sigma$ Toeplitz$(.9)$,  $\beta=e_1$",
    ("ill",  "-",      "e1"):   r"$\Sigma$ ill-cond.,  $\beta=e_1$",
    ("het",  "-",      "ones"): r"$\Sigma$ het.-Toeplitz,  $\beta=\mathbf{1}/\sqrt{d}$",
    ("toep", "spike",  "ones"): r"$\Sigma$ Toeplitz$(.9)$,  $G$ spike,  $\beta=\mathbf{1}/\sqrt{d}$",
    ("ill",  "graded", "ones"): r"$\Sigma$ ill-cond.,  $G$ graded,  $\beta=\mathbf{1}/\sqrt{d}$",
    ("ill",  "revgraded", "ones"): r"$\Sigma$ ill-cond.,  $G$ rev.-graded,  $\beta=\mathbf{1}/\sqrt{d}$",
    ("toep", "-",      "ones"): r"$\Sigma$ Toeplitz$(.9)$,  $\beta=\mathbf{1}/\sqrt{d}$",
    ("ill",  "-",      "ones"): r"$\Sigma$ ill-cond.,  $\beta=\mathbf{1}/\sqrt{d}$",
    ("I",    "spike",  "e1"):   r"spike $Q$,  $\beta=e_1$",
    ("I",    "graded", "ones"): r"graded $Q$,  $\beta=\mathbf{1}/\sqrt{d}$",
    ("I",    "I",      "e1"):   r"$Q=I$,  $\beta=e_1$",
}

# Where a shared case needs its per-figure geometry spelled out, legend.png
# appends this note instead of giving the case a second colour.
CASE_NOTE = {
    ("toep", "-", "e1"):   {"ridge": r"$G=I$"},
    ("ill",  "-", "e1"):   {"ridge": r"$G=I$"},
    ("het",  "-", "ones"): {"ridge": r"$G$ graded"},
}

# The conjecture figures fix Sigma = I and vary the geometry Q, so one shared
# case wants naming in Q language there rather than in (Sigma, G) language.
# Same key, same colour -- only the wording of the key entry changes.
CASE_NAME_CONJ = dict(CASE_NAME)
CASE_NAME_CONJ[("I", "spike", "ones")] = r"spike $Q$,  $\beta=\mathbf{1}/\sqrt{d}$"

# The non-identity-G ridge figure has to name every case's geometry, since that
# is what the figure varies.  Same keys, same colours.
CASE_NAME_RIDGE_G = dict(CASE_NAME)
CASE_NAME_RIDGE_G[("het", "-", "ones")] = (r"$\Sigma$ het.-Toeplitz,  $G$ graded,  "
                                           r"$\beta=\mathbf{1}/\sqrt{d}$")

# In ridge_G_identity.png G = I for every case, so no entry names G.
CASE_NAME_RIDGE_I = dict(CASE_NAME)
CASE_NAME_RIDGE_I[("I", "I", "ones")] = r"$\Sigma=I$,  $\beta=\mathbf{1}/\sqrt{d}$"

# G family of each case in ridge_G_general.png: same family, similar colour.
G_FAMILY = {
    ("I",    "I",         "ones"): "I",
    ("I",    "spike",     "ones"): "spike",
    ("toep", "spike",     "ones"): "spike",
    ("het",  "-",         "ones"): "graded",
    ("ill",  "graded",    "ones"): "graded",
    ("ill",  "revgraded", "ones"): "revgraded",
}

# Dropout has no free geometry at all, so its entries never name one.
CASE_NAME_DROP = dict(CASE_NAME)
CASE_NAME_DROP[("I", "I", "ones")] = r"$\Sigma=I$,  $\beta=\mathbf{1}/\sqrt{d}$"


# Short forms for the compact key: the long names do not fit a reduced legend.
CASE_SHORT = {
    ("I",    "I",      "ones"): r"$\Sigma=I$,  $G=I$",
    ("I",    "spike",  "ones"): r"$\Sigma=I$,  $G$ spike",
    ("toep", "-",      "e1"):   r"Toeplitz$(.9)$,  $\beta=e_1$",
    ("ill",  "-",      "e1"):   r"ill-cond.,  $\beta=e_1$",
    ("het",  "-",      "ones"): r"het.-Toeplitz,  $G$ graded",
    ("toep", "spike",  "ones"): r"Toeplitz$(.9)$,  $G$ spike",
    ("ill",  "graded", "ones"): r"ill-cond.,  $G$ graded",
    ("ill",  "revgraded", "ones"): r"ill-cond.,  $G$ rev.-graded",
    ("toep", "-",      "ones"): r"Toeplitz$(.9)$",
    ("ill",  "-",      "ones"): r"ill-cond.",
    ("I",    "spike",  "e1"):   r"spike $Q$,  $\beta=e_1$",
    ("I",    "graded", "ones"): r"graded $Q$",
    ("I",    "I",      "e1"):   r"$Q=I$,  $\beta=e_1$",
}

# In the dropout block Sigma is the only thing that varies except for case 5,
# and there is no geometry to name.
CASE_SHORT_DROP = dict(CASE_SHORT)
CASE_SHORT_DROP[("I", "I", "ones")] = r"$\Sigma=I$"
CASE_SHORT_DROP[("het", "-", "ones")] = r"het.-Toeplitz"

# In the conjecture block Sigma = I throughout, so Q is what the entry names.
CASE_SHORT_CONJ = dict(CASE_SHORT)
CASE_SHORT_CONJ[("I", "spike", "ones")] = r"spike $Q$"


def color(key):
    return CASE_COLOR[key]


def marker(key):
    return CASE_MARKER[key]
