/-
Appendix B.4 — the one-shot monotone-tail certificate (Theorem B.6) and the
persistence lemmas B.7 (algebraic part) and B.8.

Sample sizes are natural numbers `n = d + 6 + k`; all rational sequences are
evaluated at the real casts.

The probabilistic inputs to Theorem B.6 are exactly:
* the uniform risk enclosure, Proposition B.3 (hypotheses `henc_lo`, `henc_hi`);
* the localization of every oracle penalty to `[0, 2ℓ_∞]` (hypothesis `hloc`), which
  the paper derives from the localization and proxy-accuracy checks (B.17)–(B.18)
  through Lemmas B.5 and B.7;
* the definition of the oracle as an infimum (hypothesis `hinf`).
The gap-dominance checks (B.19) are assumed only at `N`; their persistence is
*proved* here (Lemma B.8), and so is the final inequality (B.20) for every `n ≥ N`.
-/
import RidgeMonotonicity.AppendixB.Moments

namespace RidgeMonotonicity.AppendixB

/-- `Δ^OLS_n = σ²d/((n-d-1)(n-d))`. -/
noncomputable def ols (d σ2 n : ℝ) : ℝ := σ2 * d / ((n - d - 1) * (n - d))

/-- `D_n = c_n - c_{n+1}`. -/
noncomputable def Dn (d n : ℝ) : ℝ := c d n - c d (n + 1)

/-- `D_n / Δ^OLS_n`. -/
noncomputable def rD (d σ2 n : ℝ) : ℝ := Dn d n / ols d σ2 n

/-- `μ_n / Δ^OLS_n`. -/
noncomputable def rμ (d σ2 n : ℝ) : ℝ := μ d n / ols d σ2 n

/-- `E_G` of (B.11). -/
noncomputable def EG (σ2 A B q : ℝ) : ℝ :=
  3 * σ2 * q ^ 2 * ℓinf σ2 A B ^ 2 + 2 * q * A * ℓinf σ2 A B ^ 3

/-- `C_G` of (B.12). -/
noncomputable def CG (σ2 A B q : ℝ) : ℝ :=
  18 * q * A * ℓinf σ2 A B ^ 3 + 3 * σ2 * q ^ 2 * ℓinf σ2 A B ^ 2

/-! ### Closed forms at `n = d + 6 + k` -/

section closed_forms
variable (d k : ℕ)

private lemma c_at (j : ℝ) :
    c d ((d : ℝ) + 6 + k + j) = (d + 5 + k + j) / ((6 + k + j) * (5 + k + j) * (3 + k + j)) := by
  unfold c; congr 1 <;> ring

private lemma μ_at (j : ℝ) :
    μ d ((d : ℝ) + 6 + k + j) = d * (d + 5 + k + j) * (2 * d + 5 + k + j) /
      ((1 + k + j) * (3 + k + j) * (5 + k + j) * (6 + k + j) * (7 + k + j)) := by
  unfold μ; congr 1 <;> ring

private lemma ols_at (σ2 j : ℝ) :
    ols d σ2 ((d : ℝ) + 6 + k + j) = σ2 * d / ((5 + k + j) * (6 + k + j)) := by
  unfold ols; congr 1; ring

end closed_forms

/-! ### Lemma B.7 (algebraic part) -/

/-- `n c_n` decreases (Lemma B.7). The decrement has numerator
`(d+k+6)(3dk + 13d + k² + 12k + 35)`; the paper's `P₁` is this times `(k+6)`. -/
theorem ncn_step (d k : ℕ) :
    ((d : ℝ) + 6 + k + 1) * c d ((d : ℝ) + 6 + k + 1) ≤
      ((d : ℝ) + 6 + k) * c d ((d : ℝ) + 6 + k) := by
  have e0 := c_at d k 0
  have e1 := c_at d k 1
  simp only [add_zero] at e0
  rw [e0, e1, ← sub_nonneg]
  have : ((d : ℝ) + 6 + k) * ((d + 5 + k) / ((6 + k) * (5 + k) * (3 + k))) -
      ((d : ℝ) + 6 + k + 1) * ((d + 5 + k + 1) / ((6 + k + 1) * (5 + k + 1) * (3 + k + 1))) =
      ((d : ℝ) + k + 6) * (3 * d * k + 13 * d + k ^ 2 + 12 * k + 35) /
        ((k + 3) * (k + 4) * (k + 5) * (k + 6) * (k + 7)) := by
    field_simp; ring
  rw [this]; positivity

/-- `μ_n / c_n = d(n+d-1)/((n-d-5)(n-d+1))` decreases (Lemma B.7). -/
theorem μc_step (d k : ℕ) (hd : 1 ≤ d) :
    μ d ((d : ℝ) + 6 + k + 1) / c d ((d : ℝ) + 6 + k + 1) ≤
      μ d ((d : ℝ) + 6 + k) / c d ((d : ℝ) + 6 + k) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have e0 := c_at d k 0
  have e1 := c_at d k 1
  have f0 := μ_at d k 0
  have f1 := μ_at d k 1
  simp only [add_zero] at e0 f0
  rw [e0, e1, f0, f1, ← sub_nonneg]
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have : (d : ℝ) * (d + 5 + k) * (2 * d + 5 + k) /
          ((1 + k) * (3 + k) * (5 + k) * (6 + k) * (7 + k)) /
        ((d + 5 + k) / ((6 + k) * (5 + k) * (3 + k))) -
      (d : ℝ) * (d + 5 + k + 1) * (2 * d + 5 + k + 1) /
          ((1 + k + 1) * (3 + k + 1) * (5 + k + 1) * (6 + k + 1) * (7 + k + 1)) /
        ((d + 5 + k + 1) / ((6 + k + 1) * (5 + k + 1) * (3 + k + 1))) =
      (d : ℝ) * (4 * d * k + 18 * d + k ^ 2 + 11 * k + 38) /
        ((k + 1) * (k + 2) * (k + 7) * (k + 8)) := by
    field_simp; ring
  rw [this]; positivity

/-! ### Lemma B.8 -/

/-- `D_n / Δ^OLS_n` decreases (Lemma B.8). The decrement numerator is
`2(3dk² + 33dk + 92d + k³ + 18k² + 113k + 244)`; the paper's `P₂` is this times `(k+4)`. -/
theorem rD_step (d k : ℕ) (σ2 : ℝ) (hσ : 0 < σ2) (hd : 1 ≤ d) :
    rD d σ2 ((d : ℝ) + 6 + k + 1) ≤ rD d σ2 ((d : ℝ) + 6 + k) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  unfold rD Dn
  have e0 := c_at d k 0
  have e1 := c_at d k 1
  have e2 := c_at d k (1 + 1)
  have o0 := ols_at d k σ2 0
  have o1 := ols_at d k σ2 1
  simp only [add_zero] at e0 o0
  rw [show (d : ℝ) + 6 + k + 1 + 1 = d + 6 + k + (1 + 1) by ring, e0, e1, e2, o0, o1,
    ← sub_nonneg]
  have : ((d + 5 + k) / ((6 + k) * (5 + k) * (3 + k)) -
          (d + 5 + k + 1) / ((6 + k + 1) * (5 + k + 1) * (3 + k + 1))) /
        (σ2 * d / ((5 + k) * (6 + k))) -
      ((d + 5 + k + 1) / ((6 + k + 1) * (5 + k + 1) * (3 + k + 1)) -
          (d + 5 + k + (1 + 1)) / ((6 + k + (1 + 1)) * (5 + k + (1 + 1)) * (3 + k + (1 + 1)))) /
        (σ2 * d / ((5 + k + 1) * (6 + k + 1))) =
      2 * (3 * d * k ^ 2 + 33 * d * k + 92 * d + k ^ 3 + 18 * k ^ 2 + 113 * k + 244) /
        (d * σ2 * (k + 3) * (k + 4) * (k + 5) * (k + 7) * (k + 8)) := by
    field_simp; ring
  rw [this]; positivity

/-- `μ_n / Δ^OLS_n` decreases (Lemma B.8); the decrement numerator is exactly the
paper's `P₃`. -/
theorem rμ_step (d k : ℕ) (σ2 : ℝ) (hσ : 0 < σ2) (hd : 1 ≤ d) :
    rμ d σ2 ((d : ℝ) + 6 + k + 1) ≤ rμ d σ2 ((d : ℝ) + 6 + k) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  unfold rμ
  have f0 := μ_at d k 0
  have f1 := μ_at d k 1
  have o0 := ols_at d k σ2 0
  have o1 := ols_at d k σ2 1
  simp only [add_zero] at f0 o0
  rw [f0, f1, o0, o1, ← sub_nonneg]
  have : (d : ℝ) * (d + 5 + k) * (2 * d + 5 + k) /
          ((1 + k) * (3 + k) * (5 + k) * (6 + k) * (7 + k)) /
        (σ2 * d / ((5 + k) * (6 + k))) -
      (d : ℝ) * (d + 5 + k + 1) * (2 * d + 5 + k + 1) /
          ((1 + k + 1) * (3 + k + 1) * (5 + k + 1) * (6 + k + 1) * (7 + k + 1)) /
        (σ2 * d / ((5 + k + 1) * (6 + k + 1))) =
      (k ^ 4 + 6 * k ^ 3 * d + 6 * k ^ 2 * d ^ 2 + 22 * k ^ 3 + 87 * k ^ 2 * d +
          50 * k * d ^ 2 + 185 * k ^ 2 + 411 * k * d + 86 * d ^ 2 + 672 * k + 582 * d + 844) /
        (σ2 * (k + 1) * (k + 2) * (k + 3) * (k + 4) * (k + 7) * (k + 8)) := by
    field_simp; ring
  rw [this]; positivity

/-! ### Transferring to arbitrary `n ≥ d + 6` -/

private lemma split (d m : ℕ) (hm : d + 6 ≤ m) :
    ∃ k : ℕ, (m : ℝ) = d + 6 + k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨k, by push_cast; ring⟩

theorem rD_antitone (d : ℕ) (σ2 : ℝ) (hσ : 0 < σ2) (hd : 1 ≤ d) (N : ℕ) (hN : d + 6 ≤ N) :
    ∀ n ≥ N, rD d σ2 n ≤ rD d σ2 N := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    obtain ⟨k, hk⟩ := split d m (hN.trans hm)
    have := rD_step d k σ2 hσ hd
    rw [← hk] at this
    push_cast
    exact this.trans ih

theorem rμ_antitone (d : ℕ) (σ2 : ℝ) (hσ : 0 < σ2) (hd : 1 ≤ d) (N : ℕ) (hN : d + 6 ≤ N) :
    ∀ n ≥ N, rμ d σ2 n ≤ rμ d σ2 N := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    obtain ⟨k, hk⟩ := split d m (hN.trans hm)
    have := rμ_step d k σ2 hσ hd
    rw [← hk] at this
    push_cast
    exact this.trans ih

theorem ols_pos (d σ2 n : ℝ) (hσ : 0 < σ2) (hd : 0 < d) (hn : d + 1 < n) :
    0 < ols d σ2 n := by
  unfold ols
  have : 0 < n - d - 1 := by linarith
  have : 0 < n - d := by linarith
  positivity

theorem ols_succ_le (d σ2 n : ℝ) (hσ : 0 < σ2) (hd : 0 < d) (hn : d + 1 < n) :
    ols d σ2 (n + 1) ≤ ols d σ2 n := by
  unfold ols
  apply div_le_div_of_nonneg_left (by positivity)
  · have : 0 < n - d - 1 := by linarith
    have : 0 < n - d := by linarith
    positivity
  · nlinarith

theorem μ_succ_le (d : ℕ) (σ2 : ℝ) (hσ : 0 < σ2) (hd : 1 ≤ d) (n : ℕ) (hn : d + 6 ≤ n) :
    μ d ((n : ℝ) + 1) ≤ μ d n := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hn' : (d : ℝ) + 6 ≤ n := by exact_mod_cast hn
  have ho := ols_pos d σ2 n hσ hd' (by linarith)
  have ho1 := ols_pos d σ2 (n + 1) hσ hd' (by linarith)
  have hstep : rμ d σ2 ((n : ℝ) + 1) ≤ rμ d σ2 n := by
    have := rμ_antitone d σ2 hσ hd n hn (n + 1) (Nat.le_succ n)
    push_cast at this
    exact this
  have hr1 : 0 ≤ rμ d σ2 ((n : ℝ) + 1) := by
    unfold rμ; exact div_nonneg (μ_pos d _ hd' (by linarith)).le ho1.le
  have e : ∀ x : ℝ, 0 < ols d σ2 x → μ d x = rμ d σ2 x * ols d σ2 x := by
    intro x hx; unfold rμ; field_simp
  rw [e _ ho, e _ ho1]
  exact mul_le_mul hstep (ols_succ_le d σ2 n hσ hd' (by linarith)) ho1.le (hr1.trans hstep)

/-! ### Theorem B.6 -/

/-- `m*_n - m*_{n+1} = Δ^OLS_n - K_G D_n`. -/
theorem mstar_diff (d σ2 A B n : ℝ) (hn : d + 1 < n) :
    mstar d σ2 A B n - mstar d σ2 A B (n + 1) = ols d σ2 n - KG σ2 A B * Dn d n := by
  have h1 : n - d - 1 ≠ 0 := by linarith
  have h2 : n - d ≠ 0 := by linarith
  have h3 : n + 1 - d - 1 ≠ 0 := by linarith
  unfold mstar ols Dn
  rw [show n + 1 - d - 1 = n - d by ring]
  field_simp
  ring

/-- **Theorem B.6** (one-shot monotone-tail certificate). -/
theorem certificate (d : ℕ) (σ2 A B q : ℝ) (hd : 1 ≤ d) (hσ : 0 < σ2) (hA : 0 < A)
    (hB : 0 < B) (hq : 0 < q) (N : ℕ) (hN : d + 6 ≤ N)
    (R : ℕ → ℝ → ℝ) (r : ℕ → ℝ)
    -- Proposition B.3 (uniform risk enclosure)
    (henc_lo : ∀ n ≥ N, ∀ ℓ ≥ (0 : ℝ),
      mproxy d σ2 A B n ℓ - 2 * q * A * ℓ ^ 3 * μ d n ≤ R n ℓ)
    (henc_hi : ∀ n ≥ N, ∀ ℓ ≥ (0 : ℝ),
      R n ℓ ≤ mproxy d σ2 A B n ℓ + (3 * σ2 * q ^ 2 * ℓ ^ 2 + 2 * q * A * ℓ ^ 3) * μ d n)
    -- localization of every oracle penalty (Lemmas B.5, B.7)
    (hloc : ∀ n ≥ N, ∃ ℓ, 0 ≤ ℓ ∧ ℓ ≤ 2 * ℓinf σ2 A B ∧ r n = R n ℓ)
    -- `r n` is the oracle infimum
    (hinf : ∀ n ≥ N, ∀ ℓ ≥ (0 : ℝ), r n ≤ R n ℓ)
    -- gap dominance (B.19), checked only at `N`
    (hgap1 : KG σ2 A B * Dn d N ≤ ols d σ2 N / 2)
    (hgap2 : CG σ2 A B q * μ d N ≤ ols d σ2 N / 4) :
    ∀ n ≥ N, σ2 * d / (4 * ((n : ℝ) - d - 1) * (n - d)) ≤ r n - r (n + 1) := by
  intro n hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hN' : (d : ℝ) + 6 ≤ N := by exact_mod_cast hN
  have hn' : (d : ℝ) + 6 ≤ n := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set ℓi := ℓinf σ2 A B with hℓi
  have hℓi0 : 0 < ℓi := by rw [hℓi]; unfold ℓinf; positivity
  have hK : 0 < KG σ2 A B := by unfold KG; positivity
  have hE : 0 ≤ EG σ2 A B q := by unfold EG; positivity
  have hC : 0 < CG σ2 A B q := by unfold CG; positivity
  have hμn := μ_pos d n hd' (by linarith)
  have hμn1 := μ_pos d ((n : ℝ) + 1) hd' (by linarith)
  have hμle := μ_succ_le d σ2 hσ hd n (hN.trans hn)
  have holsN := ols_pos d σ2 N hσ hd' (by linarith)
  have holsn := ols_pos d σ2 n hσ hd' (by linarith)
  -- lower bound on `r n`
  obtain ⟨ℓs, hℓs0, hℓs2, hrn⟩ := hloc n hn
  have hlo : mstar d σ2 A B n - 16 * q * A * ℓi ^ 3 * μ d n ≤ r n := by
    have h1 := henc_lo n hn ℓs hℓs0
    have h2 := mstar_le_mproxy d σ2 A B n ℓs hd'.le hA (by linarith)
    have h3 : ℓs ^ 3 ≤ (2 * ℓi) ^ 3 := pow_le_pow_left₀ hℓs0 hℓs2 3
    have h4 : 2 * q * A * ℓs ^ 3 * μ d n ≤ 16 * q * A * ℓi ^ 3 * μ d n := by
      have : 0 ≤ 2 * q * A * μ d n := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h3 this]
    rw [hrn]; linarith
  -- upper bound on `r (n+1)`
  have hhi : r (n + 1) ≤ mstar d σ2 A B ((n : ℝ) + 1) + EG σ2 A B q * μ d ((n : ℝ) + 1) := by
    have hn1 : n + 1 ≥ N := Nat.le_succ_of_le hn
    have h1 := hinf (n + 1) hn1 ℓi hℓi0.le
    have h2 := henc_hi (n + 1) hn1 ℓi hℓi0.le
    rw [hℓi, mproxy_at_ℓinf _ _ _ _ _ hA.ne'] at h2
    push_cast at h1 h2
    unfold EG
    rw [← hℓi] at h2 ⊢
    linarith
  -- persistence of gap dominance
  have hg1 : KG σ2 A B * Dn d n ≤ ols d σ2 n / 2 := by
    have hr := rD_antitone d σ2 hσ hd N hN n hn
    unfold rD at hr
    have hN2 : KG σ2 A B * (Dn d N / ols d σ2 N) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ holsN]; linarith
    have : KG σ2 A B * (Dn d n / ols d σ2 n) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hr hK.le).trans hN2
    rw [mul_div_assoc', div_le_iff₀ holsn] at this
    linarith
  have hg2 : CG σ2 A B q * μ d n ≤ ols d σ2 n / 4 := by
    have hr := rμ_antitone d σ2 hσ hd N hN n hn
    unfold rμ at hr
    have hN2 : CG σ2 A B q * (μ d N / ols d σ2 N) ≤ 1 / 4 := by
      rw [mul_div_assoc', div_le_iff₀ holsN]; linarith
    have : CG σ2 A B q * (μ d n / ols d σ2 n) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left hr hC.le).trans hN2
    rw [mul_div_assoc', div_le_iff₀ holsn] at this
    linarith
  -- combine
  have hdiff := mstar_diff d σ2 A B n (by linarith)
  have hEμ : EG σ2 A B q * μ d ((n : ℝ) + 1) ≤ EG σ2 A B q * μ d n :=
    mul_le_mul_of_nonneg_left hμle hE
  have hCsplit : 16 * q * A * ℓi ^ 3 * μ d n + EG σ2 A B q * μ d n = CG σ2 A B q * μ d n := by
    unfold EG CG; rw [← hℓi]; ring
  have hfinal : ols d σ2 n / 4 ≤ r n - r (n + 1) := by linarith
  have : ols d σ2 n / 4 = σ2 * d / (4 * ((n : ℝ) - d - 1) * (n - d)) := by
    unfold ols
    have : (n : ℝ) - d - 1 ≠ 0 := by linarith
    have : (n : ℝ) - d ≠ 0 := by linarith
    field_simp
  linarith

end RidgeMonotonicity.AppendixB
