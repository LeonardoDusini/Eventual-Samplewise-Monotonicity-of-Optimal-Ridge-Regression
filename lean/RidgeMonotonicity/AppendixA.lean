/-
Appendix A — the counterexample to the matrix monotonicity conjecture
(Conjecture 2 of Nakkiran et al.).

What is formalized here:
* the scalar inequalities used in Lemma A.2 and Corollary A.3, in particular (A.15);
* the closed form (A.11) of `Δf_{n,d-1}(0) = -δ_{n,d}` and positivity of `δ_{n,d}`;
* the deterministic deduction of Corollary A.3, i.e. (A.14), from the
  probabilistic inputs (Lemma A.2 remainder bounds and (A.18));
* the step "ℓ ≤ ℓ_suff ⇒ e_{n+1,d-1}(ℓ) ≤ δ/2", i.e. (A.19);
* the exact finite certificate (A.20)–(A.21), including `ℓ_suff = 25π/2048 > 1/32`
  computed through the Gamma function;
* the suboptimality arithmetic of Remark A.4.

The Gaussian expectations themselves (the block-inverse identity (A.9), the
inverse-χ² moments (A.10), (A.17)) are taken as hypotheses.
-/
import Mathlib

open Real

namespace RidgeMonotonicity.AppendixA

/-! ### Scalar inequalities -/

/-- Used in Lemma A.2: every eigenvalue of `K_m` is at most `1/(4ℓ)`. -/
theorem s_div_sq_le (s ℓ : ℝ) (hs : 0 ≤ s) (hℓ : 0 < ℓ) :
    s / (s + ℓ) ^ 2 ≤ 1 / (4 * ℓ) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (s - ℓ)]

/-- Used in Lemma A.2: `0 ≤ 1 - (1+u)⁻² ≤ 2u` for `u ≥ 0`. -/
theorem one_sub_inv_sq_bounds (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ 1 - 1 / (1 + u) ^ 2 ∧ 1 - 1 / (1 + u) ^ 2 ≤ 2 * u := by
  have h1 : 0 < (1 + u) ^ 2 := by positivity
  have h2 : 1 ≤ (1 + u) ^ 2 := by nlinarith
  constructor
  · rw [sub_nonneg, div_le_one h1]; exact h2
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ h1]
    nlinarith [sq_nonneg u, mul_nonneg hu (sq_nonneg u)]

/-- `1/s - s/(s+ℓ)² = (1/s)(1 - (1+ℓ/s)⁻²)`. -/
theorem inv_sub_eq (s ℓ : ℝ) (hs : 0 < s) (hℓ : 0 ≤ ℓ) :
    1 / s - s / (s + ℓ) ^ 2 = (1 - 1 / (1 + ℓ / s) ^ 2) / s := by
  have : 1 + ℓ / s = (s + ℓ) / s := by field_simp
  rw [this]
  have : s + ℓ ≠ 0 := by positivity
  field_simp

/-- Remark A.4: `s⁻¹ - s/(s+ℓ)² ≤ 2ℓ s⁻²`. -/
theorem inv_sub_le_two_mul (s ℓ : ℝ) (hs : 0 < s) (hℓ : 0 ≤ ℓ) :
    1 / s - s / (s + ℓ) ^ 2 ≤ 2 * ℓ / s ^ 2 := by
  rw [inv_sub_eq s ℓ hs hℓ]
  have h := (one_sub_inv_sq_bounds (ℓ / s) (by positivity)).2
  calc (1 - 1 / (1 + ℓ / s) ^ 2) / s ≤ (2 * (ℓ / s)) / s := by gcongr
    _ = 2 * ℓ / s ^ 2 := by field_simp

/-- (A.15): for `s, ℓ > 0` and `0 < ζ < 1`,
`0 ≤ 1/s - s/(s+ℓ)² ≤ (2ℓ/s)^ζ / s = 2^ζ ℓ^ζ s^{-1-ζ}`. -/
theorem A15 (s ℓ ζ : ℝ) (hs : 0 < s) (hℓ : 0 < ℓ) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1) :
    0 ≤ 1 / s - s / (s + ℓ) ^ 2 ∧
      1 / s - s / (s + ℓ) ^ 2 ≤ (2 * ℓ / s) ^ ζ / s := by
  rw [inv_sub_eq s ℓ hs hℓ.le]
  set u := ℓ / s with hu
  have hu0 : 0 < u := by positivity
  obtain ⟨hlo, hhi⟩ := one_sub_inv_sq_bounds u hu0.le
  have hle1 : 1 - 1 / (1 + u) ^ 2 ≤ 1 := by
    have : 0 ≤ 1 / (1 + u) ^ 2 := by positivity
    linarith
  refine ⟨by positivity, ?_⟩
  have key : 1 - 1 / (1 + u) ^ 2 ≤ (2 * u) ^ ζ := by
    rcases le_or_gt 1 (2 * u) with h | h
    · exact hle1.trans (Real.one_le_rpow h hζ0.le)
    · have : (2 * u) ^ (1 : ℝ) ≤ (2 * u) ^ ζ :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) h.le hζ1
      rw [Real.rpow_one] at this
      exact hhi.trans this
  have : 2 * ℓ / s = 2 * u := by rw [hu]; ring
  rw [this]
  gcongr

/-- The right side of (A.15) in the paper's form. -/
theorem A15_rhs_eq (s ℓ ζ : ℝ) (hs : 0 < s) (hℓ : 0 < ℓ) :
    (2 * ℓ / s) ^ ζ / s = 2 ^ ζ * ℓ ^ ζ * s ^ (-1 - ζ) := by
  rw [Real.div_rpow (by positivity) hs.le, Real.mul_rpow (by norm_num) hℓ.le,
    show (-1 - ζ) = -(1 + ζ) by ring, Real.rpow_neg hs.le, Real.rpow_add hs, Real.rpow_one]
  field_simp

/-! ### The scalar difference `δ_{n,d}` -/

/-- `δ_{n,d}` from (A.11). -/
noncomputable def delta (n d : ℝ) : ℝ := (d - 2) / ((d - n - 2) * (d - n - 3))

/-- (A.11): `n/(d-n-2) - (n+1)/(d-n-3) = -δ_{n,d}`. -/
theorem A11 (n d : ℝ) (h2 : d - n - 2 ≠ 0) (h3 : d - n - 3 ≠ 0) :
    n / (d - n - 2) - (n + 1) / (d - n - 3) = -delta n d := by
  unfold delta
  field_simp
  ring

theorem delta_pos (n d : ℝ) (hn : 1 ≤ n) (hnd : n < d - 3) : 0 < delta n d := by
  unfold delta
  apply div_pos <;> nlinarith

/-- Remainder constant of Lemma A.2: `C_m(ℓ) = 2m + m(m+2)/(2ℓ)`. -/
noncomputable def Cm (m ℓ : ℝ) : ℝ := 2 * m + m * (m + 2) / (2 * ℓ)

/-- The remainder computation in Lemma A.2: with `E‖z‖² = m` and `E‖z‖⁴ = m(m+2)`,
`2 E[(1 + ‖z‖²/(4ℓ)) ‖z‖²] = C_m(ℓ)`. -/
theorem A2_remainder_const (m ℓ : ℝ) (hℓ : ℓ ≠ 0) :
    2 * (m + m * (m + 2) / (4 * ℓ)) = Cm m ℓ := by
  unfold Cm; field_simp; ring

/-! ### Corollary A.3: deterministic deduction

We record the probabilistic inputs as hypotheses on real numbers:
* `M₁ = e₁ᵀ M_n(η,ℓ) e₁`, `M₂ = e₁ᵀ M_{n+1}(η,ℓ) e₁`;
* Lemma A.2 gives `(1+f)/η² - C/(ℓη³) ≤ M ≤ (1+f)/η²`;
* `f_m(ℓ) = f_m(0) - e_m(ℓ)` with `e_m ≥ 0`, and `f_n(0) - f_{n+1}(0) = -δ` by (A.11);
* (A.18)+(A.12) give `e_{n+1}(ℓ) ≤ δ/2`. -/

/-- `η_suff` from (A.13). -/
noncomputable def etaSuff (Cn Cn1 ℓ δ : ℝ) : ℝ := 2 * (Cn + Cn1) / (ℓ * δ)

/-- Corollary A.3, inequality (A.14). -/
theorem A14 (M₁ M₂ fn fn1 f0n f0n1 en en1 Cn Cn1 ℓ η δ : ℝ)
    (hℓ : 0 < ℓ) (hη : 0 < η) (hδ : 0 < δ)
    (hM₁ : M₁ ≤ (1 + fn) / η ^ 2)
    (hM₂ : (1 + fn1) / η ^ 2 - Cn1 / (ℓ * η ^ 3) ≤ M₂)
    (hCn : 0 ≤ Cn)
    (hfn : fn = f0n - en) (hfn1 : fn1 = f0n1 - en1)
    (hen : 0 ≤ en) (hen1 : en1 ≤ δ / 2) (hf0 : f0n - f0n1 = -δ) :
    M₁ - M₂ ≤ δ / (2 * η ^ 2) * (etaSuff Cn Cn1 ℓ δ / η - 1) := by
  have hrhs : δ / (2 * η ^ 2) * (etaSuff Cn Cn1 ℓ δ / η - 1)
      = -δ / (2 * η ^ 2) + (Cn + Cn1) / (ℓ * η ^ 3) := by
    unfold etaSuff; field_simp; ring
  rw [hrhs]
  have hη2 : 0 < η ^ 2 := by positivity
  have hdiff : (fn - fn1) ≤ -δ / 2 := by rw [hfn, hfn1]; linarith
  have h1 : M₁ - M₂ ≤ (fn - fn1) / η ^ 2 + Cn1 / (ℓ * η ^ 3) := by
    have : (1 + fn) / η ^ 2 - ((1 + fn1) / η ^ 2 - Cn1 / (ℓ * η ^ 3))
        = (fn - fn1) / η ^ 2 + Cn1 / (ℓ * η ^ 3) := by ring
    linarith
  have h2 : (fn - fn1) / η ^ 2 ≤ -δ / (2 * η ^ 2) := by
    rw [show -δ / (2 * η ^ 2) = (-δ / 2) / η ^ 2 by ring]
    exact div_le_div_of_nonneg_right hdiff hη2.le
  have h3 : Cn1 / (ℓ * η ^ 3) ≤ (Cn + Cn1) / (ℓ * η ^ 3) := by
    apply div_le_div_of_nonneg_right _ (by positivity); linarith
  linarith

/-- The strict conclusion of Corollary A.3 once `η > η_suff`. -/
theorem A14_neg (δ η es : ℝ) (hδ : 0 < δ) (hη : 0 < η) (hes : es < η) :
    δ / (2 * η ^ 2) * (es / η - 1) < 0 := by
  apply mul_neg_of_pos_of_neg (by positivity)
  rw [sub_neg, div_lt_one hη]; exact hes

/-- (A.19): if `e_{n+1}(ℓ) ≤ (c/2) ℓ^ζ` (this is (A.18) with `c` the explicit
Gamma-ratio constant) and `ℓ ≤ ℓ_suff := (δ/c)^{1/ζ}`, then `e_{n+1}(ℓ) ≤ δ/2`. -/
theorem A19 (e c δ ℓ ζ : ℝ) (hc : 0 < c) (hδ : 0 < δ) (hℓ : 0 ≤ ℓ) (hζ : 0 < ζ)
    (he : e ≤ c / 2 * ℓ ^ ζ) (hℓs : ℓ ≤ (δ / c) ^ ζ⁻¹) : e ≤ δ / 2 := by
  have h1 : ℓ ^ ζ ≤ ((δ / c) ^ ζ⁻¹) ^ ζ := Real.rpow_le_rpow hℓ hℓs hζ.le
  rw [Real.rpow_inv_rpow (by positivity) hζ.ne'] at h1
  calc e ≤ c / 2 * ℓ ^ ζ := he
    _ ≤ c / 2 * (δ / c) := by gcongr
    _ = δ / 2 := by field_simp

/-! ### The finite counterexample (A.20)–(A.21) -/

theorem delta_1_7 : delta 1 7 = 5 / 12 := by unfold delta; norm_num

theorem C1_val : Cm 1 (1 / 32) = 50 := by unfold Cm; norm_num
theorem C2_val : Cm 2 (1 / 32) = 132 := by unfold Cm; norm_num

theorem etaSuff_val : etaSuff (Cm 1 (1 / 32)) (Cm 2 (1 / 32)) (1 / 32) (delta 1 7)
    = 139776 / 5 := by
  rw [C1_val, C2_val, delta_1_7]; unfold etaSuff; norm_num

theorem etaSuff_lt_witness :
    etaSuff (Cm 1 (1 / 32)) (Cm 2 (1 / 32)) (1 / 32) (delta 1 7) < 32768 := by
  rw [etaSuff_val]; norm_num

/-- The explicit bound in (A.21). -/
theorem A21_value :
    delta 1 7 / (2 * (32768 : ℝ) ^ 2) *
        (etaSuff (Cm 1 (1 / 32)) (Cm 2 (1 / 32)) (1 / 32) (delta 1 7) / 32768 - 1)
      = -47 / (3 * 2 ^ 39) := by
  rw [etaSuff_val, delta_1_7]; norm_num

/-- `Γ(5/2) = (3/4)√π`. -/
theorem Gamma_five_halves : Real.Gamma (5 / 2) = 3 / 4 * Real.sqrt Real.pi := by
  have h1 : Real.Gamma (3 / 2) = 1 / 2 * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), h1]
  ring

/-- `ℓ_suff(n,d,ζ)` from (A.12). -/
noncomputable def lambdaSuff (n d ζ : ℝ) : ℝ :=
  (delta n d * Real.Gamma ((d - n - 1) / 2) /
      ((n + 1) ^ (1 + ζ) * Real.Gamma ((d - n - 3) / 2 - ζ))) ^ ζ⁻¹

/-- `ℓ_suff(1, 7, 1/2) = 25π/2048`. -/
theorem lambdaSuff_val : lambdaSuff 1 7 (1 / 2) = 25 * Real.pi / 2048 := by
  unfold lambdaSuff
  rw [delta_1_7, show ((7 : ℝ) - 1 - 1) / 2 = 5 / 2 by norm_num,
    show ((7 : ℝ) - 1 - 3) / 2 - 1 / 2 = 1 by norm_num, Real.Gamma_one,
    Gamma_five_halves, show ((1 / 2 : ℝ))⁻¹ = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have h2 : ((1 : ℝ) + 1) ^ (1 + 1 / 2 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [h2]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsp : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hs2' : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  rw [hs2, hsp]
  ring

/-- `ℓ_suff = 25π/2048 > 1/32`; only `π > 3` is needed. -/
theorem lambdaSuff_gt : (1 / 32 : ℝ) < lambdaSuff 1 7 (1 / 2) := by
  rw [lambdaSuff_val]
  have := Real.pi_gt_three
  linarith

/-- The full finite certificate: all hypotheses of Corollary A.3 hold at (A.20), so the
spiked quadratic form is at most `-47/(3·2³⁹) < 0`. Probabilistic inputs (Lemma A.2,
(A.18), (A.11) values at zero) enter as hypotheses exactly as in `A14`. -/
theorem finite_counterexample (M₁ M₂ fn fn1 f0n f0n1 en en1 : ℝ)
    (hM₁ : M₁ ≤ (1 + fn) / (32768 : ℝ) ^ 2)
    (hM₂ : (1 + fn1) / (32768 : ℝ) ^ 2 - Cm 2 (1 / 32) / (1 / 32 * (32768 : ℝ) ^ 3) ≤ M₂)
    (hfn : fn = f0n - en) (hfn1 : fn1 = f0n1 - en1)
    (hen : 0 ≤ en) (hen1 : en1 ≤ delta 1 7 / 2) (hf0 : f0n - f0n1 = -delta 1 7) :
    M₁ - M₂ ≤ -47 / (3 * 2 ^ 39) ∧ M₁ - M₂ < 0 := by
  have h := A14 M₁ M₂ fn fn1 f0n f0n1 en en1 (Cm 1 (1 / 32)) (Cm 2 (1 / 32)) (1 / 32) 32768
    (delta 1 7) (by norm_num) (by norm_num) (by rw [delta_1_7]; norm_num) hM₁ hM₂
    (by rw [C1_val]; norm_num) hfn hfn1 hen hen1 hf0
  rw [A21_value] at h
  exact ⟨h, h.trans_lt (by norm_num)⟩

/-! ### Remark A.4: the displayed penalty is not oracle optimal -/

/-- With `s ~ χ²₆`, `E s⁻¹ = 1/4`, `E s⁻² = 1/8`, so `f_{1,6}(1/32) ≥ 1/4 - 2(1/32)(1/8)`. -/
theorem f16_lower : (1 / 4 : ℝ) - 2 * (1 / 32) * (1 / 8) = 31 / 128 := by norm_num

/-- The remainder in Lemma A.2 contributes at least `-C₁(ℓ)/(ℓη) = -25/512` after
scaling by `η²`. -/
theorem remark_A4_remainder : Cm 1 (1 / 32) / (1 / 32 * 32768) = 25 / 512 := by
  rw [C1_val]; norm_num

/-- Squared bias at the witness exceeds the zero-estimator risk `1`. -/
theorem remark_A4 (bias f : ℝ) (hf : 31 / 128 ≤ f)
    (hbias : 1 + f - Cm 1 (1 / 32) / (1 / 32 * 32768) ≤ bias) : 1 < bias := by
  rw [remark_A4_remainder] at hbias
  linarith

end RidgeMonotonicity.AppendixA
