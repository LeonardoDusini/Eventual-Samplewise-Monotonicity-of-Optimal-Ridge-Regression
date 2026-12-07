/-
Appendix B.3 (and the final steps of Appendix E.2.1) — from a compact-uniform risk
expansion plus global localization to the three oracle laws.

`localized_expansion` is a non-asymptotic statement for a single `n`.
`oracle_laws` packages the argument used verbatim in the proofs of Theorems 3.1,
C.1 and E.9:
* (i)   every sequence of global oracle penalties converges to `ℓ_∞`;
* (ii)  `n² (r_n - a/n) → b₀ - K`, the second-order risk coefficient;
* (iii) `n² (r_n - r_{n+1}) → a`, hence `r_{n+1} < r_n` eventually when `a > 0`.

The Gaussian instance `theorem_C1` takes Lemma B.4 (uniform `O(n⁻³)` expansion) and
Lemma B.5 (localization to `[0, 2ℓ_∞]`) as hypotheses and yields Theorem C.1
(Theorem 3.1 when `G = I`). Theorem E.9 is the instance with `b₀ = σ²κ_z` and an
`o(n⁻²)` error.
-/
import Mathlib

open Filter Topology

namespace RidgeMonotonicity.Asymptotic

/-! ### The single-`n` deduction -/

/-- The quadratic `Aℓ² - 2βℓ`, minimized at `ℓ_∞ = β/A` with value `-K`, `K = β²/A`. -/
theorem quad_eq (A β ℓ : ℝ) (hA : A ≠ 0) :
    A * ℓ ^ 2 - 2 * β * ℓ = A * (ℓ - β / A) ^ 2 - β ^ 2 / A := by
  field_simp; ring

theorem localized_expansion (A β αn rn ε nn L ℓs : ℝ) (R : ℝ → ℝ)
    (hA : 0 < A) (hnn : 0 < nn)
    (hℓs : 0 ≤ ℓs ∧ ℓs ≤ L) (hℓi : 0 ≤ β / A ∧ β / A ≤ L)
    (hr : rn = R ℓs) (hmin : rn ≤ R (β / A))
    (hunif : ∀ ℓ, 0 ≤ ℓ → ℓ ≤ L → |R ℓ - (αn + (A * ℓ ^ 2 - 2 * β * ℓ) / nn ^ 2)| ≤ ε) :
    |rn - (αn - β ^ 2 / A / nn ^ 2)| ≤ ε ∧ A * (ℓs - β / A) ^ 2 / nn ^ 2 ≤ 2 * ε := by
  have h1 := abs_le.1 (hunif (β / A) hℓi.1 hℓi.2)
  have h2 := abs_le.1 (hunif ℓs hℓs.1 hℓs.2)
  rw [quad_eq A β _ hA.ne'] at h1 h2
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_sub] at h1
  have hsq : 0 ≤ A * (ℓs - β / A) ^ 2 / nn ^ 2 := by positivity
  have e : (A * (ℓs - β / A) ^ 2 - β ^ 2 / A) / nn ^ 2 =
      A * (ℓs - β / A) ^ 2 / nn ^ 2 - β ^ 2 / A / nn ^ 2 := by ring
  have e' : -(β ^ 2 / A) / nn ^ 2 = - (β ^ 2 / A / nn ^ 2) := by ring
  rw [e] at h2
  rw [e'] at h1
  refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_⟩ <;> linarith

/-! ### Adjacent differences from a second-order expansion -/

/-- If `f n = a/n + b/n² + e n` with `n² e n → 0`, then `n² (f n - f (n+1)) → a`. -/
theorem adjacent_of_expansion (f e : ℕ → ℝ) (a b : ℝ)
    (hf : ∀ᶠ n : ℕ in atTop, f n = a / n + b / n ^ 2 + e n)
    (he : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * e n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (f n - f (n + 1))) atTop (𝓝 a) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  have he1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * e (n + 1)) atTop (𝓝 0) := by
    have := he.comp (tendsto_add_atTop_nat 1)
    refine this.congr (fun n => ?_)
    simp [Function.comp]
  have key := (((h1.const_mul a).add (((tendsto_const_nhds (x := (1 : ℝ))).sub (h1.pow 2)).const_mul b)).add
    he).sub ((h1.pow 2).mul he1)
  rw [show a * 1 + b * (1 - 1 ^ 2) + 0 - 1 ^ 2 * 0 = a by ring] at key
  refine key.congr' ?_
  have hf1 := (tendsto_add_atTop_nat 1).eventually hf
  filter_upwards [hf, hf1, eventually_ge_atTop 1] with n hn hn1 hnpos
  rw [hn, hn1]
  have : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
    linarith
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- Eventual strict decrease from a positive adjacent limit. -/
theorem eventually_decreasing (f : ℕ → ℝ) (a : ℝ) (ha : 0 < a)
    (h : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (f n - f (n + 1))) atTop (𝓝 a)) :
    ∀ᶠ n : ℕ in atTop, f (n + 1) < f n := by
  filter_upwards [h.eventually (lt_mem_nhds ha)] with n hn
  have : 0 < f n - f (n + 1) := pos_of_mul_pos_right hn (by positivity)
  linarith

/-! ### The three oracle laws -/

/-- **Oracle laws.** Hypotheses, eventually in `n`:
* every oracle penalty `ℓs n` lies in `[0, L]` (global localization), and so does `ℓ_∞`;
* `r n = R n (ℓs n)` and `r n ≤ R n ℓ_∞` (oracle optimality);
* `sup_{[0,L]} |R n ℓ - (a/n + b₀/n² + (Aℓ² - 2βℓ)/n²)| ≤ ε n`, with `n² ε n → 0`. -/
theorem oracle_laws (R : ℕ → ℝ → ℝ) (r ℓs ε : ℕ → ℝ) (a b0 A β L : ℝ) (hA : 0 < A)
    (hℓi : 0 ≤ β / A ∧ β / A ≤ L)
    (hloc : ∀ᶠ n : ℕ in atTop, 0 ≤ ℓs n ∧ ℓs n ≤ L)
    (hr : ∀ᶠ n : ℕ in atTop, r n = R n (ℓs n))
    (hmin : ∀ᶠ n : ℕ in atTop, r n ≤ R n (β / A))
    (hunif : ∀ᶠ n : ℕ in atTop, ∀ ℓ, 0 ≤ ℓ → ℓ ≤ L →
      |R n ℓ - (a / n + b0 / n ^ 2 + (A * ℓ ^ 2 - 2 * β * ℓ) / n ^ 2)| ≤ ε n)
    (hε : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ε n) atTop (𝓝 0)) :
    Tendsto ℓs atTop (𝓝 (β / A)) ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (r n - a / n)) atTop (𝓝 (b0 - β ^ 2 / A)) ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (r n - r (n + 1))) atTop (𝓝 a) := by
  have hall : ∀ᶠ n : ℕ in atTop,
      |r n - (a / n + b0 / n ^ 2 - β ^ 2 / A / n ^ 2)| ≤ ε n ∧
        A * (ℓs n - β / A) ^ 2 / n ^ 2 ≤ 2 * ε n := by
    filter_upwards [hloc, hr, hmin, hunif, eventually_ge_atTop 1] with n h1 h2 h3 h4 h5
    have hn : (0 : ℝ) < n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast h5
      linarith
    exact localized_expansion A β (a / n + b0 / n ^ 2) (r n) (ε n) n L (ℓs n) (R n) hA hn
      h1 hℓi h2 h3 h4
  -- the error after scaling
  set e : ℕ → ℝ := fun n => r n - (a / n + (b0 - β ^ 2 / A) / n ^ 2) with he_def
  have hscaled : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * e n) atTop (𝓝 0) := by
    have h2ε : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ε n) atTop (𝓝 0) := hε
    refine squeeze_zero_norm' ?_ h2ε
    filter_upwards [hall] with n hn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : e n = r n - (a / n + b0 / n ^ 2 - β ^ 2 / A / n ^ 2) := by
      simp only [he_def]; ring
    rw [this]; exact hn.1
  refine ⟨?_, ?_, ?_⟩
  · -- (i) tuning limit
    have hsq : Tendsto (fun n : ℕ => (ℓs n - β / A) ^ 2) atTop (𝓝 0) := by
      have hg : Tendsto (fun n : ℕ => 2 / A * ((n : ℝ) ^ 2 * ε n)) atTop (𝓝 0) := by
        simpa using hε.const_mul (2 / A)
      refine squeeze_zero' ?_ ?_ hg
      · exact Eventually.of_forall fun n => sq_nonneg _
      · filter_upwards [hall, eventually_ge_atTop 1] with n hn h1
        have hn0 : (0 : ℝ) < n := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast h1
          linarith
        have h := hn.2
        rw [div_le_iff₀ (by positivity)] at h
        rw [show 2 / A * ((n : ℝ) ^ 2 * ε n) = (2 * ε n * n ^ 2) / A by ring,
          le_div_iff₀ hA]
        linarith
    have habs : Tendsto (fun n : ℕ => |ℓs n - β / A|) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hsq
      simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using this
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.norm_eq_abs] using habs
  · -- (ii) optimized risk
    have : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * e n + (b0 - β ^ 2 / A)) atTop
        (𝓝 (0 + (b0 - β ^ 2 / A))) := hscaled.add tendsto_const_nhds
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    simp only [he_def]
    field_simp
    ring
  · -- (iii) adjacent improvement
    refine adjacent_of_expansion r e a (b0 - β ^ 2 / A) ?_ hscaled
    exact Eventually.of_forall fun n => by simp only [he_def]; ring

/-! ### Theorem C.1 / Theorem 3.1 -/

/-- **Theorem C.1** (Theorem 3.1 for `G = I`). Inputs: Lemma B.4 with an explicit
`O(n⁻³)` constant `M` on `[0, 2ℓ_∞]`, and Lemma B.5. -/
theorem theorem_C1 (d σ2 AG BG M : ℝ) (hσ : 0 < σ2) (hA : 0 < AG) (hB : 0 < BG)
    (R : ℕ → ℝ → ℝ) (r ℓs : ℕ → ℝ)
    (hloc : ∀ᶠ n : ℕ in atTop, 0 ≤ ℓs n ∧ ℓs n ≤ 2 * (σ2 * BG / AG))
    (hr : ∀ᶠ n : ℕ in atTop, r n = R n (ℓs n))
    (hmin : ∀ᶠ n : ℕ in atTop, r n ≤ R n (σ2 * BG / AG))
    (hB4 : ∀ᶠ n : ℕ in atTop, ∀ ℓ, 0 ≤ ℓ → ℓ ≤ 2 * (σ2 * BG / AG) →
      |R n ℓ - (σ2 * d / n + (σ2 * d * (d + 1) - 2 * σ2 * BG * ℓ + AG * ℓ ^ 2) / n ^ 2)|
        ≤ M / n ^ 3) :
    Tendsto ℓs atTop (𝓝 (σ2 * BG / AG)) ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (r n - σ2 * d / n)) atTop
        (𝓝 (σ2 * d * (d + 1) - σ2 ^ 2 * BG ^ 2 / AG)) ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (r n - r (n + 1))) atTop (𝓝 (σ2 * d)) := by
  have hℓ0 : 0 ≤ σ2 * BG / AG := by positivity
  have hβ : (σ2 * BG) / AG = σ2 * BG / AG := rfl
  have hε : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (M / n ^ 3)) atTop (𝓝 0) := by
    refine (tendsto_const_div_atTop_nhds_zero_nat M).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    field_simp
  have h := oracle_laws R r ℓs (fun n => M / n ^ 3) (σ2 * d) (σ2 * d * (d + 1)) AG (σ2 * BG)
    (2 * (σ2 * BG / AG)) hA ⟨hℓ0, by linarith⟩ hloc hr hmin ?_ hε
  · refine ⟨h.1, ?_, h.2.2⟩
    have := h.2.1
    rwa [show (σ2 * BG) ^ 2 / AG = σ2 ^ 2 * BG ^ 2 / AG by ring] at this
  · filter_upwards [hB4] with n hn ℓ h0 hL
    have := hn ℓ h0 hL
    rwa [show σ2 * d / n + (σ2 * d * (d + 1) - 2 * σ2 * BG * ℓ + AG * ℓ ^ 2) / n ^ 2 =
      σ2 * d / n + σ2 * d * (d + 1) / n ^ 2 + (AG * ℓ ^ 2 - 2 * (σ2 * BG) * ℓ) / n ^ 2 by ring]
      at this

/-- Eventual strict monotonicity of the oracle risk (Theorem 3.1(iii), C.1, E.9(iii)). -/
theorem eventual_monotonicity (r : ℕ → ℝ) (σ2 d : ℝ) (hσ : 0 < σ2) (hd : 0 < d)
    (h : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (r n - r (n + 1))) atTop (𝓝 (σ2 * d))) :
    ∀ᶠ n : ℕ in atTop, r (n + 1) < r n :=
  eventually_decreasing r (σ2 * d) (by positivity) h

end RidgeMonotonicity.Asymptotic
