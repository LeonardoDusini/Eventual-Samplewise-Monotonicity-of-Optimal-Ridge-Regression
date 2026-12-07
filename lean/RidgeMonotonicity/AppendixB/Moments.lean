/-
Appendix B.1 — inverse-Wishart moments and the uniform risk enclosure.

The Stein/integration-by-parts identities (B.4)–(B.5) are probabilistic; here they
enter as the linear systems they produce. We prove that those systems force the
closed forms of Lemmas B.1 and B.2, and that substitution `2γ = n - d - 1` gives
`c_n` and `μ_n` of (B.1). We also prove the scalar inequality (B.9) and the exact
completion of the square for the quadratic proxy (B.2).
-/
import Mathlib

namespace RidgeMonotonicity.AppendixB

/-- Second inverse-Wishart coefficient `c_n` of (B.1). -/
noncomputable def c (d n : ℝ) : ℝ := (n - 1) / ((n - d) * (n - d - 1) * (n - d - 3))

/-- Third inverse-Wishart trace coefficient `μ_n` of (B.1). -/
noncomputable def μ (d n : ℝ) : ℝ :=
  d * (n - 1) * (n + d - 1) /
    ((n - d - 5) * (n - d - 3) * (n - d - 1) * (n - d) * (n - d + 1))

/-! ### Lemma B.1 / B.2: solving the integration-by-parts systems -/

/-- Degree two. With `p₁ = E p₁`, `p₂ = E p₂`, `q = E p₁²`, the identities obtained
from (B.4) are `(2γ-1)p₂ - q = p₁` and `γ q - p₂ = (d/2) p₁`. -/
theorem degree_two (γ d p1 p2 q : ℝ) (hγ : 1 < γ)
    (hp1 : p1 = d / (2 * γ))
    (h1 : (2 * γ - 1) * p2 - q = p1) (h2 : γ * q - p2 = d / 2 * p1) :
    p2 = d * (2 * γ + d) / (4 * γ * (γ - 1) * (2 * γ + 1)) ∧
      q = d * (d * (2 * γ - 1) + 2) / (4 * γ * (γ - 1) * (2 * γ + 1)) := by
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hγ2 : 2 * γ + 1 ≠ 0 := by linarith
  have key : q * ((2 * γ + 1) * (γ - 1)) = p1 * (d * (2 * γ - 1) + 2) / 2 := by
    linear_combination h1 + (2 * γ - 1) * h2
  have hq : q = d * (d * (2 * γ - 1) + 2) / (4 * γ * (γ - 1) * (2 * γ + 1)) := by
    rw [hp1] at key
    field_simp at key ⊢
    linear_combination key
  refine ⟨?_, hq⟩
  have hp2 : p2 = γ * q - d / 2 * p1 := by linarith
  rw [hp2, hq, hp1]
  field_simp
  ring

/-- Degree three. With `x = E p₃`, `y = E(p₁p₂)`, `z = E p₁³`, the system of
Lemma B.1 determines `x`. -/
theorem degree_three (γ d p2 q x y z : ℝ) (hγ : 2 < γ)
    (hp2 : p2 = d * (2 * γ + d) / (4 * γ * (γ - 1) * (2 * γ + 1)))
    (hq : q = d * (d * (2 * γ - 1) + 2) / (4 * γ * (γ - 1) * (2 * γ + 1)))
    (h1 : (γ - 1) * x - y = p2 / 2)
    (h2 : (γ - 1 / 2) * y - x - z / 2 = q / 2)
    (h3 : γ * z - 2 * y = d / 2 * q) :
    x = d * (2 * γ + d) * (γ + d) /
      (8 * γ * (γ - 1) * (γ - 2) * (γ + 1) * (2 * γ + 1)) := by
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hγ2 : γ - 2 ≠ 0 := by linarith
  have hγ3 : γ + 1 ≠ 0 := by linarith
  have hγ4 : 2 * γ + 1 ≠ 0 := by linarith
  have hγ5 : 2 * γ - 1 ≠ 0 := by linarith
  -- eliminate `y` and `z`
  have key : x * ((γ - 2) * (γ + 1) * (γ - 1 / 2)) =
      (γ ^ 2 - γ / 2 - 1) * p2 / 2 + (2 * γ + d) * q / 4 := by
    linear_combination (γ ^ 2 - γ / 2 - 1) * h1 + γ * h2 + (1 / 2) * h3
  rw [hp2, hq] at key
  have hden : (γ - 2) * (γ + 1) * (γ - 1 / 2) ≠ 0 := by
    have : γ - 1 / 2 ≠ 0 := by linarith
    exact mul_ne_zero (mul_ne_zero hγ2 hγ3) this
  apply mul_right_cancel₀ hden
  rw [key]
  field_simp
  ring

/-- Lemma B.1: substituting `2γ = n - d - 1` gives `E tr W⁻³ = μ_n`. -/
theorem third_moment_eq_μ (d n : ℝ) (hn : d + 5 < n) :
    let γ := (n - d - 1) / 2
    d * (2 * γ + d) * (γ + d) /
        (8 * γ * (γ - 1) * (γ - 2) * (γ + 1) * (2 * γ + 1)) = μ d n := by
  intro γ
  have hγ : 2 * γ = n - d - 1 := by simp only [γ]; ring
  have hg : 2 < γ := by simp only [γ]; linarith
  unfold μ
  rw [show n - d - 5 = 2 * (γ - 2) by linarith, show n - d - 3 = 2 * (γ - 1) by linarith,
    show n - d - 1 = 2 * γ by linarith, show n - d = 2 * γ + 1 by linarith,
    show n - 1 = 2 * γ + d by linarith,
    show n + d - 1 = 2 * (γ + d) by linarith]
  have : γ ≠ 0 := by linarith
  have : γ - 1 ≠ 0 := by linarith
  have : γ - 2 ≠ 0 := by linarith
  have : γ + 1 ≠ 0 := by linarith
  have : 2 * γ + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Lemma B.2: `E W⁻² = c_n I`, i.e. `d⁻¹ E p₂ = c_n` at `2γ = n - d - 1`. -/
theorem second_moment_eq_c (d n : ℝ) (hd : d ≠ 0) (hn : d + 3 < n) :
    let γ := (n - d - 1) / 2
    (d * (2 * γ + d) / (4 * γ * (γ - 1) * (2 * γ + 1))) / d = c d n := by
  intro γ
  have h2 : n - d - 3 ≠ 0 := by linarith
  have h3 : n - d - 1 ≠ 0 := by linarith
  have h4 : n - d ≠ 0 := by linarith
  have h2' : n - d - 1 - 2 ≠ 0 := by linarith
  have h4' : n - d - 1 + 1 ≠ 0 := by linarith
  simp only [γ, c]
  field_simp
  ring

/-! ### The scalar variance inequality (B.9) -/

/-- (B.9): for `x > 0`, `ℓ ≥ 0`,
`0 ≤ x/(x+ℓ)² - 1/x + 2ℓ/x² ≤ 3ℓ²/x³`. -/
theorem B9 (x ℓ : ℝ) (hx : 0 < x) (hℓ : 0 ≤ ℓ) :
    0 ≤ x / (x + ℓ) ^ 2 - 1 / x + 2 * ℓ / x ^ 2 ∧
      x / (x + ℓ) ^ 2 - 1 / x + 2 * ℓ / x ^ 2 ≤ 3 * ℓ ^ 2 / x ^ 3 := by
  have hxl : 0 < x + ℓ := by linarith
  have e : x / (x + ℓ) ^ 2 - 1 / x + 2 * ℓ / x ^ 2 =
      ℓ ^ 2 * (3 * x + 2 * ℓ) / (x ^ 2 * (x + ℓ) ^ 2) := by
    field_simp; ring
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : x * (3 * x + 2 * ℓ) ≤ 3 * (x + ℓ) ^ 2 := by nlinarith [sq_nonneg ℓ]
  have h2 : 0 ≤ ℓ ^ 2 * x ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this h2]

/-- The cheaper consequence used in Lemma B.5:
`0 ≤ 1/x - x/(x+ℓ)² ≤ 2ℓ/x²`. -/
theorem B9_coarse (x ℓ : ℝ) (hx : 0 < x) (hℓ : 0 ≤ ℓ) :
    0 ≤ 1 / x - x / (x + ℓ) ^ 2 ∧ 1 / x - x / (x + ℓ) ^ 2 ≤ 2 * ℓ / x ^ 2 := by
  have h := (B9 x ℓ hx hℓ).1
  have hxl : 0 < x + ℓ := by linarith
  refine ⟨?_, by linarith⟩
  rw [sub_nonneg, div_le_div_iff₀ (by positivity) hx]
  nlinarith [sq_nonneg ℓ, mul_nonneg hx.le hℓ]

/-! ### Quadratic proxy (B.2) -/

/-- The quadratic proxy `m_n(ℓ)` of (B.2). -/
noncomputable def mproxy (d σ2 A B n ℓ : ℝ) : ℝ :=
  σ2 * d / (n - d - 1) + c d n * (A * ℓ ^ 2 - 2 * σ2 * B * ℓ)

/-- `ℓ_∞ = σ²B/A`. -/
noncomputable def ℓinf (σ2 A B : ℝ) : ℝ := σ2 * B / A

/-- `K_G = σ⁴B²/A`. -/
noncomputable def KG (σ2 A B : ℝ) : ℝ := σ2 ^ 2 * B ^ 2 / A

/-- Minimum of the proxy: `m*_n = σ²d/(n-d-1) - K_G c_n`. -/
noncomputable def mstar (d σ2 A B n : ℝ) : ℝ := σ2 * d / (n - d - 1) - KG σ2 A B * c d n

/-- Completing the square: `m_n(ℓ) = m*_n + c_n A (ℓ - ℓ_∞)²`. -/
theorem mproxy_eq (d σ2 A B n ℓ : ℝ) (hA : A ≠ 0) :
    mproxy d σ2 A B n ℓ = mstar d σ2 A B n + c d n * A * (ℓ - ℓinf σ2 A B) ^ 2 := by
  unfold mproxy mstar KG ℓinf
  field_simp
  ring

theorem mproxy_at_ℓinf (d σ2 A B n : ℝ) (hA : A ≠ 0) :
    mproxy d σ2 A B n (ℓinf σ2 A B) = mstar d σ2 A B n := by
  rw [mproxy_eq d σ2 A B n _ hA]; simp

theorem c_pos (d n : ℝ) (hd : 0 ≤ d) (hn : d + 3 < n) : 0 < c d n := by
  unfold c
  apply div_pos (by linarith)
  have : 0 < n - d - 3 := by linarith
  have : 0 < n - d - 1 := by linarith
  have : 0 < n - d := by linarith
  positivity

theorem μ_pos (d n : ℝ) (hd : 0 < d) (hn : d + 5 < n) : 0 < μ d n := by
  unfold μ
  have : 0 < n - d - 5 := by linarith
  have : 0 < n - d - 3 := by linarith
  have : 0 < n - d - 1 := by linarith
  have : 0 < n - d := by linarith
  have : 0 < n - d + 1 := by linarith
  have : 0 < n - 1 := by linarith
  have : 0 < n + d - 1 := by linarith
  positivity

theorem mstar_le_mproxy (d σ2 A B n ℓ : ℝ) (hd : 0 ≤ d) (hA : 0 < A) (hn : d + 3 < n) :
    mstar d σ2 A B n ≤ mproxy d σ2 A B n ℓ := by
  rw [mproxy_eq d σ2 A B n ℓ hA.ne']
  have := c_pos d n hd hn
  have : 0 ≤ c d n * A * (ℓ - ℓinf σ2 A B) ^ 2 := by positivity
  linarith

end RidgeMonotonicity.AppendixB
