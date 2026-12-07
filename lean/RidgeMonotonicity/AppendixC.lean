/-
Appendix C — generalized ridge and dropout.

* C.3: the exact dropout representation (4.7). For masks with the Bernoulli(γ) first
  and second moments, the mask-averaged squared loss equals the squared loss plus the
  empirical-diagonal penalty `((1-γ)/γ) Σⱼ xⱼ² bⱼ²`. Proved over an arbitrary
  probability space for one observation; (4.7) is its sum over observations.
* C.4: the reparametrization `ℓ = n(1-γ)/γ`, the identity `1 - γ = ℓ/(n+ℓ)`, and the
  drop-probability law `n(1 - γ*_n) → ℓ_drop` whenever `ℓ*_n → ℓ_drop` (4.12).

The fixed- and stable-geometry oracle laws of C.1–C.2 are the instances
`RidgeMonotonicity.Asymptotic.theorem_C1` / `oracle_laws`.
-/
import Mathlib

open MeasureTheory Filter Topology

namespace RidgeMonotonicity.AppendixC

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {d : ℕ}

/-- The algebra of second moments: `Σⱼₖ aⱼaₖ Mⱼₖ = (γ Σ a)² + (γ - γ²) Σ a²`
for `Mⱼₖ = γ` on the diagonal and `γ²` off it. -/
theorem second_moment_sum (a : Fin d → ℝ) (γ : ℝ) :
    ∑ j, ∑ k, a j * a k * (if j = k then γ else γ ^ 2) =
      (∑ j, a j * γ) ^ 2 + (γ - γ ^ 2) * ∑ j, a j ^ 2 := by
  have h : ∀ j k, a j * a k * (if j = k then γ else γ ^ 2) =
      (a j * γ) * (a k * γ) + if j = k then (γ - γ ^ 2) * a j ^ 2 else 0 := by
    intro j k
    split_ifs with hjk
    · subst hjk; ring
    · ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [sq (∑ j, a j * γ), Finset.sum_mul_sum, Finset.mul_sum]

/-- **(4.7) for one observation.** Only the first two mask moments are used:
`E mⱼ = γ`, `E mⱼ mₖ = γ²` for `j ≠ k`, `E mⱼ² = γ`. -/
theorem dropout_single (m : Fin d → Ω → ℝ) (γ y : ℝ) (x b : Fin d → ℝ) (hγ : γ ≠ 0)
    (hint : ∀ j k, Integrable (fun ω => m j ω * m k ω) P)
    (hint1 : ∀ j, Integrable (m j) P)
    (h1 : ∀ j, ∫ ω, m j ω ∂P = γ)
    (h2 : ∀ j k, ∫ ω, m j ω * m k ω ∂P = if j = k then γ else γ ^ 2) :
    ∫ ω, (y - ∑ j, γ⁻¹ * m j ω * x j * b j) ^ 2 ∂P =
      (y - ∑ j, x j * b j) ^ 2 + (1 - γ) / γ * ∑ j, x j ^ 2 * b j ^ 2 := by
  set a : Fin d → ℝ := fun j => γ⁻¹ * x j * b j with ha
  have hpt : (fun ω => (y - ∑ j, γ⁻¹ * m j ω * x j * b j) ^ 2) = fun ω =>
      y ^ 2 - 2 * y * ∑ j, a j * m j ω + ∑ j, ∑ k, a j * a k * (m j ω * m k ω) := by
    funext ω
    have : ∑ j, γ⁻¹ * m j ω * x j * b j = ∑ j, a j * m j ω := by
      apply Finset.sum_congr rfl; intro j _; simp only [ha]; ring
    rw [this, sub_sq, sq (∑ j, a j * m j ω), Finset.sum_mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _; ring
  have iL : Integrable (fun ω => ∑ j, a j * m j ω) P :=
    integrable_finsetSum _ fun j _ => (hint1 j).const_mul (a j)
  have iQ : Integrable (fun ω => ∑ j, ∑ k, a j * a k * (m j ω * m k ω)) P :=
    integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => (hint j k).const_mul _
  have hlin : ∫ ω, (∑ j, a j * m j ω) ∂P = ∑ j, a j * γ := by
    rw [integral_finsetSum _ fun j _ => (hint1 j).const_mul (a j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, h1]
  have hquad : ∫ ω, (∑ j, ∑ k, a j * a k * (m j ω * m k ω)) ∂P =
      ∑ j, ∑ k, a j * a k * (if j = k then γ else γ ^ 2) := by
    rw [integral_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => (hint j k).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => (hint j k).const_mul _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, h2]
  have hc : ∫ _ω, y ^ 2 ∂P = y ^ 2 := by simp
  have iS : Integrable (fun ω => y ^ 2 - 2 * y * ∑ j, a j * m j ω) P :=
    (integrable_const _).sub (iL.const_mul _)
  have hS : ∫ ω, (y ^ 2 - 2 * y * ∑ j, a j * m j ω) ∂P = y ^ 2 - 2 * y * ∑ j, a j * γ := by
    rw [integral_sub (integrable_const _) (iL.const_mul _), hc, integral_const_mul, hlin]
  rw [hpt, integral_add iS iQ, hS, hquad, second_moment_sum]
  have hs1 : ∑ j, a j * γ = ∑ j, x j * b j :=
    Finset.sum_congr rfl fun j _ => by simp only [ha]; field_simp
  have hs2 : ∑ j, a j ^ 2 = (γ⁻¹) ^ 2 * ∑ j, x j ^ 2 * b j ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [ha]; ring
  rw [hs1, hs2]
  field_simp
  ring

/-! ### C.4: the drop-probability law -/

/-- With `γ = n/(n+ℓ)`, `ℓ = n(1-γ)/γ` and `1 - γ = ℓ/(n+ℓ)`. -/
theorem retention_reparam (n ℓ : ℝ) (hn : 0 < n) (hℓ : 0 ≤ ℓ) :
    ℓ = n * (1 - n / (n + ℓ)) / (n / (n + ℓ)) ∧ 1 - n / (n + ℓ) = ℓ / (n + ℓ) := by
  have : n + ℓ ≠ 0 := by positivity
  constructor <;> field_simp <;> ring

/-- (4.12): if the effective oracle penalties converge, `ℓ*_n → ℓ_drop`, then the
optimal retention probabilities `γ*_n = n/(n+ℓ*_n)` satisfy `n(1 - γ*_n) → ℓ_drop`. -/
theorem drop_probability_law (ℓs : ℕ → ℝ) (Ld : ℝ) (hpos : ∀ n, 0 ≤ ℓs n)
    (h : Tendsto ℓs atTop (𝓝 Ld)) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - n / (n + ℓs n))) atTop (𝓝 Ld) := by
  have hdiv : Tendsto (fun n : ℕ => ℓs n / n) atTop (𝓝 0) :=
    h.div_atTop tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => ℓs n / (1 + ℓs n / n)) atTop (𝓝 (Ld / (1 + 0))) :=
    h.div (tendsto_const_nhds.add hdiv) (by norm_num)
  rw [add_zero, div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have := hpos n
  have : (n : ℝ) + ℓs n ≠ 0 := by positivity
  have : (1 : ℝ) + ℓs n / n ≠ 0 := by positivity
  field_simp
  ring

/-- The optimal retention probability is eventually positive (indeed, it tends to 1). -/
theorem retention_pos (n ℓ : ℝ) (hn : 0 < n) (hℓ : 0 ≤ ℓ) : 0 < n / (n + ℓ) := by
  positivity

end RidgeMonotonicity.AppendixC
