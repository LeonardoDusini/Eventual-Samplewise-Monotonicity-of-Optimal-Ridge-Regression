/-
Appendix E — extensions and supporting results.

Formalized here:
* E.2.1, Lemma E.12: the exact Neumann-type identity
  `S⁻¹ = I - H + H² - H³ S⁻¹`, `H = S - I`, in any ring (so for invertible matrices).
* E.2.1, Lemma E.13: the functional-calculus inequality
  `0 ≤ (1+x)⁻² - 1 + 2x ≤ 3x²` for `x ≥ 0`.
* E.3, **Proposition E.15 in full**: in one dimension the penalty `σ²/(qθ²)` minimizes the
  conditional risk for every design, the oracle risk is `σ² E (W_n + σ²/θ²)⁻¹`, the
  adjacent decrement is (E.42), and the learning curve is strictly decreasing at every
  `n` as soon as `P(z_{n+1} ≠ 0) > 0`. Only measurability of the covariates is assumed,
  no moment or small-ball conditions.
* E.4, Proposition E.16: the Frobenius Cauchy–Schwarz inequality and its consequences
  `J(G) ≤ tr(Σ⁻¹C⁻¹)` and `Eff ∈ (0, 1]`.
* The final asymptotic step of Theorem E.9 is `Asymptotic.oracle_laws` with
  `b₀ = σ²κ_z`; the step from (E.10) to (E.11) is `Asymptotic.adjacent_of_expansion`.
-/
import Mathlib

open MeasureTheory

namespace RidgeMonotonicity.AppendixE

/-! ### Lemma E.12 -/

/-- `S⁻¹ = 1 - H + H² - H³ S⁻¹` with `H = S - 1`, in any ring. -/
theorem neumann_three {R : Type*} [Ring R] (S : Rˣ) :
    ((S⁻¹ : Rˣ) : R) =
      1 - ((S : R) - 1) + ((S : R) - 1) ^ 2 - ((S : R) - 1) ^ 3 * ((S⁻¹ : Rˣ) : R) := by
  symm
  apply Units.eq_inv_of_mul_eq_one_right
  rw [sub_mul, mul_assoc, Units.inv_mul, mul_one]
  noncomm_ring

/-- Matrix form used in Lemma E.12. -/
theorem neumann_three_matrix {d : ℕ} (S : (Matrix (Fin d) (Fin d) ℝ)ˣ) :
    ((S⁻¹ : (Matrix (Fin d) (Fin d) ℝ)ˣ) : Matrix (Fin d) (Fin d) ℝ) =
      1 - ((S : Matrix _ _ ℝ) - 1) + ((S : Matrix _ _ ℝ) - 1) ^ 2 -
        ((S : Matrix _ _ ℝ) - 1) ^ 3 * ((S⁻¹ : (Matrix (Fin d) (Fin d) ℝ)ˣ) : Matrix _ _ ℝ) :=
  neumann_three S

/-! ### Lemma E.13 -/

theorem E13_scalar (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ 1 / (1 + x) ^ 2 - 1 + 2 * x ∧ 1 / (1 + x) ^ 2 - 1 + 2 * x ≤ 3 * x ^ 2 := by
  have h1 : 0 < (1 + x) ^ 2 := by positivity
  have e : 1 / (1 + x) ^ 2 - 1 + 2 * x = x ^ 2 * (3 + 2 * x) / (1 + x) ^ 2 := by
    field_simp; ring
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ h1]
  nlinarith [sq_nonneg x, mul_nonneg hx (sq_nonneg x), mul_nonneg (sq_nonneg x) (sq_nonneg x)]

/-! ### Proposition E.15 -/

/-- Conditional excess risk at raw penalty `ℓ` in the whitened scalar model:
`(ℓ²q²θ² + σ²W)/(W + ℓq)²`. -/
noncomputable def condRisk (q θ σ2 ℓ W : ℝ) : ℝ :=
  (ℓ ^ 2 * q ^ 2 * θ ^ 2 + σ2 * W) / (W + ℓ * q) ^ 2

/-- (E.40)–(E.41) pointwise: `ℓ* = σ²/(qθ²)` attains `σ²/(W + σ²/θ²)`. -/
theorem condRisk_opt (q θ σ2 W : ℝ) (hq : 0 < q) (hθ : θ ≠ 0) (hσ : 0 < σ2) (hW : 0 ≤ W) :
    condRisk q θ σ2 (σ2 / (q * θ ^ 2)) W = σ2 / (W + σ2 / θ ^ 2) := by
  unfold condRisk
  have hθ2 : 0 < θ ^ 2 := by positivity
  have : W + σ2 / θ ^ 2 ≠ 0 := by positivity
  have : W + σ2 / (q * θ ^ 2) * q ≠ 0 := by
    rw [show σ2 / (q * θ ^ 2) * q = σ2 / θ ^ 2 by field_simp]; positivity
  field_simp
  ring

/-- … and no penalty does better, for every realized design. -/
theorem condRisk_ge (q θ σ2 ℓ W : ℝ) (hq : 0 < q) (hθ : θ ≠ 0) (hσ : 0 < σ2) (hℓ : 0 < ℓ)
    (hW : 0 ≤ W) : σ2 / (W + σ2 / θ ^ 2) ≤ condRisk q θ σ2 ℓ W := by
  unfold condRisk
  have hθ2 : 0 < θ ^ 2 := by positivity
  rw [show σ2 / (W + σ2 / θ ^ 2) = σ2 * θ ^ 2 / (W * θ ^ 2 + σ2) by field_simp]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hW (sq_nonneg (ℓ * q * θ ^ 2 - σ2))]

/-- A uniform bound making every fixed positive penalty integrable. -/
theorem condRisk_le (q θ σ2 ℓ W : ℝ) (hq : 0 < q) (hσ : 0 < σ2) (hℓ : 0 < ℓ) (hW : 0 ≤ W) :
    condRisk q θ σ2 ℓ W ≤ θ ^ 2 + σ2 / (4 * (ℓ * q)) := by
  unfold condRisk
  set t := ℓ * q with ht
  have ht0 : 0 < t := by positivity
  have hd : 0 < (W + t) ^ 2 := by positivity
  rw [add_div]
  have h1 : ℓ ^ 2 * q ^ 2 * θ ^ 2 / (W + t) ^ 2 ≤ θ ^ 2 := by
    rw [div_le_iff₀ hd, show ℓ ^ 2 * q ^ 2 * θ ^ 2 = t ^ 2 * θ ^ 2 by rw [ht]; ring]
    nlinarith [sq_nonneg θ, mul_nonneg (sq_nonneg θ) (mul_nonneg hW ht0.le), sq_nonneg W,
      mul_nonneg (sq_nonneg θ) (sq_nonneg W)]
  have h2 : σ2 * W / (W + t) ^ 2 ≤ σ2 / (4 * t) := by
    rw [div_le_div_iff₀ hd (by positivity)]
    nlinarith [mul_nonneg hσ.le (sq_nonneg (W - t))]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `W_n = Σ_{i<n} z_i²`, nested in `n`. -/
noncomputable def Wsum (z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, z i ω ^ 2

omit [MeasurableSpace Ω] in
theorem Wsum_nonneg (z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : 0 ≤ Wsum z n ω :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [MeasurableSpace Ω] in
theorem Wsum_succ (z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Wsum z (n + 1) ω = Wsum z n ω + z n ω ^ 2 := by
  unfold Wsum; rw [Finset.sum_range_succ]

theorem measurable_Wsum (z : ℕ → Ω → ℝ) (hz : ∀ i, Measurable (z i)) (n : ℕ) :
    Measurable (Wsum z n) := by
  unfold Wsum
  exact Finset.measurable_sum _ fun i _ => (hz i).pow_const 2

/-- The optimized risk `r_n(q) = σ² E (W_n + σ²/θ²)⁻¹` of (E.41). -/
noncomputable def rOpt (P : Measure Ω) (z : ℕ → Ω → ℝ) (σ2 θ : ℝ) (n : ℕ) : ℝ :=
  ∫ ω, σ2 / (Wsum z n ω + σ2 / θ ^ 2) ∂P

theorem integrable_opt (z : ℕ → Ω → ℝ) (hz : ∀ i, Measurable (z i)) (σ2 c : ℝ)
    (hσ : 0 < σ2) (hc : 0 < c) (n : ℕ) :
    Integrable (fun ω => σ2 / (Wsum z n ω + c)) P := by
  have hm := measurable_Wsum z hz n
  refine (integrable_const (σ2 / c)).mono' ?_ (ae_of_all _ fun ω => ?_)
  · exact ((hm.add_const c).const_div σ2).aestronglyMeasurable
  · have hW := Wsum_nonneg z n ω
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left hσ.le hc (by linarith)

/-- **Proposition E.15, oracle optimality.** For every positive raw penalty `ℓ`,
the expected risk is at least `r_n(q)`, with equality at `ℓ* = σ²/(qθ²)`. -/
theorem E15_oracle (z : ℕ → Ω → ℝ) (hz : ∀ i, Measurable (z i)) (q θ σ2 : ℝ)
    (hq : 0 < q) (hθ : θ ≠ 0) (hσ : 0 < σ2) (n : ℕ) :
    (∀ ℓ, 0 < ℓ → rOpt P z σ2 θ n ≤ ∫ ω, condRisk q θ σ2 ℓ (Wsum z n ω) ∂P) ∧
      ∫ ω, condRisk q θ σ2 (σ2 / (q * θ ^ 2)) (Wsum z n ω) ∂P = rOpt P z σ2 θ n := by
  have hc : 0 < σ2 / θ ^ 2 := by positivity
  refine ⟨fun ℓ hℓ => ?_, ?_⟩
  · have hm := measurable_Wsum z hz n
    have hint : Integrable (fun ω => condRisk q θ σ2 ℓ (Wsum z n ω)) P := by
      refine (integrable_const (θ ^ 2 + σ2 / (4 * (ℓ * q)))).mono' ?_
        (ae_of_all _ fun ω => ?_)
      · unfold condRisk
        exact (((measurable_const.add (measurable_const.mul hm)).div
          ((hm.add_const _).pow_const 2))).aestronglyMeasurable
      · have hW := Wsum_nonneg z n ω
        have h0 : 0 ≤ condRisk q θ σ2 ℓ (Wsum z n ω) := by unfold condRisk; positivity
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
        exact condRisk_le q θ σ2 ℓ _ hq hσ hℓ hW
    exact integral_mono (integrable_opt z hz σ2 _ hσ hc n) hint
      fun ω => condRisk_ge q θ σ2 ℓ _ hq hθ hσ hℓ (Wsum_nonneg z n ω)
  · unfold rOpt
    congr 1
    funext ω
    exact condRisk_opt q θ σ2 _ hq hθ hσ (Wsum_nonneg z n ω)

/-- **(E.42).** The exact adjacent decrement under the nested-sample coupling. -/
theorem E42 (z : ℕ → Ω → ℝ) (hz : ∀ i, Measurable (z i)) (θ σ2 : ℝ) (hθ : θ ≠ 0)
    (hσ : 0 < σ2) (n : ℕ) :
    rOpt P z σ2 θ n - rOpt P z σ2 θ (n + 1) =
      ∫ ω, σ2 * z n ω ^ 2 /
        ((Wsum z n ω + σ2 / θ ^ 2) * (Wsum z (n + 1) ω + σ2 / θ ^ 2)) ∂P := by
  have hc : 0 < σ2 / θ ^ 2 := by positivity
  unfold rOpt
  rw [← integral_sub (integrable_opt z hz σ2 _ hσ hc n) (integrable_opt z hz σ2 _ hσ hc (n + 1))]
  congr 1
  funext ω
  have h0 := Wsum_nonneg z n ω
  have h1 := Wsum_nonneg z (n + 1) ω
  have : Wsum z n ω + σ2 / θ ^ 2 ≠ 0 := by positivity
  have : Wsum z (n + 1) ω + σ2 / θ ^ 2 ≠ 0 := by positivity
  rw [Wsum_succ] at *
  field_simp
  ring

/-- **Proposition E.15, strict monotonicity at every sample size.** -/
theorem E15_strict (z : ℕ → Ω → ℝ) (hz : ∀ i, Measurable (z i)) (θ σ2 : ℝ) (hθ : θ ≠ 0)
    (hσ : 0 < σ2) (n : ℕ) (hpos : 0 < P {ω | z n ω ≠ 0}) :
    rOpt P z σ2 θ (n + 1) < rOpt P z σ2 θ n := by
  have hc : 0 < σ2 / θ ^ 2 := by positivity
  rw [← sub_pos, E42 z hz θ σ2 hθ hσ n]
  set f := fun ω => σ2 * z n ω ^ 2 /
    ((Wsum z n ω + σ2 / θ ^ 2) * (Wsum z (n + 1) ω + σ2 / θ ^ 2)) with hf
  have hf0 : 0 ≤ f := fun ω => by
    have := Wsum_nonneg z n ω
    have := Wsum_nonneg z (n + 1) ω
    simp only [hf]; positivity
  have hfi : Integrable f P := by
    have := (integrable_opt z hz σ2 _ hσ hc n (P := P)).sub
      (integrable_opt z hz σ2 _ hσ hc (n + 1))
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.sub_apply]
    have h0 := Wsum_nonneg z n ω
    have h1 := Wsum_nonneg z (n + 1) ω
    have : Wsum z n ω + σ2 / θ ^ 2 ≠ 0 := by positivity
    have : Wsum z (n + 1) ω + σ2 / θ ^ 2 ≠ 0 := by positivity
    simp only [hf]
    rw [Wsum_succ] at *
    field_simp
    ring
  rw [integral_pos_iff_support_of_nonneg hf0 hfi]
  have : Function.support f = {ω | z n ω ≠ 0} := by
    ext ω
    have := Wsum_nonneg z n ω
    have := Wsum_nonneg z (n + 1) ω
    simp only [Function.mem_support, hf, Set.mem_ofPred_eq, ne_eq, div_eq_zero_iff,
      mul_eq_zero, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true, hσ.ne', false_or]
    constructor
    · intro h hz0; exact h (Or.inl hz0)
    · intro h h'
      rcases h' with h' | h'
      · exact h h'
      · have : 0 < (Wsum z n ω + σ2 / θ ^ 2) * (Wsum z (n + 1) ω + σ2 / θ ^ 2) := by
          positivity
        rcases h' with h' | h' <;> nlinarith
  rw [this]
  exact hpos

/-! ### Proposition E.16 -/

open Matrix

/-- Frobenius Cauchy–Schwarz: `⟨A,B⟩_F² ≤ ‖A‖_F² ‖B‖_F²`. -/
theorem frobenius_cs {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    (Matrix.trace (Aᵀ * B)) ^ 2 ≤ Matrix.trace (Aᵀ * A) * Matrix.trace (Bᵀ * B) := by
  have key := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (n × m))
    (fun p => A p.2 p.1) (fun p => B p.2 p.1)
  simp only [Fintype.sum_prod_type] at key
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  simpa [sq] using key

/-- `J(G) = b(G)²/a_C(G) ≤ tr(Σ⁻¹C⁻¹)`, given the Frobenius representation of the proof
(`⟨A,B⟩ = b(G)`, `‖A‖² = a_C(G)`, `‖B‖² = tr(Σ⁻¹C⁻¹)`). -/
theorem J_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ)
    (ha : 0 < Matrix.trace (Aᵀ * A)) :
    (Matrix.trace (Aᵀ * B)) ^ 2 / Matrix.trace (Aᵀ * A) ≤ Matrix.trace (Bᵀ * B) := by
  rw [div_le_iff₀ ha, mul_comm]
  exact frobenius_cs A B

/-- The scale-free efficiency lies in `(0, 1]`. -/
theorem efficiency_mem {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ)
    (ha : 0 < Matrix.trace (Aᵀ * A)) (hb : Matrix.trace (Aᵀ * B) ≠ 0)
    (hT : 0 < Matrix.trace (Bᵀ * B)) :
    0 < (Matrix.trace (Aᵀ * B)) ^ 2 / (Matrix.trace (Aᵀ * A) * Matrix.trace (Bᵀ * B)) ∧
      (Matrix.trace (Aᵀ * B)) ^ 2 / (Matrix.trace (Aᵀ * A) * Matrix.trace (Bᵀ * B)) ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  exact frobenius_cs A B

/-- The second-order cost of misspecification is nonnegative:
`σ⁴ T (1 - Eff)/n² ≥ 0`. -/
theorem misspecification_cost_nonneg (σ2 T eff n : ℝ) (heff : eff ≤ 1) (hT : 0 ≤ T) :
    0 ≤ σ2 ^ 2 * T * (1 - eff) / n ^ 2 := by
  have : 0 ≤ 1 - eff := by linarith
  positivity

end RidgeMonotonicity.AppendixE
