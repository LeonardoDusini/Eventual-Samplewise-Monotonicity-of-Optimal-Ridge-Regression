/-
Appendix B.5 — the dimension-uniform multiplier `C⋆` of Corollary B.10.

We formalize the seven admissibility inequalities (B.28)–(B.30), define `C⋆` as the
least admissible integer `C ≥ 12` (B.31), and prove that for the unit-normalized
family `s = s̄ = α = ᾱ = χ̄ = 1` the paper's value is exact: `C⋆ = 336`.
(The paper says only that 336 is "permitted"; here 335 and everything below it are
shown to fail the last condition of (B.30), so 336 is the minimum.)
-/
import Mathlib

namespace RidgeMonotonicity.AppendixB.Uniform

open Classical

noncomputable def κbar (C : ℝ) : ℝ := 1 + 2 / Real.sqrt C + 2 / C
noncomputable def ω (C : ℝ) : ℝ := (1 - C⁻¹) * (1 - 2 * C⁻¹) * (1 - 4 * C⁻¹)

/-- `L₊ = s̄/α`. -/
noncomputable def Lp (sb α : ℝ) : ℝ := sb / α

noncomputable def Φ (sb α χ C : ℝ) : ℝ := (κbar C + 3 * χ * Lp sb α / C) ^ 2 / ω C

noncomputable def KΨ (sb α χ : ℝ) : ℝ := 56 * χ * Lp sb α + 3 * sb * χ ^ 2 / α

noncomputable def KE (sb α αb χ : ℝ) : ℝ :=
  18 * χ * αb * Lp sb α ^ 3 + 3 * sb * χ ^ 2 * Lp sb α ^ 2

/-- Admissibility (B.28)–(B.30). -/
structure Admissible (s sb α αb χ C : ℝ) : Prop where
  b28a : 3 * χ * Lp sb α < C
  b28b : Φ sb α χ C < 3 / 2
  b29a : 4 * sb / C < α / (χ ^ 2 * (κbar C + 1) ^ 2)
  b29b : sb / (C - 2) < α / (χ ^ 2 * (κbar C + 1) ^ 2)
  b30a : 3 * KΨ sb α χ / C < 1
  b30b : 64 * αb * Lp sb α ^ 2 / (s * C) ≤ 1 / 2
  b30c : 4 * KE sb α αb χ / (s * C) ≤ 1 / 4

/-- The predicate whose least witness is `C⋆` in (B.31). -/
def IsAdm (s sb α αb χ : ℝ) (C : ℕ) : Prop := 12 ≤ C ∧ Admissible s sb α αb χ C

/-- `C⋆` of (B.31), given that some admissible integer exists (the paper's limit
argument). -/
noncomputable def Cstar (s sb α αb χ : ℝ) (h : ∃ C, IsAdm s sb α αb χ C) : ℕ := Nat.find h

private lemma sqrt336_ge : (18 : ℝ) ≤ Real.sqrt 336 := by
  rw [show (18 : ℝ) = Real.sqrt (18 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_le_sqrt (by norm_num)

private lemma κbar336_bounds : 1 ≤ κbar 336 ∧ κbar 336 ≤ 1 + 1 / 9 + 1 / 168 := by
  unfold κbar
  have hs := sqrt336_ge
  have hpos : 0 < Real.sqrt 336 := by linarith
  have h1 : 2 / Real.sqrt 336 ≤ 1 / 9 := by
    rw [div_le_iff₀ hpos]; linarith
  have h2 : 0 ≤ 2 / Real.sqrt 336 := by positivity
  constructor <;> norm_num <;> linarith

/-- The unit family: all seven inequalities hold at `C = 336`. -/
theorem admissible_unit_336 : Admissible 1 1 1 1 1 336 := by
  obtain ⟨hk1, hk2⟩ := κbar336_bounds
  have hLp : Lp 1 1 = 1 := by unfold Lp; norm_num
  have hω : ω 336 = 335 / 336 * (334 / 336) * (332 / 336) := by unfold ω; norm_num
  have hω0 : 0 < ω 336 := by rw [hω]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hLp]; norm_num
  · unfold Φ
    rw [hLp, div_lt_iff₀ hω0]
    have h0 : 0 ≤ κbar 336 + 3 * 1 * 1 / 336 := by linarith
    have hb : κbar 336 + 3 * 1 * 1 / 336 ≤ 1 + 1 / 9 + 1 / 168 + 3 / 336 := by linarith
    have := pow_le_pow_left₀ h0 hb 2
    rw [hω]
    nlinarith
  · rw [lt_div_iff₀ (by positivity)]
    have h0 : 0 ≤ κbar 336 + 1 := by linarith
    have := pow_le_pow_left₀ h0 (show κbar 336 + 1 ≤ 2 + 1 / 9 + 1 / 168 by linarith) 2
    nlinarith
  · rw [lt_div_iff₀ (by positivity)]
    have h0 : 0 ≤ κbar 336 + 1 := by linarith
    have := pow_le_pow_left₀ h0 (show κbar 336 + 1 ≤ 2 + 1 / 9 + 1 / 168 by linarith) 2
    nlinarith
  · unfold KΨ; rw [hLp]; norm_num
  · rw [hLp]; norm_num
  · unfold KE; rw [hLp]; norm_num

/-- For the unit family the last condition of (B.30) reads `84/C ≤ 1/4`. -/
theorem unit_b30c_iff (C : ℝ) (hC : 0 < C) :
    4 * KE 1 1 1 1 / (1 * C) ≤ 1 / 4 ↔ 336 ≤ C := by
  unfold KE Lp
  norm_num
  rw [div_le_iff₀ hC]
  constructor <;> intro h <;> linarith

theorem exists_adm_unit : ∃ C, IsAdm 1 1 1 1 1 C :=
  ⟨336, by norm_num, by exact_mod_cast admissible_unit_336⟩

/-- **`C⋆ = 336`** for the unit-normalized family. -/
theorem Cstar_unit : Cstar 1 1 1 1 1 exists_adm_unit = 336 := by
  unfold Cstar
  rw [Nat.find_eq_iff]
  refine ⟨⟨by norm_num, by exact_mod_cast admissible_unit_336⟩, ?_⟩
  rintro m hm ⟨h12, hadm⟩
  have hpos : (0 : ℝ) < m := by
    have : (12 : ℝ) ≤ m := by exact_mod_cast h12
    linarith
  have := (unit_b30c_iff m hpos).1 hadm.b30c
  have : (m : ℝ) < 336 := by exact_mod_cast hm
  linarith

end RidgeMonotonicity.AppendixB.Uniform
