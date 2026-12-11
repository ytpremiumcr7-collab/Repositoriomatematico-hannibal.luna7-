module

import MathAudit
import Mathlib.Tactic.NormNum

open AuditoriaUsuario Real

private def z01 (i : Fin 2) : ℝ := if i = 0 then 0 else 1

private lemma z01_lo (i : Fin 2) : 0 ≤ z01 i := by unfold z01; split <;> norm_num
private lemma z01_hi (i : Fin 2) : z01 i ≤ 1 := by unfold z01; split <;> norm_num

-- Nonconstant logits; no separate contraction hypothesis.
example : ∃ T ∈ Set.Icc (1 : ℝ) (1 + log 2), 0 < T ∧
    T_B2_map z01 1 1 T = T ∧ T_B2_converges z01 1 1 T := by
  obtain ⟨T, hI, hT, hfix, hconv, _⟩ :=
    r64b_B2_fixed_point_of_logit_range z01 1 1 0 1 (by norm_num) (by norm_num)
      z01_lo z01_hi (by norm_num)
  refine ⟨T, ?_, hT, hfix, hconv⟩
  simpa using hI

-- A negative coefficient is allowed when the invariant lower bound is positive.
example : ∃ T, 0 < T ∧ T_B2_map z01 2 (-1) T = T ∧ T_B2_converges z01 2 (-1) T := by
  have hlog : log (2 : ℝ) < 1 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  have hLval : B2TemperatureLower 2 2 (-1) = 2 - log 2 := by
    unfold B2TemperatureLower
    norm_num [min_eq_right (by norm_num : (-1 : ℝ) ≤ 0)]
    ring
  have hL : (1 : ℝ) ≤ B2TemperatureLower 2 2 (-1) := by rw [hLval]; linarith
  have hsmall : |(-1 : ℝ)| * (1 - 0)^2 < 4 * (B2TemperatureLower 2 2 (-1))^3 := by
    calc
      _ = 1 := by norm_num
      _ < 4 * (1 : ℝ)^3 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hL 3) (by norm_num)
  obtain ⟨T, _, hT, hfix, hconv, _⟩ :=
    r64b_B2_fixed_point_of_logit_range_signed z01 2 (-1) 0 1
      (lt_of_lt_of_le (by norm_num) hL) z01_lo z01_hi hsmall
  exact ⟨T, hT, hfix, hconv⟩

#print axioms betaVariance_le_range_sq_div_four
#print axioms hasDerivAt_entropy_temperature
#print axioms hasDerivAt_B2_map
#print axioms r64b_B2_fixed_point_of_logit_range
#print axioms r64b_B2_fixed_point_of_logit_range_signed

-- This parameter choice fails the simple sufficient bound K < 1, but convergence still follows.
example : (B2LipschitzBound 1 10 0 1 ≥ 1) ∧
    ∃ T, 0 < T ∧ T_B2_map z01 1 10 T = T ∧ T_B2_converges z01 1 10 T := by
  refine ⟨by norm_num [B2LipschitzBound], ?_⟩
  obtain ⟨T, _, hT, hfix, hconv, _⟩ :=
    r64b_B2_converges_without_contraction z01 1 10 (by norm_num) (by norm_num)
  exact ⟨T, hT, hfix, hconv⟩

#print axioms r64b_B2_converges_without_contraction
