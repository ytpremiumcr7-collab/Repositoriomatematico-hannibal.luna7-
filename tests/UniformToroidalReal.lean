module

import MathAudit
import Mathlib.Tactic.NormNum

open AuditoriaUsuario

example : uniformToroidalProbReal (7 : Fin 17) (-1 / 4 : ℝ) = 0 := by
  rw [p_uniforme_real]
  norm_num

example : uniformToroidalProbReal (7 : Fin 17) (9 / 2 : ℝ) = 9 / 17 := by
  rw [p_uniforme_real_nonneg _ _ (by norm_num)]
  have hf : ⌊(9 / 2 : ℝ)⌋₊ = 4 := (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)
  rw [hf]
  norm_num

example : uniformToroidalProbReal (0 : Fin 16) (15 / 2 : ℝ) = 15 / 16 := by
  rw [p_uniforme_real_nonneg _ _ (by norm_num)]
  have hf : ⌊(15 / 2 : ℝ)⌋₊ = 7 := (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)
  rw [hf]
  norm_num

example : uniformToroidalProbReal (0 : Fin 16) (8 : ℝ) = 1 := by
  rw [p_uniforme_real_nonneg _ _ (by norm_num)]
  norm_num

#print axioms card_toroidal_ball_real
#print axioms p_uniforme_real
#print axioms p_uniforme_real_nonneg

example : uniformToroidalProbReal (7 : Fin 17) (8 : ℝ) = 1 := by
  rw [p_uniforme_real_eq_one_iff]
  norm_num

#print axioms p_uniforme_real_eq_one_iff
