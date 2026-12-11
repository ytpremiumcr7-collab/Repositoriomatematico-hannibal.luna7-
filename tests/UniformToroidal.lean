module

import MathAudit
import Mathlib.Tactic.NormNum

open AuditoriaUsuario

example : ((Finset.range 16).filter (fun a => min a (16 - a) ≤ 4)).card = 9 := by
  rw [card_min_le_all]
  norm_num

example : ((Finset.range 17).filter (fun a => min a (17 - a) ≤ 4)).card = 9 := by
  rw [card_min_le_all]
  norm_num

example : ((Finset.range 3329).filter (fun a => min a (3329 - a) ≤ 832)).card = 1665 := by
  rw [card_min_le_all]
  norm_num

-- Nonzero center, equality at the odd-modulus transition, and degenerate modulus.
example : uniformToroidalProb (7 : Fin 17) 4 = 9 / 17 := by rw [p_uniforme]; norm_num
example : uniformToroidalProb (7 : Fin 17) 8 = 1 := by rw [p_uniforme]; norm_num
example : uniformToroidalProb (0 : Fin 16) 8 = 1 := by rw [p_uniforme]; norm_num
example : uniformToroidalProb (0 : Fin 1) 0 = 1 := by rw [p_uniforme]; norm_num
example : uniformToroidalProb (7 : Fin 17) 0 = 1 / 17 := by rw [p_uniforme]; norm_num
example : toroidalDistance (0 : Fin 17) (16 : Fin 17) = 1 := by decide

#print axioms card_min_le_all
#print axioms card_min_le
#print axioms fin_sub_val_as_int_mod
#print axioms card_toroidal_ball
#print axioms p_uniforme
#print axioms acc_q16
#print axioms acc_q17
#print axioms acc_q3329
