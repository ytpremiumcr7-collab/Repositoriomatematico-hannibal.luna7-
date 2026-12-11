import MathAudit

open Real Finset AuditoriaUsuario

example : (b2Bisect (fun t => 3 - t) 1 2 1).1 = 3/2 := by
  norm_num [b2Bisect,b2BisectStep]

example (z : Fin 2 → ℝ) :
    ∃! x : ℝ, 0 < x ∧ T_B2_map z 2 0 x = x := by
  apply r64b_B2_nonpos_unique_fixed_without_contraction
  · norm_num
  · norm_num [B2TemperatureLower]

#print axioms two_point_gram_tau
#print axioms b2BisectStep_contains_and_halves
#print axioms b2Bisect_certified
#print axioms two_point_gram_rows_symmetric
#print axioms two_point_gram_tau_strictly_exceeds_uniform
