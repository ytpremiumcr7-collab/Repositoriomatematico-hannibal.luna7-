import MathAudit

open Finset Real AuditoriaUsuario

example (p U : Fin 2 → ℝ) (Q : Fin 2 → Fin 2 → ℝ)
    (hp : ∀ i, 0 < p i) (hQ : rowMarkov Q) (hb : detailedBalance p Q) :
    finiteMH (fun k => p k * exp (-2 * U k)) Q 0 1 =
      Q 0 1 * min 1 (exp (-2 * (U 1 - U 0))) :=
  reversible_energy_tilt_acceptance p U 2 Q hp hQ hb 0 1 (by decide)

example (z : Fin 2 → ℝ) :
    penaltyReadout univ z (![0,1] : Fin 2 → ℝ) ![0,1] 1 <
      penaltyReadout univ z (![0,1] : Fin 2 → ℝ) ![0,1] 0 := by
  apply penaltyReadout_self_strictAnti _ _ _
  · refine ⟨0, mem_univ _, 1, mem_univ _, ?_⟩
    norm_num
  · norm_num

example (z : Fin 1 → ℝ) :
    ∃! T : ℝ, 0 < T ∧ T_B2_map z 1 (-10) T = T := by
  refine r64b_B2_nonpos_unique_fixed_without_contraction z 1 (-10) (by norm_num) ?_
  norm_num [B2TemperatureLower]

example (x : Fin 2 → Fin 3 → ℝ) (w : Fin 2 → ℝ) (hw : ∀ i, 0 < w i) :
    finiteMH (fun k => kernelRowMass (gramScore x) k * w k)
      (fun k => softmax (gramScore x k)) 0 1 =
      softmax (gramScore x 0) 1 * min 1 (w 1 / w 0) :=
  symmetric_scores_reversible_tilt _ (gramScore_symm x) w hw 0 1 (by decide)

#print axioms symmetric_scores_reversible_tilt
#print axioms reversible_tilt_acceptance
#print axioms reversible_tilt_stationary
#print axioms reversible_energy_tilt_acceptance
#print axioms penaltyReadout_eq_weightedValue
#print axioms penaltyReadout_hasDerivAt_covariance
#print axioms penaltyReadout_self_deriv
#print axioms penaltyReadout_self_strictAnti
#print axioms B2_map_antitoneOn_positive
#print axioms r64b_B2_positive_fixed_exists_without_contraction
#print axioms r64b_B2_nonpos_unique_fixed_without_contraction
#print axioms B2_nonpos_error_le_residual
