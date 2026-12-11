module

import MathAudit
import Mathlib.Tactic.NormNum

open AuditoriaUsuario

example : ((3 : ℤ) * 6 - 1) % 17 = 0 ∧ ((3 : ℝ) * 6 - 1)^2 = 289 := by
  norm_num

-- Nonzero orthogonal residual with an injective model and a unique minimizer at zero.
example : leastSquaresOrthError ≠ 0 := leastSquares_nonzero_error_counterexample.2.1

example : ¬ DifferentiableAt ℝ (circularDistanceWindow 2) 0 :=
  not_differentiableAt_circular_coincidence 2 (by norm_num)

example : ¬ DifferentiableAt ℝ (fun t : ℝ => circularDistanceWindow 2 (1+t)) 0 := by
  have h := not_differentiableAt_circular_antipodal_chart 2 (by norm_num)
  norm_num at h
  exact h

#print axioms AuditoriaUsuario.leastSquares_displacement
#print axioms AuditoriaUsuario.leastSquares_reference_min_iff_orthogonal
#print axioms AuditoriaUsuario.leastSquares_reference_strict_of_injective_orthogonal
#print axioms AuditoriaUsuario.leastSquares_exists_improvement_iff_not_orthogonal
#print axioms AuditoriaUsuario.leastSquares_nonzero_error_counterexample
#print axioms AuditoriaUsuario.modular_residual_nonzero_multiple
#print axioms AuditoriaUsuario.circularDistanceWindow_near_zero
#print axioms AuditoriaUsuario.circularDistanceWindow_near_antipode
#print axioms AuditoriaUsuario.not_differentiableAt_circular_coincidence
#print axioms AuditoriaUsuario.not_differentiableAt_circular_antipodal_chart
#print axioms AuditoriaUsuario.euclidean_residual_fderiv_apply
#print axioms AuditoriaUsuario.euclidean_residual_stationary_iff_global_min
