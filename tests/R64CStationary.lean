module

import MathAudit
import Mathlib.Tactic.NormNum

open AuditoriaUsuario Real

-- Uniform logits are stationary even for a strictly nonzero coefficient.
example : fderiv ℝ (fun w : Fin 2 → ℝ => entropy (softmax w)) (fun _ => 3) = 0 := by
  exact (entropy_fderiv_zero_iff_const _).2 (fun _ _ => rfl)

-- The exact nonuniform binary example is not stationary.
example : fderiv ℝ (fun w : Fin 2 → ℝ => entropy (softmax w)) binaryLogits ≠ 0 := by
  intro hz
  have h := (entropy_fderiv_zero_iff_const binaryLogits).1 hz 0 1
  have h1 : (1 : Fin 2) ≠ 0 := by decide
  have hne : (0 : ℝ) ≠ log 3 := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne
  exact hne (by simpa [binaryLogits, h1] using h)

-- Euclidean zero gradient when the coefficient is zero, for arbitrary logits.
example (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 2) =>
      (0 : ℝ) * entropy (softmax (EuclideanSpace.equiv (Fin 2) ℝ y))) x = 0 :=
  (r64c_euclidean_gradient_at_eq_zero_iff x 0).2 (Or.inl rfl)

#print axioms betaVariance_eq_zero_iff_const
#print axioms entropy_fderiv_radial
#print axioms entropy_fderiv_zero_iff_const
#print axioms r64c_euclidean_gradient_at_eq_zero_iff

#print axioms entropy_strictMonoOn_positive_temperature
