module

import MathAudit

#check AuditoriaUsuario.r64c_euclidean_gradient_zero_iff
#print axioms AuditoriaUsuario.r64c_euclidean_gradient_zero_iff
example (z : Fin 1 → ℝ) : AuditoriaUsuario.entropy (AuditoriaUsuario.softmax z) = 0 :=
  AuditoriaUsuario.entropy_softmax_fin_one z

example : AuditoriaUsuario.softmax AuditoriaUsuario.binaryLogits 0 = 1 / 4 :=
  AuditoriaUsuario.binary_softmax_zero

example : AuditoriaUsuario.softmax AuditoriaUsuario.binaryLogits 1 = 3 / 4 :=
  AuditoriaUsuario.binary_softmax_one
