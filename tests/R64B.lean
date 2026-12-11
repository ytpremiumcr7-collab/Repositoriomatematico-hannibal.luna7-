module

import MathAudit

open AuditoriaUsuario

#check r64b_B1_attention_differs
#check r64b_B2_fixed_point_exists
#check r64b_B2_fixed_point_of_nonpositive_coeff
#check r64b_B2_contraction_without_positive_invariance_counterexample

example : T_B1 binaryLogits 1 1 ≠ 1 := by
  exact r64b_B1_T_differs binaryLogits 1 1 (by norm_num) (by decide)

example : P_B1 binaryLogits 1 1 ≠ softmax (fun i => binaryLogits i / 1) := by
  apply r64b_B1_attention_differs binaryLogits 1 1 (by norm_num) (by norm_num) ?_ (by decide)
  refine ⟨0, 1, ?_⟩
  have h : (1 : Fin 2) ≠ 0 := by decide
  simpa [binaryLogits, h] using (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne

#print axioms AuditoriaUsuario.entropy_nonneg
#print axioms AuditoriaUsuario.entropy_pos_of_n_ge_2
#print axioms AuditoriaUsuario.T_B1_pos
#print axioms AuditoriaUsuario.r64b_B1_T_differs
#print axioms AuditoriaUsuario.softmax_eq_implies_diff_eq
#print axioms AuditoriaUsuario.softmax_eq_iff_sub_const
#print axioms AuditoriaUsuario.softmax_temp_differs
#print axioms AuditoriaUsuario.r64b_B1_attention_differs
#print axioms AuditoriaUsuario.r64b_B2_attention_differs
#print axioms AuditoriaUsuario.T_B2_iter_eq_iterate
#print axioms AuditoriaUsuario.r64b_B2_fixed_point_of_invariant_ray_local
#print axioms AuditoriaUsuario.r64b_B2_fixed_point_of_invariant_ray
#print axioms AuditoriaUsuario.r64b_B2_fixed_point_exists
#print axioms AuditoriaUsuario.r64b_B2_positive_fixed_point_unique
#print axioms AuditoriaUsuario.r64b_B2_contraction_without_positive_invariance_counterexample
#print axioms AuditoriaUsuario.r64b_B2_fixed_point_of_nonpositive_coeff
#print axioms AuditoriaUsuario.r64b_B2_fixed_point_differs_from_T₀
#print axioms AuditoriaUsuario.r64b_B2_convergence_with_attention_difference
#print axioms AuditoriaUsuario.r64b_B2_fixed_point_exists_local
#print axioms AuditoriaUsuario.r64b_B2_unique_positive_fixed_point
#print axioms AuditoriaUsuario.r64b_B2_fixed_point_upper_bound
