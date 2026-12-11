import MathAudit

open AuditoriaUsuario Finset Real

-- Import the whole library and use the public interfaces across modules.
example (x : Fin 3 → Fin 2 → ℝ) (j : Fin 3) :
    ∑ i, kernelRowMass (gramScore x) i * softmax (gramScore x i) j =
      kernelRowMass (gramScore x) j :=
  kernel_stationary_mass _ (gramScore_symm x) j

example (x : Fin 2 → Fin 0 → ℝ) : gramScore x 0 1 = 0 := by simp [gramScore]

example : ¬ (∀ i j, softmax (gramScore (fun (i : Fin 2) (_ : Fin 1) => (i.val : ℝ)) i) j =
    softmax (gramScore (fun (i : Fin 2) (_ : Fin 1) => (i.val : ℝ)) j) i) := by
  rw [kernel_rows_symmetric_iff_mass_eq _ (gramScore_symm _)]
  intro h
  have h01 := h 0 1
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  norm_num [kernelRowMass, gramScore, Fin.sum_univ_two] at h01
  linarith

example :
    ∀ j, mixedRow (![1/2, 1/2] : Fin 2 → ℝ)
      (fun i => ![![3/4, 1/4], ![1/4, 3/4]] i) j = 1/2 := by
  intro j
  fin_cases j <;> norm_num [mixedRow, Fin.sum_univ_two]

example : ¬ 20 * fairTailCount 50 31 ≤ 2 ^ 50 := by decide
example : 20 * fairTailCount 50 32 ≤ 2 ^ 50 := by decide
example : fairTailCount 0 0 = 1 ∧ fairTailCount 0 1 = 0 := by decide
example : 20 * fairTailCount 50 51 ≤ 2 ^ 50 := by decide

#print axioms percentagePoint_gap_iff
#print axioms n50_two_pp_requires_one
#print axioms n50_five_pp_requires_three
#print axioms fairTailCount_antitone
#print axioms fair_binomial50_level5_iff
#print axioms affine_variance_transient
#print axioms sghmc_noise_variance_fixed
#print axioms affine_variance_tendsto
#print axioms sghmc_noise_variance_tendsto
#print axioms constant_moment
#print axioms constant_moment_corrected
#print axioms gramScore_symm
#print axioms gram_quadratic_eq_sum_sq
#print axioms gram_quadratic_nonneg
#print axioms kernel_detailed_balance
#print axioms kernel_rows_symmetric_iff_mass_eq
#print axioms kernel_stationary_mass
#print axioms mixedRow_sum
#print axioms row_security_ceiling_iff
#print axioms mixed_softmax_security_ceiling_iff
#print axioms softmax_odds
#print axioms energy_odds_strictly_prefer_lower
#print axioms auditGamma_clifford
#print axioms repeated_gamma0_not_spatial
#print axioms auditComm_zero_iff
#print axioms auditComm_smul_one
#print axioms auditConjugate_mul
#print axioms auditConjugate_trace
#print axioms auditConjugate_selfAdjoint
#print axioms auditComm_nonscalar_can_vanish
#print axioms bayes_from_joint
