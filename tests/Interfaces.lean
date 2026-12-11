import MathAudit

open AuditoriaUsuario Real Finset

example (E : Fin 1 → ℝ) (β : ℝ) : finiteGibbs E β 0 = 1 := by
  simpa [Fin.sum_univ_one] using finiteGibbs_sum E β

example (β : ℝ) : finiteGibbs (![0, 3] : Fin 2 → ℝ) β 0 /
    finiteGibbs (![0, 3] : Fin 2 → ℝ) β 1 = exp (3 * β) := by
  rw [finiteGibbs_odds]
  congr 1
  simp
  ring

example (z : Fin 2 → ℝ) (lamH : ℝ) (p : Fin 2 → ℝ) (j : Fin 2) :
    entropyRowStep ∅ z lamH p j = 1 / 2 := by
  rw [entropyRowStep_constant]
  exact maskedSoftmax_empty z j

example (z : Fin 2 → ℝ) (lamH : ℝ) (p : Fin 2 → ℝ) :
    (entropyRowStep univ z lamH)^[3] p = softmax z := by
  rw [show (3 : ℕ) = 2 + 1 by decide, entropyRowStep_iterate_succ, maskedSoftmax_univ]

example (z : Fin 2 → ℝ) : ¬ 0 < maskedSoftmax {0} z 1 := by
  rw [maskedSoftmax_support {0} (singleton_nonempty 0)]
  decide

#print axioms gibbs_global_logPartition_deriv_zero
#print axioms gibbs_affine_claim_counterexample
#print axioms finiteGibbs_pos
#print axioms finiteGibbs_sum
#print axioms finiteGibbs_energy_shift
#print axioms finiteGibbs_odds
#print axioms stationary_of_detailedBalance
#print axioms mhFlow_symm
#print axioms finiteMH_rowMarkov
#print axioms finiteMH_balance
#print axioms finiteGibbs_mh_stationary
#print axioms maskedSoftmax_empty
#print axioms maskedSoftmax_univ
#print axioms maskedSoftmax_support
#print axioms maskedSoftmax_nonneg
#print axioms maskedSoftmax_sum
#print axioms maskedSoftmax_add_const
#print axioms entropyRowStep_constant
#print axioms entropyRowStep_fixed_iff
#print axioms entropyRowStep_iterate_succ
#print axioms kernelRowMass_recover
#print axioms centeredKernel_restored_balance
