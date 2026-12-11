import MathAudit

open AuditoriaUsuario Finset Real

-- Unequal scores only on a forbidden key cannot change the attention.
example (z H : Fin 2 → ℝ) (lamH : ℝ) :
    strictPenalized {0} z H lamH = strictSoftmax {0} z := by
  rw [strictPenalized_eq_iff]
  right
  intro j hj k hk
  rw [Finset.mem_singleton.mp hj, Finset.mem_singleton.mp hk]

-- Two duplicated groups can gain and lose total mass while their value averages agree.
noncomputable def testPairH (j : Fin 4) : ℝ := if j.val < 2 then 0 else log 3
noncomputable def testValues : Fin 4 → ℝ := ![0,1,0,1]

example :
    strictPenalized univ (fun _ => 0) testPairH 1 ≠ strictSoftmax univ (fun _ => 0) := by
  rw [strictPenalized_changes_iff]
  refine ⟨by norm_num, 0, mem_univ _, 2, mem_univ _, ?_⟩
  have hp : 0 < log 3 := Real.log_pos (by norm_num)
  change testPairH 0 ≠ testPairH 2
  have h0 : testPairH 0 = 0 := rfl
  have h2 : testPairH 2 = log 3 := rfl
  rw [h0,h2]
  exact hp.ne

example :
    weightedValue (strictPenalized univ (fun _ => 0) testPairH 1) testValues =
      weightedValue (strictSoftmax univ (fun _ => 0)) testValues := by
  have ha : exp (-log 3) = (1 : ℝ) / 3 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    ring
  norm_num [weightedValue, strictPenalized, strictSoftmax, testPairH, testValues,
    Fin.sum_univ_succ, ha, smul_eq_mul]

#print axioms strictSoftmax_sum
#print axioms strictSoftmax_empty
#print axioms strictSoftmax_odds_on
#print axioms strictPenalized_changes_iff
#print axioms strictPairChannels_valid_sum
#print axioms strictPairEntropy_invalid
#print axioms strictPair_changes_iff
#print axioms strict_output_empty
#print axioms strict_output_changes_iff
#print axioms strict_output_changes_of_affine_injective

#print axioms involutiveProposal_symm
#print axioms involutiveProposal_markov
#print axioms gibbs_involutiveProposal_mh_stationary
