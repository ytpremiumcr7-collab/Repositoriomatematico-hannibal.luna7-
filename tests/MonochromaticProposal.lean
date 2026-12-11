import MathAudit

open AuditoriaUsuario Finset

-- Four plus spins before a singleton flip, one minus spin after.
example : eligibleGroupProb (1/2) 4 = 1/8 ∧ eligibleGroupProb (1/2) 1 = 1/2 := by
  norm_num [eligibleGroupProb]

example : eligibleGroupProb (1/2) 4 ≠ eligibleGroupProb (1/2) 1 :=
  fun h => (by decide : (4 : ℕ) ≠ 1)
    ((eligible_group_symmetry_iff_count_eq _ (by norm_num) 4 1 (by decide) (by decide)).1 h)

example : eligibleGroupProb (1/2) 1 / eligibleGroupProb (1/2) 4 = 4 := by
  norm_num [eligibleGroupProb]

#print axioms flipGroup_involutive
#print axioms uniform_spin_cluster_reverse_support
#print axioms eligible_group_symmetry_iff_count_eq
#print axioms eligible_group_reverse_forward_ratio
#print axioms mh_counted_spin_cluster_detailed_balance
#print axioms monochromaticPool_reverse_mem
#print axioms monochromaticPool_balance
