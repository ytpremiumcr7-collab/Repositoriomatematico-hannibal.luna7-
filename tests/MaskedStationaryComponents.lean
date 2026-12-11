import MathAudit

open Finset AuditoriaUsuario

noncomputable def auditBlocks (i j : Fin 4) : ℝ :=
  if i.val < 2 ∧ j.val < 2 then 1 else if 2 ≤ i.val ∧ 2 ≤ j.val then 2 else 0

example : maskedDegree auditBlocks 0 = 2 ∧ maskedDegree auditBlocks 2 = 4 := by
  norm_num [maskedDegree,auditBlocks,Fin.sum_univ_succ]
  norm_cast

example : maskedStationary auditBlocks (fun _ => 1) := by
  intro j
  fin_cases j <;> norm_num [maskedDegree,maskedTransition,auditBlocks,Fin.sum_univ_succ]

example : maskedStationary auditBlocks (![1/2,1/2,0,0] : Fin 4 → ℝ) := by
  intro j
  fin_cases j <;> norm_num [maskedDegree,maskedTransition,auditBlocks,Fin.sum_univ_succ]

#print axioms weighted_harmonic_iff_edge_constant
#print axioms maskedStationary_iff_ratios_equal_on_edges
#print axioms maskedStationary_ratio_eq_of_connected_path
#print axioms maskedUniformStationary_iff_degree_equal_on_edges
#print axioms maskedUniformStationary_iff_transition_symmetric
#print axioms maskedUniformStationary_iff_degree_equal_on_components

-- At p = 99/100 there is no observable 5% cutoff for n = 50.
example (k : ℕ) :
    20 * rationalBinomialTail 50 99 100 k ≤ 100^50 ↔ 51 ≤ k :=
  rationalBinomial_cutoff_of_adjacent 50 99 100 51 k (by decide) (by decide) (by decide)

noncomputable def connectedUnequal (i j : Fin 2) : ℝ :=
  if i = 1 ∧ j = 1 then 3 else 1

example : maskedStationary connectedUnequal (![1/3,2/3] : Fin 2 → ℝ) ∧
    maskedDegree connectedUnequal 0 = 2 ∧ maskedDegree connectedUnequal 1 = 4 := by
  constructor
  · intro j
    fin_cases j <;> norm_num [maskedDegree,maskedTransition,connectedUnequal,Fin.sum_univ_two]
  · norm_num [maskedDegree,connectedUnequal,Fin.sum_univ_two]
