import MathAudit

open Finset Real Matrix Complex AuditoriaUsuario

example (w : Fin 3 → ℝ) :
    ∑ b : Fin 2, fiberMass (![0,1,0] : Fin 3 → Fin 2) w b = ∑ a, w a :=
  fiberMass_sum _ _

example : fiberMass (![0,1,0] : Fin 3 → Fin 2) (fun _ => (1 : ℝ)/3) 0 ≠ 1/2 := by
  rw [finite_fold_counts_all_representatives]
  norm_num

example (m g : ℕ → ℝ) (β : ℝ)
    (h : ∀ t, m (t+1) = β*m t + (1-β)*g t) :
    m 2 = β^2*m 0+(1-β)*(β*g 0+g 1) := by
  rw [affine_moment_closed_form m g β h 2]
  norm_num [Finset.sum_range_succ]

example (x : Fin 3 → Fin 2 → ℝ) :
    (∀ j, ∑ i, softmax (gramScore x i) j = 1) ↔
    ∀ i j, softmax (gramScore x i) j = softmax (gramScore x j) i :=
  kernel_uniformStationary_iff_symmetric _ (gramScore_symm x)

#print axioms fiberMass_sum
#print axioms fiberMass_comp
#print axioms affine_moment_closed_form
#print axioms affine_moment_weight_sum
#print axioms mixed_column_min_attained
#print axioms auditGamma_anticommutant_zero
#print axioms auditGamma_no_fourth_spatial
#print axioms kernel_uniformStationary_iff_equal_mass

example : ¬ 20 * rationalBinomialTail 50 9 16 34 ≤ 16^50 := by
  rw [binomial50_p9_16_level5_iff]
  decide

example : 20 * rationalBinomialTail 50 9 17 33 ≤ 17^50 := by
  rw [binomial50_p9_17_level5_iff]

#print axioms binomial50_p9_16_level5_iff
#print axioms binomial50_p9_17_level5_iff
#print axioms binomial50_p1665_3329_level5_iff
