import MathAudit

open Finset
open scoped BigOperators
open AuditoriaUsuario AuditoriaUsuario.Reticula

-- ▲1: the complex canonical scalar is impossible in any finite nonempty dimension.
example (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    A * B - B * A ≠ Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  finite_commutator_ne_scalar A B Complex.I Complex.I_ne_zero

-- ▲19: boundary distributions are in the theorem; the point mass loses to Gibbs.
example :
    -Real.log (partition (fun _ : Fin 2 => 0) 1) <
      freeEnergy (fun _ : Fin 2 => 0) (fun i => if i = 0 then 1 else 0) 1 := by
  let p : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
  have hn : ∀ i, 0 ≤ p i := by intro i; simp only [p]; split <;> norm_num
  have hs : ∑ i, p i = 1 := by norm_num [Fin.sum_univ_two, p]
  have hg := gibbs_unique_minimum (fun _ : Fin 2 => 0) p 1 (by norm_num) hn hs
  change -Real.log (partition (fun _ : Fin 2 => 0) 1) < freeEnergy (fun _ : Fin 2 => 0) p 1
  simp only [neg_mul, one_mul] at hg
  refine lt_of_le_of_ne hg.1 (fun h => ?_)
  have he := congrFun (hg.2.mp h.symm) (1 : Fin 2)
  have hpos := gibbsLaw_pos (fun _ : Fin 2 => 0) 1 1
  have hz : p (1 : Fin 2) = 0 := by norm_num [p]
  linarith

-- ▲28: an empty strict row is still zero.
example (Q : Fin 2 → ℝ) (K : Fin 3 → Fin 2 → ℝ) (H : Fin 3 → ℝ) (lam : ℝ) :
    strictSoftmax ∅ (fun j =>
      (∑ i, extendVector Q (-lam * 2) i * extendVector (K j) (H j) i) / 2) =
    (fun _ => 0) := by
  funext j
  simp [strictSoftmax]

-- Existing ▲28 diagnostic is present through the public entry point, too.
#check penaltyReadout_self_deriv
#check penaltyReadout_self_strictAnti
#print axioms strictPenalized_eq_augmented
#print axioms strictPenalized_readout_eq_augmented

#print axioms AuditoriaUsuario.Reticula.finite_commutator_ne_scalar
#print axioms AuditoriaUsuario.Reticula.gibbs_unique_minimum
#print axioms AuditoriaUsuario.Reticula.masked_attention_augmented
#print axioms AuditoriaUsuario.Reticula.uniform_shannon
#print axioms AuditoriaUsuario.Reticula.spectral_average_ge_and_eq_iff
