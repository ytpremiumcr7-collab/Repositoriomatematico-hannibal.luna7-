import MathAudit

open AuditoriaUsuario Finset Real

example (S : Finset (Fin 4)) (z H : Fin 4 → ℝ) (lamH : ℝ) (i : Fin 4)
    (hi : i ∉ S) :
    weightedValue (strictPenalized S z H lamH) (fun j => if j = i then (1 : ℝ) else 0) = 0 := by
  rw [weightedValue_coordinate]
  exact strictSoftmax_of_not_mem _ hi

example (S : Finset (Fin 4)) (e : Fin 4 ≃ Fin 4)
    (z H : Fin 4 → ℝ) (lamH : ℝ) (j : Fin 4) :
    strictPenalized (S.map e.symm.toEmbedding) (z ∘ e) (H ∘ e) lamH j =
      strictPenalized S z H lamH (e j) := by
  simpa only [strictPenalized, Function.comp_apply] using
    (strictSoftmax_reindex e S (fun k => z k - lamH * H k) j)

example (β E : ℝ) :
    exp (-β * E) * exp (-2 * β * 3) =
      exp (-β * (E + 2 * (3 - 1))) * exp (-2 * β * 1) :=
  wolff_boundary_boltzmann_balance β E 3 1

#print axioms strictSoftmax_reindex
#print axioms strictPenalized_masked_entries_irrelevant
#print axioms weightedValue_coordinate
#print axioms strict_change_iff_some_coordinate_value_changes
#print axioms wolff_boundary_boltzmann_balance
