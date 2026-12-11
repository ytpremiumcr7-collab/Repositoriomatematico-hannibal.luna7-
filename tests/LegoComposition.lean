import MathAudit

open AuditoriaUsuario Finset Real

example (perm : Equiv.Perm (Fin 2)) :
    (-∑ k, (![1,0] : Fin 2 → ℝ) k * log ((![1,0] : Fin 2 → ℝ) k)) =
    (-∑ k, (![1,0] : Fin 2 → ℝ) (perm k) * log ((![1,0] : Fin 2 → ℝ) (perm k))) :=
  r64a_permutation_invariance _ perm

example (z H : Fin 3 → Fin 1 → ℝ) (lamH : ℝ) :
    ¬ ∃ i, softmax (fun j => z i j - lamH * H i j) ≠ softmax (z i) := by
  rw [r64a_pair_entropy_changes_iff]
  rintro ⟨_, i, j, k, h⟩
  exact h (congrArg (H i) (Subsingleton.elim j k))

example : (min (9/10 : ℝ) (1/10) + min (1/10) (9/10))/2 < 1/2 := by
  norm_num [min_def]

#print axioms r64a_permutation_invariance
#print axioms r64a_pair_entropy_changes_iff
#print axioms opposite_bias_accept_le_uniform
