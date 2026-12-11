module

public import MathAudit.PairEntropyAttention
public import MathAudit.GibbsInterface

/-! # Reusable composition lemmas for channel entropy and reversible proposals -/

@[expose] public section

open Finset Real
namespace AuditoriaUsuario
noncomputable section

/-- Entropy is invariant under any permutation, even for vectors with zeros. -/
theorem r64a_permutation_invariance {K : Type*} [Fintype K]
    (p : K → ℝ) (perm : Equiv.Perm K) :
    (-∑ k, p k * log (p k)) = (-∑ k, p (perm k) * log (p (perm k))) := by
  rw [Equiv.sum_comp (show K ≃ K from perm) (fun k => p k * log (p k))]

/-- Independent row and key dimensions. One key is allowed. -/
theorem r64a_pair_entropy_changes_iff {m n : ℕ} [NeZero n]
    (z H : Fin m → Fin n → ℝ) (lamH : ℝ) :
    (∃ i, softmax (fun j => z i j - lamH * H i j) ≠ softmax (z i)) ↔
      (lamH ≠ 0 ∧ ∃ i j k, H i j ≠ H i k) := by
  constructor
  · rintro ⟨i, hi⟩
    have h := mt (softmax_rankOne_penalty_eq_iff (z i) (H i) lamH).2 hi
    push Not at h
    obtain ⟨hl, j, k, hjk⟩ := h
    exact ⟨hl, i, j, k, hjk⟩
  · rintro ⟨hl, i, j, k, hjk⟩
    refine ⟨i, fun he => ?_⟩
    rcases (softmax_rankOne_penalty_eq_iff (z i) (H i) lamH).1 he with h | h
    · exact hl h
    · exact hjk (h j k)

/-- Averaging a plus-bias and its sign-reversed counterpart can only reduce
the accepted off-diagonal flow compared to averaging proposals first. -/
theorem opposite_bias_accept_le_uniform (q r : ℝ) :
    (min q (r * (1-q)) + min (1-q) (r*q))/2 ≤ min (1/2) (r/2) := by
  apply le_min
  · have h := add_le_add (min_le_left q (r*(1-q))) (min_le_left (1-q) (r*q))
    linarith
  · have h := add_le_add (min_le_right q (r*(1-q))) (min_le_right (1-q) (r*q))
    linarith

end
end AuditoriaUsuario
