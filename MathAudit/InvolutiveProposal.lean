module

public import MathAudit.GibbsInterface

/-! # A state-independent mixture of involutions is a symmetric proposal -/

@[expose] public section
open Finset
namespace AuditoriaUsuario
noncomputable section

def involutiveProposal {n g : ℕ} (w : Fin g → ℝ)
    (flip : Fin g → Fin n → Fin n) (i j : Fin n) : ℝ :=
  ∑ k, if flip k i = j then w k else 0

theorem involutiveProposal_symm {n g : ℕ} (w : Fin g → ℝ)
    (flip : Fin g → Fin n → Fin n) (hf : ∀ k, Function.Involutive (flip k))
    (i j : Fin n) :
    involutiveProposal w flip i j = involutiveProposal w flip j i := by
  apply Finset.sum_congr rfl
  intro k _
  have he : flip k i = j ↔ flip k j = i := by
    constructor <;> intro h
    · rw [← h, hf k i]
    · rw [← h, hf k j]
  by_cases h : flip k i = j
  · simp [h, he.mp h]
  · simp [h, mt he.mpr h]

theorem involutiveProposal_markov {n g : ℕ} (w : Fin g → ℝ)
    (flip : Fin g → Fin n → Fin n) (hw : ∀ k, 0 ≤ w k) (hs : ∑ k, w k = 1) :
    rowMarkov (involutiveProposal w flip) := by
  constructor
  · intro i j
    unfold involutiveProposal
    exact Finset.sum_nonneg (fun k _ => by split <;> simp_all)
  · intro i
    unfold involutiveProposal
    rw [Finset.sum_comm]
    convert hs using 1
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_eq_single (flip k i)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp

theorem gibbs_involutiveProposal_mh_stationary {n g : ℕ} [NeZero n]
    (E : Fin n → ℝ) (β : ℝ) (w : Fin g → ℝ) (flip : Fin g → Fin n → Fin n)
    (hw : ∀ k, 0 ≤ w k) (hs : ∑ k, w k = 1) (j : Fin n) :
    ∑ i, finiteGibbs E β i *
      finiteMH (finiteGibbs E β) (involutiveProposal w flip) i j = finiteGibbs E β j :=
  finiteGibbs_mh_stationary _ _ _ (involutiveProposal_markov w flip hw hs) j

end
end AuditoriaUsuario
