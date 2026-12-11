module

public import MathAudit.StrictAttention
public import MathAudit.InvolutiveProposal

/-! # Stable interfaces: reindexing strict masks, detecting changed outputs,
and Boltzmann cancellation for opposite boundary counts. -/

@[expose] public section
open Finset Real
namespace AuditoriaUsuario
noncomputable section

theorem strictSoftmax_reindex {n : ℕ} (e : Fin n ≃ Fin n)
    (S : Finset (Fin n)) (z : Fin n → ℝ) (j : Fin n) :
    strictSoftmax (S.map e.symm.toEmbedding) (fun k => z (e k)) j =
      strictSoftmax S z (e j) := by
  have hm : j ∈ S.map e.symm.toEmbedding ↔ e j ∈ S := by
    simp
  have hD : ∑ k ∈ S.map e.symm.toEmbedding, exp (z (e k)) = ∑ k ∈ S, exp (z k) := by
    rw [Finset.sum_map]
    simp
  by_cases hj : e j ∈ S
  · simp only [strictSoftmax, ite_eq_left hj, ite_eq_left (hm.mpr hj), hD]
  · simp [strictSoftmax, hj]

theorem strictPenalized_masked_entries_irrelevant {n : ℕ} (S : Finset (Fin n))
    (z w H G : Fin n → ℝ) (lamH : ℝ)
    (hz : ∀ j ∈ S, z j = w j) (hH : ∀ j ∈ S, H j = G j) :
    strictPenalized S z H lamH = strictPenalized S w G lamH := by
  apply strictSoftmax_eq_of_shift_on _ _ _ 0
  intro j hj
  rw [hz j hj, hH j hj, add_zero]

theorem weightedValue_coordinate {n : ℕ} (p : Fin n → ℝ) (i : Fin n) :
    weightedValue p (fun j => if j = i then (1 : ℝ) else 0) = p i := by
  simp [weightedValue, smul_eq_mul, mul_ite]

theorem strict_change_iff_some_coordinate_value_changes {n : ℕ} (S : Finset (Fin n))
    (z H : Fin n → ℝ) (lamH : ℝ) :
    strictPenalized S z H lamH ≠ strictSoftmax S z ↔
      ∃ i : Fin n,
        weightedValue (strictPenalized S z H lamH) (fun j => if j = i then (1 : ℝ) else 0) ≠
        weightedValue (strictSoftmax S z) (fun j => if j = i then (1 : ℝ) else 0) := by
  simp only [weightedValue_coordinate, ne_eq]
  rw [funext_iff]
  push Not
  rfl

/-- With no external field, the Wolff boundary factor cancels the Gibbs energy change. -/
theorem wolff_boundary_boltzmann_balance (β E a b : ℝ) :
    exp (-β * E) * exp (-2 * β * a) =
      exp (-β * (E + 2 * (a - b))) * exp (-2 * β * b) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

end
end AuditoriaUsuario
