module

public import MathAudit.KernelComposition

/-! # A finite-support interface for row attention and the R6.4-A cancellation -/

@[expose] public section

open Finset Real
namespace AuditoriaUsuario
noncomputable section

def maskedSoftmax {n : ℕ} (S : Finset (Fin n)) (z : Fin n → ℝ) (j : Fin n) : ℝ :=
  if S.Nonempty then
    if j ∈ S then exp (z j) / ∑ k ∈ S, exp (z k) else 0
  else 1 / n

theorem maskedSoftmax_empty {n : ℕ} (z : Fin n → ℝ) (j : Fin n) :
    maskedSoftmax ∅ z j = 1 / n := by simp [maskedSoftmax]

theorem maskedSoftmax_univ {n : ℕ} [NeZero n] (z : Fin n → ℝ) :
    maskedSoftmax univ z = softmax z := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  funext j
  simp [maskedSoftmax, softmax, Finset.univ_nonempty]

theorem maskedSoftmax_support {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty)
    (z : Fin n → ℝ) (j : Fin n) : 0 < maskedSoftmax S z j ↔ j ∈ S := by
  have hD : 0 < ∑ k ∈ S, exp (z k) := Finset.sum_pos (fun k _ => exp_pos _) hS
  by_cases hj : j ∈ S
  · simpa [maskedSoftmax, hS, hj] using div_pos (exp_pos (z j)) hD
  · simp [maskedSoftmax, hS, hj]

theorem maskedSoftmax_nonneg {n : ℕ} (S : Finset (Fin n)) (z : Fin n → ℝ) (j : Fin n) :
    0 ≤ maskedSoftmax S z j := by
  by_cases hS : S.Nonempty
  · by_cases hj : j ∈ S
    · exact ((maskedSoftmax_support S hS z j).2 hj).le
    · simp [maskedSoftmax, hS, hj]
  · simp only [maskedSoftmax, ite_eq_right hS]
    positivity

theorem maskedSoftmax_sum {n : ℕ} [NeZero n] (S : Finset (Fin n)) (z : Fin n → ℝ) :
    ∑ j, maskedSoftmax S z j = 1 := by
  by_cases hS : S.Nonempty
  · simp only [maskedSoftmax, ite_eq_left hS, ← Finset.sum_filter]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div]
    exact div_self (ne_of_gt (Finset.sum_pos (fun k _ => exp_pos (z k)) hS))
  · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    simp [maskedSoftmax, hS, nsmul_eq_mul, hn]

theorem maskedSoftmax_add_const {n : ℕ} (S : Finset (Fin n))
    (z : Fin n → ℝ) (c : ℝ) :
    maskedSoftmax S (fun j => z j + c) = maskedSoftmax S z := by
  funext j
  by_cases hS : S.Nonempty
  · by_cases hj : j ∈ S
    · simp only [maskedSoftmax, ite_eq_left hS, ite_eq_left hj, exp_add, ← Finset.sum_mul]
      exact mul_div_mul_right _ _ (exp_ne_zero c)
    · simp [maskedSoftmax, hS, hj]
  · simp [maskedSoftmax, hS]

def entropyRowStep {n : ℕ} (S : Finset (Fin n)) (z : Fin n → ℝ) (lamH : ℝ)
    (p : Fin n → ℝ) : Fin n → ℝ :=
  maskedSoftmax S (fun j => z j - lamH * entropy p)

theorem entropyRowStep_constant {n : ℕ} (S : Finset (Fin n))
    (z : Fin n → ℝ) (lamH : ℝ) (p : Fin n → ℝ) :
    entropyRowStep S z lamH p = maskedSoftmax S z :=
  by simpa only [entropyRowStep, sub_eq_add_neg] using
    maskedSoftmax_add_const S z (-(lamH * entropy p))

theorem entropyRowStep_fixed_iff {n : ℕ} (S : Finset (Fin n))
    (z : Fin n → ℝ) (lamH : ℝ) (p : Fin n → ℝ) :
    entropyRowStep S z lamH p = p ↔ p = maskedSoftmax S z := by
  rw [entropyRowStep_constant, eq_comm]

theorem entropyRowStep_iterate_succ {n : ℕ} (S : Finset (Fin n))
    (z : Fin n → ℝ) (lamH : ℝ) (p : Fin n → ℝ) (t : ℕ) :
    (entropyRowStep S z lamH)^[t + 1] p = maskedSoftmax S z := by
  rw [Function.iterate_succ_apply']
  exact entropyRowStep_constant S z lamH _

/-- A row shift preserves probabilities, but changes the row's normalizer. -/
theorem kernelRowMass_recover {n : ℕ} (z : Fin n → Fin n → ℝ) (M : Fin n → ℝ) (i : Fin n) :
    exp (M i) * kernelRowMass (fun i j => z i j - M i) i = kernelRowMass z i := by
  unfold kernelRowMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Real.exp_add]
  congr 1
  ring

theorem centeredKernel_restored_balance {n : ℕ} [NeZero n]
    (z : Fin n → Fin n → ℝ) (hz : ∀ i j, z i j = z j i)
    (M : Fin n → ℝ) (i j : Fin n) :
    (exp (M i) * kernelRowMass (fun i k => z i k - M i) i) *
        softmax (fun k => z i k - M i) j =
      (exp (M j) * kernelRowMass (fun j k => z j k - M j) j) *
        softmax (fun k => z j k - M j) i := by
  rw [kernelRowMass_recover, kernelRowMass_recover, softmax_sub_constant, softmax_sub_constant]
  exact kernel_detailed_balance z hz i j

end
end AuditoriaUsuario
