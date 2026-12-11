module

public import MathAudit.KernelComposition

/-! # Uniform stationarity is exactly the equal-mass case for symmetric scores -/

@[expose] public section
open Finset Real
namespace AuditoriaUsuario
noncomputable section

theorem kernel_uniformStationary_iff_equal_mass {n : ℕ} [NeZero n]
    (z : Fin n → Fin n → ℝ) (h : ∀ i j, z i j = z j i) :
    (∀ j, ∑ i, softmax (z i) j = 1) ↔
      ∀ i j, kernelRowMass z i = kernelRowMass z j := by
  constructor
  · intro hcol
    obtain ⟨j,hj⟩ := exists_logit_max (kernelRowMass z)
    have H (i : Fin n) : kernelRowMass z i = kernelRowMass z j := by
      apply le_antisymm (hj i)
      by_contra! hi
      have hstrict : ∑ k, kernelRowMass z k * softmax (z k) j <
          ∑ k, kernelRowMass z j * softmax (z k) j := by
        apply Finset.sum_lt_sum
        · intro k _
          exact mul_le_mul_of_nonneg_right (hj k) (softmax_pos (z k) j).le
        · exact ⟨i,mem_univ i,mul_lt_mul_of_pos_right hi (softmax_pos (z i) j)⟩
      rw [kernel_stationary_mass z h j, ← Finset.mul_sum, hcol j, mul_one] at hstrict
      exact (lt_irrefl _ hstrict)
    intro i k
    exact (H i).trans (H k).symm
  · intro hm j
    have hs := (kernel_rows_symmetric_iff_mass_eq z h).2 hm
    simp_rw [hs _ j]
    exact softmax_sum (z j)

theorem kernel_uniformStationary_iff_symmetric {n : ℕ} [NeZero n]
    (z : Fin n → Fin n → ℝ) (h : ∀ i j, z i j = z j i) :
    (∀ j, ∑ i, softmax (z i) j = 1) ↔
      ∀ i j, softmax (z i) j = softmax (z j) i :=
  (kernel_uniformStationary_iff_equal_mass z h).trans (kernel_rows_symmetric_iff_mass_eq z h).symm

end
end AuditoriaUsuario
