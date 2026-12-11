module

public import MathAudit.AttentionInvariants
public import Mathlib.Tactic

/-! # Gram kernels, reversible row normalization and probability mixtures -/

@[expose] public section

open Finset Real
namespace AuditoriaUsuario
noncomputable section

/-- One score function for concatenated field coordinates (or any real features). -/
def gramScore {m d : ℕ} (x : Fin m → Fin d → ℝ) (i j : Fin m) : ℝ :=
  ∑ k, x i k * x j k

theorem gramScore_symm {m d : ℕ} (x : Fin m → Fin d → ℝ) (i j : Fin m) :
    gramScore x i j = gramScore x j i := by
  unfold gramScore
  simp_rw [mul_comm]

theorem gram_quadratic_eq_sum_sq {m d : ℕ} (x : Fin m → Fin d → ℝ) (u : Fin m → ℝ) :
    ∑ i, ∑ j, u i * u j * gramScore x i j = ∑ k, (∑ i, u i * x i k)^2 := by
  unfold gramScore
  simp_rw [Finset.mul_sum]
  calc
    (∑ i, ∑ j, ∑ k, u i * u j * (x i k * x j k)) =
        ∑ i, ∑ k, ∑ j, u i * u j * (x i k * x j k) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ i, ∑ j, u i * u j * (x i k * x j k) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_two, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem gram_quadratic_nonneg {m d : ℕ} (x : Fin m → Fin d → ℝ) (u : Fin m → ℝ) :
    0 ≤ ∑ i, ∑ j, u i * u j * gramScore x i j := by
  rw [gram_quadratic_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

def kernelRowMass {m : ℕ} (z : Fin m → Fin m → ℝ) (i : Fin m) :=
  ∑ j, exp (z i j)

theorem kernel_detailed_balance {m : ℕ} [NeZero m] (z : Fin m → Fin m → ℝ)
    (hz : ∀ i j, z i j = z j i) (i j : Fin m) :
    kernelRowMass z i * softmax (z i) j = kernelRowMass z j * softmax (z j) i := by
  unfold kernelRowMass softmax
  rw [mul_div_cancel₀ _ (ne_of_gt (softmax_denom_pos (z i))),
      mul_div_cancel₀ _ (ne_of_gt (softmax_denom_pos (z j))), hz i j]

theorem kernel_rows_symmetric_iff_mass_eq {m : ℕ} [NeZero m] (z : Fin m → Fin m → ℝ)
    (hz : ∀ i j, z i j = z j i) :
    (∀ i j, softmax (z i) j = softmax (z j) i) ↔
      ∀ i j, kernelRowMass z i = kernelRowMass z j := by
  constructor
  · intro h i j
    have h' := kernel_detailed_balance z hz i j
    rw [← h i j] at h'
    exact mul_right_cancel₀ (ne_of_gt (softmax_pos (z i) j)) h'
  · intro h i j
    have h' := kernel_detailed_balance z hz i j
    rw [← h i j] at h'
    exact mul_left_cancel₀ (ne_of_gt (softmax_denom_pos (z i))) h'

theorem kernel_stationary_mass {m : ℕ} [NeZero m] (z : Fin m → Fin m → ℝ)
    (hz : ∀ i j, z i j = z j i) (j : Fin m) :
    ∑ i, kernelRowMass z i * softmax (z i) j = kernelRowMass z j := by
  simp_rw [kernel_detailed_balance z hz _ j]
  rw [← Finset.mul_sum, softmax_sum, mul_one]

def mixedRow {m n : ℕ} (u : Fin m → ℝ) (P : Fin m → Fin n → ℝ) (j : Fin n) :=
  ∑ i, u i * P i j

theorem mixedRow_sum {m n : ℕ} (u : Fin m → ℝ) (P : Fin m → Fin n → ℝ)
    (hu : ∑ i, u i = 1) (hP : ∀ i, ∑ j, P i j = 1) : ∑ j, mixedRow u P j = 1 := by
  unfold mixedRow
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hP, mul_one, hu]

/-- No mixture of probability rows can make every column's payoff exceed 1/n.
The ceiling is met, column by column, exactly when the mixture is uniform. -/
theorem row_security_ceiling_iff {n : ℕ} [NeZero n] (p : Fin n → ℝ)
    (hp : ∑ j, p j = 1) :
    (∀ j, (1 : ℝ) / n ≤ p j) ↔ ∀ j, p j = (1 : ℝ) / n := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hsum : (∑ _ : Fin n, (1 : ℝ) / n) = 1 := by
    simp [nsmul_eq_mul, hn]
  constructor
  · intro h j
    apply le_antisymm _ (h j)
    by_contra! hgt
    have hs : (∑ _ : Fin n, (1 : ℝ) / n) < ∑ i, p i :=
      Finset.sum_lt_sum (fun i _ => h i) ⟨j, Finset.mem_univ _, hgt⟩
    rw [hsum, hp] at hs
    exact (lt_irrefl _ hs)
  · intro h j
    rw [h j]

theorem mixed_softmax_security_ceiling_iff {m n : ℕ} [NeZero n]
    (z : Fin m → Fin n → ℝ) (u : Fin m → ℝ) (hu : ∑ i, u i = 1) :
    (∀ j, (1 : ℝ) / n ≤ mixedRow u (fun i => softmax (z i)) j) ↔
    ∀ j, mixedRow u (fun i => softmax (z i)) j = (1 : ℝ) / n :=
  row_security_ceiling_iff _ (mixedRow_sum _ _ hu (fun i => softmax_sum (z i)))

/-- Relative probabilities are controlled by logit differences, not by the row normalizer. -/
theorem softmax_odds {n : ℕ} [NeZero n] (z : Fin n → ℝ) (i j : Fin n) :
    softmax z i / softmax z j = exp (z i - z j) := by
  rw [Real.exp_sub]
  unfold softmax
  have h := ne_of_gt (softmax_denom_pos z)
  field_simp [h]

theorem energy_odds_strictly_prefer_lower {n : ℕ} [NeZero n]
    (E : Fin n → ℝ) (c β : ℝ) (hβ : 0 < β) (i j : Fin n) (h : E i < E j) :
    1 < softmax (fun k => c - β * E k) i / softmax (fun k => c - β * E k) j := by
  rw [softmax_odds]
  apply Real.one_lt_exp_iff.mpr
  have hm := mul_lt_mul_of_pos_left h hβ
  linarith

end
end AuditoriaUsuario
