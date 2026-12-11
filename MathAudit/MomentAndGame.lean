module

public import MathAudit.FiniteChecks
public import MathAudit.KernelComposition

/-! # Arbitrary-input moment recurrences and exact mixed column minimizers -/

@[expose] public section
open Finset
namespace AuditoriaUsuario
noncomputable section

/-- A general exponential moment: no constancy assumption on the inputs. -/
theorem affine_moment_closed_form (m g : ℕ → ℝ) (β : ℝ)
    (hrec : ∀ t, m (t+1) = β*m t + (1-β)*g t) (t : ℕ) :
    m t = β^t * m 0 + (1-β) * ∑ k ∈ range t, β^(t-(k+1)) * g k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [hrec t, ih, Finset.sum_range_succ, pow_succ]
    have aux : ∑ k ∈ range (t+1-1), β^(t+1-(k+1)) * g k =
        β * ∑ k ∈ range t, β^(t-(k+1)) * g k := by
      rw [show t+1-1 = t by omega, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [mem_range] at hk
      rw [show t+1-(k+1) = (t-(k+1))+1 by omega, pow_succ]
      ring
    have aux' : ∑ k ∈ range t, β^(t+1-(k+1)) * g k =
        β * ∑ k ∈ range t, β^(t-(k+1)) * g k := by simpa using aux
    rw [aux']
    simp
    ring

/-- The factor subtracted by bias correction is exactly the mass of the weights. -/
theorem affine_moment_weight_sum (β : ℝ) (t : ℕ) :
    (1-β) * ∑ k ∈ range t, β^(t-(k+1)) = 1-β^t := by
  have hp := affine_moment_closed_form (fun _ => 1) (fun _ => 1) β
    (fun t => by ring) t
  simp only [mul_one] at hp
  linarith

/-- For arbitrary fixed row play, a pure column attains the mixed column minimum. -/
theorem mixed_column_min_attained {n : ℕ} [NeZero n] (p : Fin n → ℝ) :
    ∃ j : Fin n, ∀ v : Fin n → ℝ, (∀ k, 0 ≤ v k) → (∑ k, v k) = 1 →
      p j ≤ ∑ k, v k * p k := by
  have hne : (univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0,Nat.pos_of_ne_zero (NeZero.ne n)⟩,mem_univ _⟩
  obtain ⟨j,_,hmin⟩ := Finset.exists_min_image univ p hne
  refine ⟨j,fun v hn hs => ?_⟩
  calc
    p j = (∑ k, v k) * p j := by rw [hs,one_mul]
    _ = ∑ k, v k * p j := Finset.sum_mul _ _ _
    _ ≤ ∑ k, v k * p k :=
      Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hmin k hk) (hn k)

end
end AuditoriaUsuario
