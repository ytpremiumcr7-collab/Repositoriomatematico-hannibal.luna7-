module

public import MathAudit.GibbsInterface

/-! # Tilt a reversible sampler by a positive weight without recomputing its ratio -/

@[expose] public section
open Finset Real
namespace AuditoriaUsuario
noncomputable section

theorem reversible_tilt_acceptance {n : ℕ}
    (p w : Fin n → ℝ) (Q : Fin n → Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hw : ∀ i, 0 < w i) (hQ : rowMarkov Q)
    (hb : detailedBalance p Q) (i j : Fin n) (hij : i ≠ j) :
    finiteMH (fun k => p k * w k) Q i j =
      Q i j * min 1 (w j / w i) := by
  unfold finiteMH
  rw [ite_eq_right hij]
  unfold mhOffDiag mhFlow
  have h1 : p i * w i * Q i j = (p i * Q i j) * w i := by ring
  have h2 : p j * w j * Q j i = (p i * Q i j) * w j := by
    calc
      p j * w j * Q j i = (p j * Q j i) * w j := by ring
      _ = _ := by rw [← hb i j]
  rw [h1, h2, ← mul_min_of_nonneg _ _ (mul_nonneg (hp i).le (hQ.1 i j))]
  have hpi := (hp i).ne'
  have hwi := (hw i).ne'
  by_cases h : w i ≤ w j
  · rw [min_eq_left h, min_eq_left ((le_div_iff₀ (hw i)).2 (by simpa using h))]
    field_simp
  · have h' := le_of_not_ge h
    rw [min_eq_right h', min_eq_right ((div_le_iff₀ (hw i)).2 (by simpa using h'))]
    field_simp

theorem reversible_tilt_stationary {n : ℕ}
    (p w : Fin n → ℝ) (Q : Fin n → Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hw : ∀ i, 0 < w i) (hQ : rowMarkov Q) (j : Fin n) :
    ∑ i, (p i * w i) * finiteMH (fun k => p k * w k) Q i j = p j * w j := by
  have ht (i : Fin n) : 0 < p i * w i := mul_pos (hp i) (hw i)
  exact stationary_of_detailedBalance (finiteMH_rowMarkov _ _ ht hQ) (finiteMH_balance _ _ ht) j

theorem reversible_energy_tilt_acceptance {n : ℕ}
    (p U : Fin n → ℝ) (β : ℝ) (Q : Fin n → Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hQ : rowMarkov Q) (hb : detailedBalance p Q)
    (i j : Fin n) (hij : i ≠ j) :
    finiteMH (fun k => p k * exp (-β * U k)) Q i j =
      Q i j * min 1 (exp (-β * (U j - U i))) := by
  rw [reversible_tilt_acceptance p (fun k => exp (-β * U k)) Q hp
    (fun k => exp_pos _) hQ hb i j hij, ← Real.exp_sub]
  have he : -β * U j - (-β * U i) = -β * (U j - U i) := by ring
  rw [he]

/-- A symmetric score matrix supplies the base reversible proposal through row
softmax; its original normalizers are the reversible masses. -/
theorem symmetric_scores_reversible_tilt {n : ℕ} [NeZero n]
    (z : Fin n → Fin n → ℝ) (hz : ∀ i j, z i j = z j i)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (i j : Fin n) (hij : i ≠ j) :
    finiteMH (fun k => kernelRowMass z k * w k) (fun k => softmax (z k)) i j =
      softmax (z i) j * min 1 (w j / w i) := by
  exact reversible_tilt_acceptance (kernelRowMass z) w (fun k => softmax (z k))
    (fun k => softmax_denom_pos (z k)) hw
    ⟨fun a b => (softmax_pos (z a) b).le, fun a => softmax_sum (z a)⟩
    (kernel_detailed_balance z hz) i j hij

end
end AuditoriaUsuario
