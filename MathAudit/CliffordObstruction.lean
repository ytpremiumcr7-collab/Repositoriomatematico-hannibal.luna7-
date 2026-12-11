module

public import MathAudit.AlgebraicChecks

/-! # The selected 2+1 representation has no fourth nonzero anticommuting matrix -/

@[expose] public section
open Matrix Complex
namespace AuditoriaUsuario
noncomputable section

theorem auditGamma_anticommutant_zero (M : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ μ, auditGamma μ * M + M * auditGamma μ = 0) : M = 0 := by
  have h00 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 0) (h 0)
  have h11 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 1 1) (h 0)
  have h1 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 0) (h 1)
  have h2 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 0) (h 2)
  norm_num [auditGamma, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h00 h11 h1 h2
  have hs : M 1 0 + M 0 1 = 0 := by
    apply (mul_eq_zero.mp _).resolve_left Complex.I_ne_zero
    linear_combination h1
  have hz00 : M 0 0 = 0 := h00
  have hz11 : M 1 1 = 0 := h11
  have hz01 : M 0 1 = 0 := by linear_combination (1/2 : ℂ)*hs - (1/2 : ℂ)*h2
  have hz10 : M 1 0 = 0 := by linear_combination (1/2 : ℂ)*hs + (1/2 : ℂ)*h2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hz00,hz01,hz10,hz11]

/-- In particular, a fourth spatial gamma cannot square to −I. -/
theorem auditGamma_no_fourth_spatial :
    ¬ ∃ M : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ μ, auditGamma μ * M + M * auditGamma μ = 0) ∧ M*M = -1 := by
  rintro ⟨M,h,h2⟩
  rw [auditGamma_anticommutant_zero M h, zero_mul] at h2
  have he := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 0) h2
  norm_num at he

end
end AuditoriaUsuario
