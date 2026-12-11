module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic

/-! # Clifford identities and operator algebra, independent of the model -/

@[expose] public section

open Matrix Complex
namespace AuditoriaUsuario
noncomputable section

def auditGamma : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, -1], !![0, I; I, 0], !![0, 1; -1, 0]]

def auditMinkowski (i j : Fin 3) : ℂ :=
  if i = j then if i = 0 then 1 else -1 else 0

theorem auditGamma_clifford (μ ν : Fin 3) :
    auditGamma μ * auditGamma ν + auditGamma ν * auditGamma μ =
      (2 * auditMinkowski μ ν) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases μ <;> fin_cases ν <;> fin_cases i <;> fin_cases j <;>
    norm_num [auditGamma, auditMinkowski, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, Complex.I_mul_I]

theorem repeated_gamma0_not_spatial :
    auditGamma 0 * auditGamma 0 ≠ -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro h
  have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  norm_num [auditGamma, Matrix.mul_apply, Fin.sum_univ_two] at hh

def auditComm {R : Type*} [Ring R] (M H : R) : R := M * H - H * M

theorem auditComm_zero_iff {R : Type*} [Ring R] (M H : R) :
    auditComm M H = 0 ↔ Commute M H := sub_eq_zero

theorem auditComm_smul_one {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (r : R) : auditComm M (r • 1) = 0 := by
  simp [auditComm]

/-- Conjugation by an inverse pair respects products. -/
theorem auditConjugate_mul {R : Type*} [Monoid R] (V U A B : R) (h : U * V = 1) :
    V * (A * B) * U = (V * A * U) * (V * B * U) := by
  symm
  calc
    (V * A * U) * (V * B * U) = V * A * (U * V) * B * U := by simp only [mul_assoc]
    _ = _ := by simp [h, mul_assoc]

theorem auditConjugate_trace {R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (V U M : Matrix ι ι R) (h : U * V = 1) :
    (V * M * U).trace = M.trace := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, h, one_mul]

theorem auditConjugate_selfAdjoint {R : Type*} [Monoid R] [StarMul R]
    (U M : R) (h : star M = M) : star (star U * M * U) = star U * M * U := by
  simp [star_mul, h, mul_assoc]

theorem auditComm_nonscalar_can_vanish :
    ∃ H : Matrix (Fin 2) (Fin 2) ℂ, (∀ c : ℂ, H ≠ c • 1) ∧ auditComm H H = 0 := by
  refine ⟨!![1, 0; 0, 0], ?_, sub_self _⟩
  intro c h
  have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) h
  simp at h0 h1
  rw [← h0] at h1
  exact zero_ne_one h1

/-- Bayes as a conditional-mass identity, for nonzero divisor in the inner conditional. -/
theorem bayes_from_joint (pa pb pab : ℝ) (ha : pa ≠ 0) :
    pab / pb = (pab / pa) * pa / pb := by rw [div_mul_cancel₀ _ ha]

end
end AuditoriaUsuario
