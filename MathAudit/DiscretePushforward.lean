module

public import MathAudit.UniformToroidal
public import Mathlib.Tactic

/-! # Finite laws fold by summing fibers, not by selecting representatives -/

@[expose] public section
open Finset
namespace AuditoriaUsuario
noncomputable section

def fiberMass {A B : Type*} [Fintype A] [DecidableEq B]
    (f : A → B) (w : A → ℝ) (b : B) : ℝ :=
  ∑ a, if f a = b then w a else 0

theorem fiberMass_nonneg {A B : Type*} [Fintype A] [DecidableEq B]
    (f : A → B) (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (b : B) :
    0 ≤ fiberMass f w b := by
  unfold fiberMass
  exact Finset.sum_nonneg (fun a _ => by split <;> simp [hw])

theorem fiberMass_sum {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (w : A → ℝ) : ∑ b, fiberMass f w b = ∑ a, w a := by
  unfold fiberMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem fiberMass_comp {A B C : Type*} [Fintype A] [Fintype B]
    [DecidableEq B] [DecidableEq C] (f : A → B) (g : B → C) (w : A → ℝ) (c : C) :
    fiberMass g (fiberMass f w) c = fiberMass (g ∘ f) w c := by
  unfold fiberMass
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem finite_fold_counts_all_representatives :
    fiberMass (![0,1,0] : Fin 3 → Fin 2) (fun _ => (1:ℝ)/3) 0 = 2/3 := by
  norm_num [fiberMass, Fin.sum_univ_succ]

end
end AuditoriaUsuario
