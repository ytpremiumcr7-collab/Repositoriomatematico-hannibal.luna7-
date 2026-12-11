module

public import MathAudit.UniformToroidal
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # §1: exact discrete probability at a real threshold -/

@[expose] public section

namespace AuditoriaUsuario

/-- Uniform probability stays rational; the event uses a real-valued radius. -/
noncomputable def uniformToroidalProbReal {q : ℕ} (b : Fin q) (τ : ℝ) : ℚ := by
  classical
  exact (((Finset.univ : Finset (Fin q)).filter
    (fun a => (toroidalDistance a b : ℝ) ≤ τ)).card : ℚ) / (q : ℚ)

theorem card_toroidal_ball_real {q : ℕ} [NeZero q] (b : Fin q) (τ : ℝ) :
    (by
      classical
      exact ((Finset.univ : Finset (Fin q)).filter
        (fun a => (toroidalDistance a b : ℝ) ≤ τ)).card) =
      if τ < 0 then 0 else min q (2 * ⌊τ⌋₊ + 1) := by
  classical
  by_cases h : τ < 0
  · rw [ite_eq_left h]
    suffices hs : (Finset.univ : Finset (Fin q)).filter
        (fun a => (toroidalDistance a b : ℝ) ≤ τ) = ∅ by rw [hs]; simp
    apply Finset.filter_eq_empty_iff.mpr
    intro a _ ha
    exact (not_lt_of_ge (Nat.cast_nonneg (toroidalDistance a b))) (ha.trans_lt h)
  · rw [ite_eq_right h, ← card_toroidal_ball b ⌊τ⌋₊]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Nat.le_floor_iff (le_of_not_gt h)).symm

theorem p_uniforme_real {q : ℕ} [NeZero q] (b : Fin q) (τ : ℝ) :
    uniformToroidalProbReal b τ =
      if τ < 0 then 0 else (min q (2 * ⌊τ⌋₊ + 1) : ℕ) / (q : ℚ) := by
  unfold uniformToroidalProbReal
  rw [card_toroidal_ball_real]
  split <;> simp

theorem p_uniforme_real_nonneg {q : ℕ} [NeZero q] (b : Fin q) (τ : ℝ)
    (hτ : 0 ≤ τ) :
    uniformToroidalProbReal b τ = (min q (2 * ⌊τ⌋₊ + 1) : ℕ) / (q : ℚ) := by
  rw [p_uniforme_real, ite_eq_right (not_lt_of_ge hτ)]

end AuditoriaUsuario

namespace AuditoriaUsuario

/-- The smallest real radius with probability one is floor(q/2). -/
theorem p_uniforme_real_eq_one_iff {q : ℕ} [NeZero q] (b : Fin q) (τ : ℝ) :
    uniformToroidalProbReal b τ = 1 ↔ ((q / 2 : ℕ) : ℝ) ≤ τ := by
  have hq : (q : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne q
  by_cases hτ : τ < 0
  · rw [p_uniforme_real, ite_eq_left hτ]
    constructor
    · intro h; norm_num at h
    · intro h
      exact False.elim ((not_lt_of_ge (Nat.cast_nonneg (q / 2))) (h.trans_lt hτ))
  · have hn : 0 ≤ τ := le_of_not_gt hτ
    rw [p_uniforme_real_nonneg b τ hn, div_eq_iff hq, one_mul, Nat.cast_inj,
      ← Nat.le_floor_iff hn]
    omega

end AuditoriaUsuario
