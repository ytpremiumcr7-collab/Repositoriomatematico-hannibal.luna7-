module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

/-! # Exact finite threshold checks and discrete recurrences -/

@[expose] public section

open Finset
namespace AuditoriaUsuario
noncomputable section

/-- Comparison in percentage points with a shared positive denominator. -/
theorem percentagePoint_gap_iff (a b n d : ℕ) (hn : 0 < n) :
    (b : ℝ) / n + (d : ℝ) / 100 ≤ (a : ℝ) / n ↔
      100 * b + d * n ≤ 100 * a := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hnr]
  have h : ((b : ℝ) / n + (d : ℝ) / 100) * n =
      (b : ℝ) + (d : ℝ) * n / 100 := by field_simp
  rw [h]
  have hc : ((100 * b + d * n : ℕ) : ℝ) ≤ ((100 * a : ℕ) : ℝ) ↔
      100 * b + d * n ≤ 100 * a := by norm_cast
  rw [← hc]
  push_cast
  constructor <;> intro h' <;> linarith

theorem n50_two_pp_requires_one (a b : ℕ) :
    (b : ℝ) / 50 + 2 / 100 ≤ (a : ℝ) / 50 ↔ b + 1 ≤ a := by
  change (b : ℝ) / ((50 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) / 100 ≤ (a : ℝ) / ((50 : ℕ) : ℝ) ↔ _
  rw [percentagePoint_gap_iff a b 50 2 (by decide)]
  omega

theorem n50_five_pp_requires_three (a b : ℕ) :
    (b : ℝ) / 50 + 5 / 100 ≤ (a : ℝ) / 50 ↔ b + 3 ≤ a := by
  change (b : ℝ) / ((50 : ℕ) : ℝ) + ((5 : ℕ) : ℝ) / 100 ≤ (a : ℝ) / ((50 : ℕ) : ℝ) ↔ _
  rw [percentagePoint_gap_iff a b 50 5 (by decide)]
  omega

/-- Number of equiprobable binary strings meeting a count cutoff. -/
def fairTailCount (n k : ℕ) : ℕ := ∑ j ∈ range (n + 1), if k ≤ j then n.choose j else 0

theorem fairTailCount_antitone (n : ℕ) : Antitone (fairTailCount n) := by
  intro a b hab
  apply Finset.sum_le_sum
  intro j _
  split_ifs with hb ha
  · rfl
  · omega
  · omega
  · rfl

theorem fair_binomial50_level5_iff (k : ℕ) :
    20 * fairTailCount 50 k ≤ 2 ^ 50 ↔ 32 ≤ k := by
  have h32 : 20 * fairTailCount 50 32 ≤ 2 ^ 50 := by decide
  have h31 : 2 ^ 50 < 20 * fairTailCount 50 31 := by decide
  constructor
  · intro hk
    by_contra! hn
    have h := fairTailCount_antitone 50 (show k ≤ 31 by omega)
    omega
  · intro hk
    have h := fairTailCount_antitone 50 hk
    omega

/-- Algebraic part of a variance recursion after the covariance term has vanished. -/
theorem affine_variance_transient (v : ℕ → ℝ) (a c V : ℝ)
    (hfix : V = a * V + c) (hrec : ∀ t, v (t + 1) = a * v t + c) (t : ℕ) :
    v t - V = a ^ t * (v 0 - V) := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      v (t + 1) - V = a * (v t - V) := by rw [hrec t]; linarith only [hfix]
      _ = a ^ (t + 1) * (v 0 - V) := by rw [ih, pow_succ]; ring

theorem sghmc_noise_variance_fixed (α η T : ℝ) (hα : 0 < α) (hα₂ : α < 2) :
    let V := (2 * α * η * T) / (1 - (1 - α)^2)
    V = (1 - α)^2 * V + 2 * α * η * T := by
  have hp : 0 < α * (2 - α) := mul_pos hα (sub_pos.mpr hα₂)
  have hd : 1 - (1 - α)^2 ≠ 0 := by nlinarith only [hp]
  dsimp
  field_simp
  ring

theorem affine_variance_tendsto (v : ℕ → ℝ) (a c V : ℝ) (ha : |a| < 1)
    (hfix : V = a * V + c) (hrec : ∀ t, v (t + 1) = a * v t + c) :
    Filter.Tendsto v Filter.atTop (nhds V) := by
  have he : v = fun t => a ^ t * (v 0 - V) + V := by
    funext t
    linarith only [affine_variance_transient v a c V hfix hrec t]
  rw [he]
  simpa using ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one ha).mul_const (v 0 - V)).add_const V

theorem sghmc_noise_variance_tendsto (v : ℕ → ℝ) (α η T : ℝ)
    (hα : 0 < α) (hα₂ : α < 2)
    (hrec : ∀ t, v (t + 1) = (1 - α)^2 * v t + 2 * α * η * T) :
    Filter.Tendsto v Filter.atTop (nhds ((2 * α * η * T) / (1 - (1 - α)^2))) := by
  have ha : |(1 - α)^2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    have hp : 0 < α * (2 - α) := mul_pos hα (sub_pos.mpr hα₂)
    nlinarith only [hp]
  exact affine_variance_tendsto v _ _ _ ha (sghmc_noise_variance_fixed α η T hα hα₂) hrec

/-- Constant input and zero initial moment: exact bias-correction identity. -/
theorem constant_moment (m : ℕ → ℝ) (β g : ℝ) (h0 : m 0 = 0)
    (hrec : ∀ t, m (t + 1) = β * m t + (1 - β) * g) (t : ℕ) :
    m t = (1 - β ^ t) * g := by
  induction t with
  | zero => simp [h0]
  | succ t ih => rw [hrec t, ih, pow_succ]; ring

theorem constant_moment_corrected (m : ℕ → ℝ) (β g : ℝ) (h0 : m 0 = 0)
    (hrec : ∀ t, m (t + 1) = β * m t + (1 - β) * g) (t : ℕ)
    (hβ : β ^ t ≠ 1) : m t / (1 - β ^ t) = g := by
  rw [constant_moment m β g h0 hrec]
  exact (div_eq_iff (sub_ne_zero.mpr (Ne.symm hβ))).2 (mul_comm _ _)

end
end AuditoriaUsuario
