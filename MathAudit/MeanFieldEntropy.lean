module

public import MathAudit.GibbsInterface
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! # Entropy on the magnetization cube and its derivative through a state path -/

@[expose] public section

open Finset Real
namespace AuditoriaUsuario
noncomputable section

def spinEntropy (m : ℝ) : ℝ := Real.binEntropy ((1 + m) / 2)

def spinEntropySlope (m : ℝ) : ℝ := -(1 / 2 : ℝ) * log ((1 + m) / (1 - m))

theorem spinEntropy_eq (m : ℝ) :
    spinEntropy m =
      -(((1 + m) / 2) * log ((1 + m) / 2) + ((1 - m) / 2) * log ((1 - m) / 2)) := by
  have he : 1 - (1 + m) / 2 = (1 - m) / 2 := by ring
  unfold spinEntropy
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, he, Real.negMulLog_def]
  ring

theorem spinEntropy_endpoints : spinEntropy (-1) = 0 ∧ spinEntropy 1 = 0 := by
  norm_num [spinEntropy]

theorem spinEntropy_not_differentiable_endpoints :
    ¬ DifferentiableAt ℝ spinEntropy (-1) ∧ ¬ DifferentiableAt ℝ spinEntropy 1 := by
  have he : (fun p : ℝ => spinEntropy (2 * p - 1)) = Real.binEntropy := by
    funext p
    unfold spinEntropy
    congr 1
    ring
  have h' (p : ℝ) (hp : p = 0 ∨ p = 1) :
      ¬ DifferentiableAt ℝ spinEntropy (2 * p - 1) := by
    intro hd
    have hlin : DifferentiableAt ℝ (fun q : ℝ => 2 * q - 1) p := by fun_prop
    have hh := hd.comp p hlin
    change DifferentiableAt ℝ (fun q : ℝ => spinEntropy (2 * q - 1)) p at hh
    rw [he, Real.differentiableAt_binEntropy_iff_ne_zero_one] at hh
    exact hp.elim hh.1 hh.2
  constructor
  · simpa using h' 0 (Or.inl rfl)
  · have h1 := h' 1 (Or.inr rfl)
    norm_num at h1
    exact h1

theorem spinEntropy_hasDerivAt (m : ℝ) (hm₀ : -1 < m) (hm₁ : m < 1) :
    HasDerivAt spinEntropy (spinEntropySlope m) m := by
  have hp : 0 < (1 + m) / 2 := by linarith
  have hq : 0 < (1 - m) / 2 := by linarith
  have hp1 : (1 + m) / 2 ≠ 1 := by intro h; linarith
  have h := (Real.hasDerivAt_binEntropy hp.ne' hp1).comp m
    (((hasDerivAt_id m).const_add 1).div_const 2)
  have hqeq : 1 - (1 + m) / 2 = (1 - m) / 2 := by ring
  have hratio : ((1 + m) / 2) / ((1 - m) / 2) = (1 + m) / (1 - m) := by
    field_simp
  have he : (log (1 - (1 + m) / 2) - log ((1 + m) / 2)) * (1 / 2) =
      spinEntropySlope m := by
    rw [spinEntropySlope, hqeq, ← hratio, Real.log_div hp.ne' hq.ne']
    ring
  rw [he] at h
  exact h

theorem spinEntropySlope_zero_iff (m : ℝ) (hm₀ : -1 < m) (hm₁ : m < 1) :
    spinEntropySlope m = 0 ↔ m = 0 := by
  have hd : 0 < 1 - m := by linarith
  have hn : 0 < 1 + m := by linarith
  constructor
  · intro h
    have hlog : log ((1 + m) / (1 - m)) = log 1 := by
      rw [Real.log_one]
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    have hr := Real.log_injOn_pos (div_pos hn hd) zero_lt_one hlog
    have he := (div_eq_iff hd.ne').1 hr
    linarith
  · rintro rfl
    norm_num [spinEntropySlope]

theorem spinEntropy_deriv_ne_zero_iff (m : ℝ) (hm₀ : -1 < m) (hm₁ : m < 1) :
    deriv spinEntropy m ≠ 0 ↔ m ≠ 0 := by
  rw [(spinEntropy_hasDerivAt m hm₀ hm₁).deriv, ne_eq, spinEntropySlope_zero_iff m hm₀ hm₁]

def meanFieldEntropy {n : ℕ} (m : Fin n → ℝ) : ℝ :=
  ∑ i, spinEntropy (m i)

/-- Every component can depend on the same input coordinate or directional parameter. -/
theorem meanFieldEntropy_path_hasDerivAt {n : ℕ}
    (m : Fin n → ℝ → ℝ) (v : Fin n → ℝ) (t : ℝ)
    (hm : ∀ i, -1 < m i t ∧ m i t < 1)
    (hv : ∀ i, HasDerivAt (m i) (v i) t) :
    HasDerivAt (fun x => meanFieldEntropy (fun i => m i x))
      (∑ i, spinEntropySlope (m i t) * v i) t := by
  unfold meanFieldEntropy
  apply HasDerivAt.fun_sum
  intro i _
  exact (spinEntropy_hasDerivAt (m i t) (hm i).1 (hm i).2).comp t (hv i)

theorem meanFieldEntropy_directional {n : ℕ} (m v : Fin n → ℝ)
    (hm : ∀ i, -1 < m i ∧ m i < 1) :
    deriv (fun t => meanFieldEntropy (fun i => m i + t * v i)) 0 =
      ∑ i, spinEntropySlope (m i) * v i := by
  have h := meanFieldEntropy_path_hasDerivAt (fun i t => m i + t * v i) v 0
    (fun i => by simpa using hm i) (fun i => by
      simpa only [one_mul, id_eq] using (((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (m i)))
  simpa using h.deriv

theorem meanFieldEntropy_stationary_iff {n : ℕ} (m : Fin n → ℝ)
    (hm : ∀ i, -1 < m i ∧ m i < 1) :
    (∀ v : Fin n → ℝ, deriv (fun t => meanFieldEntropy (fun i => m i + t * v i)) 0 = 0) ↔
      ∀ i, m i = 0 := by
  constructor
  · intro h i
    have he := h (fun j => if j = i then 1 else 0)
    rw [meanFieldEntropy_directional _ _ hm] at he
    have hs : (∑ j : Fin n, spinEntropySlope (m j) * (if j = i then 1 else 0)) =
        spinEntropySlope (m i) := by
      simp [mul_ite]
    rw [hs] at he
    exact (spinEntropySlope_zero_iff (m i) (hm i).1 (hm i).2).1 he
  · intro h v
    rw [meanFieldEntropy_directional _ _ hm]
    simp [h, spinEntropySlope]

end
end AuditoriaUsuario
