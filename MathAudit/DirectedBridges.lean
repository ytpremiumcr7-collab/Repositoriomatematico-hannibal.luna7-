module

public import MathAudit.NegativeTemperatureCoefficient
public import MathAudit.AttentionReadoutCovariance
public import MathAudit.MonochromaticProposal

/-! # What transfers across the directed bridges -/

@[expose] public section
open Real Finset
namespace AuditoriaUsuario
noncomputable section

/-- A symmetric Gram chain can have exponentially large autocorrelation time.
For a symmetric two-state chain and the centered sign observable, tau is
P(0,0)/(2*P(0,1)). -/
theorem two_point_gram_tau (r : ℝ) :
    let x : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 0 then r else -r
    let p := softmax (gramScore x 0)
    p 0 / p 1 / 2 = exp (2 * r^2) / 2 := by
  dsimp only
  rw [softmax_odds]
  have he :
      gramScore (fun (i : Fin 2) (_ : Fin 1) => if i = 0 then r else -r) 0 0 -
      gramScore (fun (i : Fin 2) (_ : Fin 1) => if i = 0 then r else -r) 0 1 = 2*r^2 := by
    simp [gramScore]
    ring
  rw [he]

theorem two_point_gram_rows_symmetric (r : ℝ) :
    let x : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 0 then r else -r
    ∀ i j, softmax (gramScore x i) j = softmax (gramScore x j) i := by
  intro x
  apply (kernel_rows_symmetric_iff_mass_eq _ (gramScore_symm x)).2
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [kernelRowMass, gramScore, x, Fin.sum_univ_two, mul_comm, add_comm]

theorem two_point_gram_tau_strictly_exceeds_uniform (r : ℝ) (hr : r ≠ 0) :
    let x : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 0 then r else -r
    let p := softmax (gramScore x 0)
    (1 : ℝ) / 2 < p 0 / p 1 / 2 := by
  dsimp only
  rw [two_point_gram_tau]
  have hpos : 0 < 2*r^2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hr)
  linarith [Real.one_lt_exp_iff.mpr hpos]

/-- One bisection step on the residual, not one fixed-point iteration. -/
def b2BisectStep (f : ℝ → ℝ) (a b : ℝ) : ℝ × ℝ :=
  let m := (a+b)/2
  if m ≤ f m then (m,b) else (a,m)

theorem b2BisectStep_contains_and_halves (f : ℝ → ℝ) (a b x : ℝ)
    (ha : 0 < a) (hx : x ∈ Set.Icc a b)
    (hf : AntitoneOn f (Set.Ioi 0)) (hfix : f x = x) :
    x ∈ Set.Icc (b2BisectStep f a b).1 (b2BisectStep f a b).2 ∧
      (b2BisectStep f a b).2 - (b2BisectStep f a b).1 = (b-a)/2 ∧
      0 < (b2BisectStep f a b).1 := by
  have hax := hx.1
  have hxb := hx.2
  have hm : 0 < (a+b)/2 := by linarith
  have hxp : 0 < x := ha.trans_le hx.1
  by_cases h : (a+b)/2 ≤ f ((a+b)/2)
  · simp only [b2BisectStep, ite_eq_left h, Set.mem_Icc]
    have hmx : (a+b)/2 ≤ x := by
      by_contra! hh
      have hh' := hf hxp hm hh.le
      rw [hfix] at hh'
      linarith
    exact ⟨⟨hmx,hxb⟩, by ring, hm⟩
  · simp only [b2BisectStep, ite_eq_right h, Set.mem_Icc]
    have hxm : x ≤ (a+b)/2 := by
      by_contra! hh
      have hh' := hf hm hxp hh.le
      rw [hfix] at hh'
      exact h (hh.le.trans hh')
    exact ⟨⟨hax,hxm⟩, by ring, ha⟩

def b2Bisect (f : ℝ → ℝ) (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a,b)
  | n+1 => let prev := b2Bisect f a b n; b2BisectStep f prev.1 prev.2

theorem b2Bisect_certified (f : ℝ → ℝ) (a b x : ℝ)
    (ha : 0 < a) (hx : x ∈ Set.Icc a b)
    (hf : AntitoneOn f (Set.Ioi 0)) (hfix : f x = x) (n : ℕ) :
    x ∈ Set.Icc (b2Bisect f a b n).1 (b2Bisect f a b n).2 ∧
      (b2Bisect f a b n).2 - (b2Bisect f a b n).1 = (b-a)/2^n ∧
      0 < (b2Bisect f a b n).1 := by
  induction n with
  | zero =>
    simp only [b2Bisect, pow_zero, div_one]
    exact ⟨hx,True.intro,ha⟩
  | succ n ih =>
    have h := b2BisectStep_contains_and_halves f _ _ x ih.2.2 ih.1 hf hfix
    refine ⟨h.1, ?_, h.2.2⟩
    change (b2BisectStep f (b2Bisect f a b n).1 (b2Bisect f a b n).2).2 -
      (b2BisectStep f (b2Bisect f a b n).1 (b2Bisect f a b n).2).1 = _
    rw [h.2.1, ih.2.1, pow_succ, div_div]

end
end AuditoriaUsuario
