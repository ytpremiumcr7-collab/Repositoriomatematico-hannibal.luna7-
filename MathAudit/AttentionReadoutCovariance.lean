module

public import MathAudit.StressInterfaces
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Quantitative effect of the entropy penalty on scalar readouts -/

@[expose] public section
open Finset Real
namespace AuditoriaUsuario
noncomputable section

def penaltyMass {n : ℕ} (S : Finset (Fin n)) (z H V : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ S, exp (z j - t * H j) * V j

def penaltyDenom {n : ℕ} (S : Finset (Fin n)) (z H : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ S, exp (z j - t * H j)

def penaltyReadout {n : ℕ} (S : Finset (Fin n)) (z H V : Fin n → ℝ) (t : ℝ) : ℝ :=
  penaltyMass S z H V t / penaltyDenom S z H t

theorem penaltyReadout_eq_weightedValue {n : ℕ} (S : Finset (Fin n)) (z H V : Fin n → ℝ)
    (t : ℝ) : penaltyReadout S z H V t = weightedValue (strictPenalized S z H t) V := by
  unfold penaltyReadout penaltyMass penaltyDenom weightedValue strictPenalized strictSoftmax
  simp_rw [smul_eq_mul, ite_mul, zero_mul, ← Finset.sum_filter]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem hasDerivAt_penaltyMass {n : ℕ} (S : Finset (Fin n)) (z H V : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (penaltyMass S z H V) (-penaltyMass S z H (fun j => H j * V j) t) t := by
  unfold penaltyMass
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro j _
  have hl := ((hasDerivAt_id' t).mul_const (H j)).const_sub (z j)
  have hh := ((Real.hasDerivAt_exp (z j - t * H j)).comp t hl).mul_const (V j)
  simpa only [Function.comp_apply, one_mul, mul_neg, neg_mul, mul_assoc] using hh

theorem hasDerivAt_penaltyDenom {n : ℕ} (S : Finset (Fin n)) (z H : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (penaltyDenom S z H) (-penaltyMass S z H H t) t := by
  have hfun : penaltyMass S z H (fun _ => 1) = penaltyDenom S z H := by
    funext x
    simp [penaltyMass, penaltyDenom]
  have h := hasDerivAt_penaltyMass S z H (fun _ => 1) t
  rw [hfun] at h
  simpa only [penaltyMass, mul_one] using h

/-- The response of any scalar readout is minus its covariance with the penalty. -/
theorem penaltyReadout_hasDerivAt_covariance {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty)
    (z H V : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (penaltyReadout S z H V)
      (penaltyReadout S z H V t * penaltyReadout S z H H t -
       penaltyReadout S z H (fun j => H j * V j) t) t := by
  have hd := (strictSoftmax_denom_pos hS (fun j => z j - t * H j)).ne'
  change penaltyDenom S z H t ≠ 0 at hd
  have he : penaltyReadout S z H V t * penaltyReadout S z H H t -
      penaltyReadout S z H (fun j => H j * V j) t =
        ((-penaltyMass S z H (fun j => H j * V j) t) * penaltyDenom S z H t -
          penaltyMass S z H V t * (-penaltyMass S z H H t)) / penaltyDenom S z H t ^ 2 := by
    unfold penaltyReadout
    field_simp [hd]
    ring
  rw [he]
  exact (hasDerivAt_penaltyMass S z H V t).fun_div
    (hasDerivAt_penaltyDenom S z H t) hd

theorem penaltyReadout_self_deriv {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty)
    (z H : Fin n → ℝ) (t : ℝ) :
    deriv (penaltyReadout S z H H) t =
      -(∑ j ∈ S, strictPenalized S z H t j * (H j - penaltyReadout S z H H t)^2) := by
  rw [(penaltyReadout_hasDerivAt_covariance S hS z H H t).deriv]
  let p := strictPenalized S z H t
  let m := penaltyReadout S z H H t
  have hread (V : Fin n → ℝ) : penaltyReadout S z H V t = ∑ j ∈ S, p j * V j := by
    unfold penaltyReadout penaltyMass
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [p, strictPenalized, strictSoftmax, ite_eq_left hj, penaltyDenom]
    ring
  have hmean : ∑ j ∈ S, p j * H j = m := (hread H).symm
  have hsum : ∑ j ∈ S, p j = 1 := by
    unfold p strictPenalized
    simp only [strictSoftmax]
    have ht : (∑ j ∈ S, (if j ∈ S then exp (z j - t * H j) /
        ∑ k ∈ S, exp (z k - t * H k) else 0)) =
        ∑ j ∈ S, exp (z j - t * H j) / ∑ k ∈ S, exp (z k - t * H k) :=
      Finset.sum_congr rfl (fun j hj => by simp [hj])
    rw [ht, ← Finset.sum_div, div_self (strictSoftmax_denom_pos hS _).ne']
  rw [hread (fun j => H j * H j)]
  change m * m - (∑ j ∈ S, p j * (H j * H j)) = -(∑ j ∈ S, p j * (H j - m)^2)
  have he : ∑ j ∈ S, p j * (H j - m)^2 =
      ∑ j ∈ S, (p j * (H j * H j) - (2*m) * (p j * H j) + m^2 * p j) :=
    Finset.sum_congr rfl (fun j _ => by ring)
  rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hmean, hsum]
  ring

theorem penaltyReadout_self_strictAnti {n : ℕ} (S : Finset (Fin n)) (z H : Fin n → ℝ)
    (hv : ∃ j ∈ S, ∃ k ∈ S, H j ≠ H k) :
    StrictAnti (penaltyReadout S z H H) := by
  obtain ⟨i,hi,j,hj,hij⟩ := hv
  have hs : S.Nonempty := ⟨i,hi⟩
  apply strictAnti_of_deriv_neg
  intro t
  rw [penaltyReadout_self_deriv S hs z H t]
  apply neg_lt_zero.mpr
  have hpos (k : Fin n) (hk : k ∈ S) : 0 < strictPenalized S z H t k := by
    simp only [strictPenalized, strictSoftmax, ite_eq_left hk]
    exact div_pos (exp_pos _) (strictSoftmax_denom_pos hs _)
  apply Finset.sum_pos' (fun k hk => mul_nonneg (hpos k hk).le (sq_nonneg _))
  by_cases h : H i = penaltyReadout S z H H t
  · exact ⟨j,hj,mul_pos (hpos j hj) (sq_pos_of_ne_zero (sub_ne_zero.mpr
      (fun hj' => hij (h.trans hj'.symm))))⟩
  · exact ⟨i,hi,mul_pos (hpos i hi) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))⟩

end
end AuditoriaUsuario
