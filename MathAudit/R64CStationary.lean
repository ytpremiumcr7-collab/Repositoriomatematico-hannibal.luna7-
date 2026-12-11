module

public import MathAudit.R64BQuantitative

/-! # R6.4-C: pointwise stationary logits -/

@[expose] public section

open Finset Real

namespace AuditoriaUsuario
noncomputable section
variable {n : ℕ} [NeZero n]

/-- Gibbs weights are strictly positive, so zero weighted variance forces all logits equal. -/
theorem betaVariance_eq_zero_iff_const (z : Fin n → ℝ) (β : ℝ) :
    betaVariance z β = 0 ↔ ∀ i j, z i = z j := by
  rw [betaVariance_eq_centered_sum]
  let p := softmax (betaLogits z β)
  let m := betaMean z β
  have hnn (i : Fin n) : 0 ≤ p i * (z i - m)^2 :=
    mul_nonneg (softmax_pos _ i).le (sq_nonneg _)
  constructor
  · intro hz
    have hpoint (i : Fin n) : z i = m := by
      have hle : p i * (z i - m)^2 ≤ ∑ j, p j * (z j - m)^2 :=
        Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
      change (∑ j, p j * (z j - m)^2) = 0 at hz
      rw [hz] at hle
      have hzero := le_antisymm hle (hnn i)
      have hs : (z i - m)^2 = 0 := (mul_eq_zero.mp hzero).resolve_left (softmax_pos _ i).ne'
      nlinarith [sq_nonneg (z i - m)]
    exact fun i j => (hpoint i).trans (hpoint j).symm
  · intro hz
    let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    have hm : m = z i₀ := by
      change betaMean z β = z i₀
      rw [betaMean_eq_sum]
      calc
        _ = ∑ i, p i * z i₀ := Finset.sum_congr rfl fun i _ => by rw [hz i i₀]
        _ = _ := by rw [← Finset.sum_mul, softmax_sum, one_mul]
    change (∑ j, p j * (z j - m)^2) = 0
    exact Finset.sum_eq_zero fun i _ => by rw [hm, hz i i₀, sub_self]; simp

/-- Evaluation of the Fréchet derivative along the logit vector itself. -/
theorem entropy_fderiv_radial (z : Fin n → ℝ) :
    fderiv ℝ (fun w : Fin n → ℝ => entropy (softmax w)) z z =
      -betaVariance z 1 := by
  let f : (Fin n → ℝ) → ℝ := fun w => entropy (softmax w)
  have hpath : HasDerivAt (fun t : ℝ => t • z) z 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const z
  have hf : HasFDerivAt f (fderiv ℝ f z) ((1 : ℝ) • z) := by
    simpa using (differentiable_entropy_softmax z).hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => f (t • z)) (fderiv ℝ f z z) 1 := by
    change HasDerivAt (f ∘ fun t : ℝ => t • z) (fderiv ℝ f z z) 1
    exact HasFDerivAt.comp_hasDerivAt (1 : ℝ) hf hpath
  have hbeta : HasDerivAt (fun t : ℝ => f (t • z)) (-betaVariance z 1) 1 := by
    have he (t : ℝ) : t • z = betaLogits z t := by
      funext i
      simp [betaLogits, Pi.smul_apply, smul_eq_mul]
    simp_rw [he]
    simpa only [neg_one_mul] using hasDerivAt_entropy_beta z 1
  exact hcomp.unique hbeta

theorem entropy_fderiv_zero_iff_const (z : Fin n → ℝ) :
    fderiv ℝ (fun w : Fin n → ℝ => entropy (softmax w)) z = 0 ↔ ∀ i j, z i = z j := by
  constructor
  · intro hz
    have h := entropy_fderiv_radial z
    rw [hz] at h
    apply (betaVariance_eq_zero_iff_const z 1).mp
    simpa using h.symm
  · intro hz
    let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    have he : z = fun _ => z i₀ := funext (fun i => hz i i₀)
    have hm : IsLocalMax (fun w : Fin n → ℝ => entropy (softmax w)) z := by
      unfold IsLocalMax
      apply Filter.Eventually.of_forall
      intro w
      change entropy (softmax w) ≤ entropy (softmax z)
      rw [he, entropy_softmax_const]
      exact entropy_le_log_n w
    exact hm.fderiv_eq_zero

end
end AuditoriaUsuario

namespace AuditoriaUsuario
noncomputable section
variable {n : ℕ} [NeZero n]

/-- At a point, the scaled Euclidean gradient vanishes exactly in the two stated cases. -/
theorem r64c_euclidean_gradient_at_eq_zero_iff (x : EuclideanSpace ℝ (Fin n)) (lamH : ℝ) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) =>
      lamH * entropy (softmax (EuclideanSpace.equiv (Fin n) ℝ y))) x = 0 ↔
      lamH = 0 ∨ ∀ i j, (EuclideanSpace.equiv (Fin n) ℝ x) i = (EuclideanSpace.equiv (Fin n) ℝ x) j := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let f : (Fin n → ℝ) → ℝ := fun z => entropy (softmax z)
  let g₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => f (e y)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y => lamH * g₀ y
  change gradient g x = 0 ↔ lamH = 0 ∨ ∀ i j, (e x) i = (e x) j
  have hchain : fderiv ℝ g₀ x = (fderiv ℝ f (e x)).comp e.toContinuousLinearMap :=
    (((differentiable_entropy_softmax (e x)).hasFDerivAt).comp x
      e.toContinuousLinearMap.hasFDerivAt).fderiv
  have hg₀ : DifferentiableAt ℝ g₀ x :=
    (differentiable_entropy_softmax.comp e.differentiable) x
  have hscale : fderiv ℝ g x = lamH • fderiv ℝ g₀ x := by
    unfold g
    exact fderiv_const_mul hg₀ lamH
  have hdual : gradient g x = 0 ↔ fderiv ℝ g x = 0 := by
    rw [← toDual_gradient]
    constructor
    · intro h
      rw [h, map_zero]
    · intro h
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
      simpa using h
  have hcomp :
      (fderiv ℝ f (e x)).comp e.toContinuousLinearMap = 0 ↔ fderiv ℝ f (e x) = 0 := by
    constructor
    · intro h
      ext w
      have ha := congrArg (fun D => D (e.symm w)) h
      simpa [ContinuousLinearMap.comp_apply] using ha
    · intro h
      simp [h]
  rw [hdual, hscale, smul_eq_zero, hchain, hcomp]
  exact or_congr Iff.rfl (entropy_fderiv_zero_iff_const (e x))

end
end AuditoriaUsuario

namespace AuditoriaUsuario
noncomputable section
variable {n : ℕ} [NeZero n]

/-- With nonconstant logits, increasing a positive temperature strictly increases entropy. -/
theorem entropy_strictMonoOn_positive_temperature (z : Fin n → ℝ)
    (hz : ∃ i j, z i ≠ z j) :
    StrictMonoOn (fun T : ℝ => entropy (softmax (fun i => z i / T))) (Set.Ioi 0) := by
  obtain ⟨i, j, hij⟩ := hz
  apply strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
  · intro T hT
    have hpos : 0 < T := hT
    exact (hasDerivAt_entropy_temperature z T hpos.ne').continuousAt.continuousWithinAt
  · intro T hT
    have hpos : 0 < T := interior_subset hT
    have hne : betaVariance z T⁻¹ ≠ 0 :=
      fun h => hij ((betaVariance_eq_zero_iff_const z T⁻¹).1 h i j)
    rw [(hasDerivAt_entropy_temperature z T hpos.ne').deriv]
    exact div_pos (lt_of_le_of_ne (betaVariance_nonneg z _) hne.symm) (by positivity)

end
end AuditoriaUsuario
