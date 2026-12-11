module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Abs

/-! # §3: Euclidean least squares and local geometry of circular distance -/

@[expose] public section

open scoped RealInnerProductSpace Topology

namespace AuditoriaUsuario
noncomputable section

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Expand the residual at a displacement from a reference point in an unwrapped real model. -/
theorem leastSquares_displacement (A : E →L[ℝ] F) (s : E) (e : F) (v : E) :
    ‖A (s + v) - (A s + e)‖^2 = ‖A v‖^2 - 2 * ⟪A v, e⟫ + ‖e‖^2 := by
  rw [map_add]
  have h : A s + A v - (A s + e) = A v - e := by abel
  rw [h, norm_sub_sq_real]

/-- The reference is a global minimizer exactly when the error is orthogonal to the range.
No injectivity is needed for this equivalence. -/
theorem leastSquares_reference_min_iff_orthogonal (A : E →L[ℝ] F) (s : E) (e : F) :
    (∀ x : E, ‖A s - (A s + e)‖^2 ≤ ‖A x - (A s + e)‖^2) ↔
      ∀ v : E, ⟪A v, e⟫ = 0 := by
  have hbase : ‖A s - (A s + e)‖^2 = ‖e‖^2 := by
    have h : A s - (A s + e) = -e := by abel
    rw [h, norm_neg]
  constructor
  · intro h v
    by_cases hav : A v = 0
    · simp [hav]
    · have hn : 0 < ‖A v‖^2 := by positivity
      let c : ℝ := ⟪A v, e⟫
      let t : ℝ := c / ‖A v‖^2
      have hineq := h (s + t • v)
      rw [hbase, leastSquares_displacement, map_smul, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, real_inner_smul_left] at hineq
      change ‖e‖^2 ≤ t^2 * ‖A v‖^2 - 2 * (t * c) + ‖e‖^2 at hineq
      have heq : t^2 * ‖A v‖^2 - 2 * (t * c) = -(c^2 / ‖A v‖^2) := by
        dsimp [t]
        field_simp [hn.ne']
        ring
      rw [heq] at hineq
      by_contra hne
      have hc : 0 < c^2 := by
        change c ≠ 0 at hne
        positivity
      have hd := div_pos hc hn
      linarith
  · intro h x
    have hx : x = s + (x - s) := by abel
    conv_rhs => rw [hx]
    rw [hbase, leastSquares_displacement, h (x - s)]
    nlinarith [sq_nonneg ‖A (x - s)‖]

/-- With injectivity and orthogonality, every other point has strictly greater loss. -/
theorem leastSquares_reference_strict_of_injective_orthogonal
    (A : E →L[ℝ] F) (s : E) (e : F) (hA : Function.Injective A)
    (he : ∀ v : E, ⟪A v,e⟫ = 0) (x : E) (hx : x ≠ s) :
    ‖A s - (A s + e)‖^2 < ‖A x - (A s + e)‖^2 := by
  have hbase : ‖A s - (A s + e)‖^2 = ‖e‖^2 := by
    have h : A s - (A s + e) = -e := by abel
    rw [h, norm_neg]
  have hA0 : A (x - s) ≠ 0 := by
    intro h
    apply hx
    exact sub_eq_zero.mp (hA (by simpa using h))
  have hp : 0 < ‖A (x - s)‖^2 := by positivity
  have hx' : x = s + (x - s) := by abel
  conv_rhs => rw [hx']
  rw [hbase, leastSquares_displacement, he (x - s)]
  linarith

/-- The exact condition for some point to have lower loss than the reference. -/
theorem leastSquares_exists_improvement_iff_not_orthogonal
    (A : E →L[ℝ] F) (s : E) (e : F) :
    (∃ x : E, ‖A x - (A s + e)‖^2 < ‖A s - (A s + e)‖^2) ↔
      ∃ v : E, ⟪A v, e⟫ ≠ 0 := by
  rw [← not_forall, ← leastSquares_reference_min_iff_orthogonal A s e]
  push Not
  rfl

/-- One injective real line in a two-dimensional real inner product space. -/
def leastSquaresAxisMap : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1)

def leastSquaresOrthError : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

/-- Nonzero noise can leave the unique least-squares minimizer exactly at the reference. -/
theorem leastSquares_nonzero_error_counterexample :
    Function.Injective leastSquaresAxisMap ∧ leastSquaresOrthError ≠ 0 ∧
      ∀ x : ℝ, x ≠ 0 →
        ‖leastSquaresAxisMap (0 : ℝ) - (leastSquaresAxisMap 0 + leastSquaresOrthError)‖^2 <
        ‖leastSquaresAxisMap x - (leastSquaresAxisMap 0 + leastSquaresOrthError)‖^2 := by
  have hA : Function.Injective leastSquaresAxisMap := by
    intro x y h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simpa [leastSquaresAxisMap] using h0
  have he : leastSquaresOrthError ≠ 0 := by
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    norm_num [leastSquaresOrthError] at h1
  have horth (v : ℝ) : ⟪leastSquaresAxisMap v, leastSquaresOrthError⟫ = 0 := by
    simp [leastSquaresAxisMap, leastSquaresOrthError, real_inner_smul_left,
      EuclideanSpace.inner_single_left]
  exact ⟨hA, he, leastSquares_reference_strict_of_injective_orthogonal _ _ _ hA horth⟩

/-- An integer residual can vanish modulo q while its real squared magnitude is positive. -/
theorem modular_residual_nonzero_multiple (q k : ℤ) (hq : q ≠ 0) (hk : k ≠ 0) :
    (q * k) % q = 0 ∧ (0 : ℝ) < ((q * k : ℤ) : ℝ)^2 := by
  constructor
  · simp
  · have hm : (((q * k : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast mul_ne_zero hq hk
    positivity

/-- Circular distance represented on the real window |t| ≤ q around a coincidence. -/
def circularDistanceWindow (q t : ℝ) : ℝ := min |t| (q - |t|)

theorem circularDistanceWindow_near_zero (q t : ℝ) (ht : |t| < q / 2) :
    circularDistanceWindow q t = |t| := by
  unfold circularDistanceWindow
  exact min_eq_left (by linarith)

theorem circularDistanceWindow_near_antipode (q t : ℝ)
    (ht : |t| < q / 2) :
    circularDistanceWindow q (q / 2 + t) = q / 2 - |t| := by
  have hpos : 0 ≤ q / 2 + t := by linarith [neg_abs_le t]
  unfold circularDistanceWindow
  rw [abs_of_nonneg hpos]
  by_cases h : 0 ≤ t
  · rw [abs_of_nonneg h, min_eq_right (by linarith)]
    ring
  · have h' : t ≤ 0 := le_of_not_ge h
    rw [abs_of_nonpos h', min_eq_left (by linarith)]
    ring

theorem not_differentiableAt_circular_coincidence (q : ℝ) (hq : 0 < q) :
    ¬ DifferentiableAt ℝ (circularDistanceWindow q) 0 := by
  intro h
  apply not_differentiableAt_abs_zero
  apply h.congr_of_eventuallyEq
  refine Metric.eventually_nhds_iff_ball.mpr ⟨q/2, by positivity, fun t ht => ?_⟩
  have ht' : |t| < q / 2 := by
    simpa [Metric.mem_ball, Real.dist_eq] using ht
  exact (circularDistanceWindow_near_zero q t ht').symm

theorem not_differentiableAt_circular_antipodal_chart (q : ℝ) (hq : 0 < q) :
    ¬ DifferentiableAt ℝ (fun t : ℝ => circularDistanceWindow q (q/2 + t)) 0 := by
  intro h
  have h' : DifferentiableAt ℝ (fun t : ℝ => q/2 - |t|) 0 := by
    apply h.congr_of_eventuallyEq
    refine Metric.eventually_nhds_iff_ball.mpr ⟨q/2, by positivity, fun t ht => ?_⟩
    have ht' : |t| < q/2 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    exact (circularDistanceWindow_near_antipode q t ht').symm
  apply not_differentiableAt_abs_zero
  simpa using (differentiableAt_const (c := q/2)).sub h'

end
end AuditoriaUsuario

namespace AuditoriaUsuario
noncomputable section

open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Derivative of an ordinary real least-squares residual, not of a modular metric. -/
theorem euclidean_residual_fderiv_apply (A : E →L[ℝ] F) (b : F) (x v : E) :
    fderiv ℝ (fun y : E => ‖A y - b‖^2) x v = 2 * ⟪A x - b, A v⟫ := by
  have hA : HasFDerivAt (fun y : E => A y - b) A x := A.hasFDerivAt.sub_const b
  rw [hA.norm_sq.fderiv]
  simp [inner_sub_left]

/-- In this quadratic model, stationarity and global minimality coincide. -/
theorem euclidean_residual_stationary_iff_global_min (A : E →L[ℝ] F) (b : F) (x : E) :
    fderiv ℝ (fun y : E => ‖A y - b‖^2) x = 0 ↔
      ∀ y : E, ‖A x - b‖^2 ≤ ‖A y - b‖^2 := by
  let e : F := b - A x
  have hb : b = A x + e := by dsimp [e]; abel
  have hd (v : E) : fderiv ℝ (fun y : E => ‖A y - b‖^2) x v = -2 * ⟪A v, e⟫ := by
    rw [euclidean_residual_fderiv_apply, hb]
    have hn : A x - (A x + e) = -e := by abel
    rw [hn, inner_neg_left, real_inner_comm e (A v)]
    ring
  constructor
  · intro h
    rw [hb]
    apply (leastSquares_reference_min_iff_orthogonal A x e).2
    intro v
    have hv := hd v
    rw [h, zero_apply] at hv
    linarith
  · intro h
    have ho : ∀ v : E, ⟪A v,e⟫ = 0 := by
      apply (leastSquares_reference_min_iff_orthogonal A x e).1
      rw [← hb]
      exact h
    ext v
    rw [hd, ho, mul_zero, zero_apply]

end
end AuditoriaUsuario
