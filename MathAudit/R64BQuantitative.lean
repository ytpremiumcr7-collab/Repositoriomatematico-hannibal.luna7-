module

public import MathAudit.R64B
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # R6.4-B: a quantitative sufficient criterion for contraction -/

@[expose] public section

open Finset Real Filter
open scoped Topology

namespace AuditoriaUsuario
noncomputable section

variable {n : ℕ} [NeZero n]

def betaLogits (z : Fin n → ℝ) (β : ℝ) : Fin n → ℝ := fun i => β * z i

def betaPartition (z : Fin n → ℝ) (β : ℝ) : ℝ := ∑ i, exp (β * z i)
def betaFirst (z : Fin n → ℝ) (β : ℝ) : ℝ := ∑ i, exp (β * z i) * z i
def betaSecond (z : Fin n → ℝ) (β : ℝ) : ℝ := ∑ i, exp (β * z i) * (z i)^2
def betaMean (z : Fin n → ℝ) (β : ℝ) : ℝ := betaFirst z β / betaPartition z β
def betaVariance (z : Fin n → ℝ) (β : ℝ) : ℝ :=
  betaSecond z β / betaPartition z β - (betaMean z β)^2

lemma betaPartition_pos (z : Fin n → ℝ) (β : ℝ) : 0 < betaPartition z β :=
  softmax_denom_pos (betaLogits z β)

omit [NeZero n] in
lemma hasDerivAt_betaPartition (z : Fin n → ℝ) (β : ℝ) :
    HasDerivAt (betaPartition z) (betaFirst z β) β := by
  unfold betaPartition betaFirst
  refine HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => ?_)
  simpa [Function.comp_def] using (Real.hasDerivAt_exp (β * z i)).comp β ((hasDerivAt_id' β).mul_const (z i))

omit [NeZero n] in
lemma hasDerivAt_betaFirst (z : Fin n → ℝ) (β : ℝ) :
    HasDerivAt (betaFirst z) (betaSecond z β) β := by
  unfold betaFirst betaSecond
  refine HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => ?_)
  have h := (Real.hasDerivAt_exp (β * z i)).comp β ((hasDerivAt_id' β).mul_const (z i))
  simpa [pow_two, mul_assoc] using h.mul_const (z i)

lemma hasDerivAt_betaMean (z : Fin n → ℝ) (β : ℝ) :
    HasDerivAt (betaMean z) (betaVariance z β) β := by
  have hZ : betaPartition z β ≠ 0 := (betaPartition_pos z β).ne'
  change HasDerivAt (fun b => betaFirst z b / betaPartition z b) (betaVariance z β) β
  convert (hasDerivAt_betaFirst z β).fun_div (hasDerivAt_betaPartition z β) hZ using 1
  unfold betaVariance betaMean
  field_simp

omit [NeZero n] in
lemma betaMean_eq_sum (z : Fin n → ℝ) (β : ℝ) :
    betaMean z β = ∑ i, softmax (betaLogits z β) i * z i := by
  unfold betaMean betaFirst betaPartition softmax betaLogits
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [NeZero n] in
lemma betaSecond_eq_sum (z : Fin n → ℝ) (β : ℝ) :
    betaSecond z β / betaPartition z β = ∑ i, softmax (betaLogits z β) i * (z i)^2 := by
  unfold betaSecond betaPartition softmax betaLogits
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem entropy_beta_eq (z : Fin n → ℝ) (β : ℝ) :
    entropy (softmax (betaLogits z β)) = log (betaPartition z β) - β * betaMean z β := by
  rw [entropy_softmax_logsumexp, betaMean_eq_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by unfold betaLogits; ring

theorem hasDerivAt_entropy_beta (z : Fin n → ℝ) (β : ℝ) :
    HasDerivAt (fun b => entropy (softmax (betaLogits z b))) (-β * betaVariance z β) β := by
  simp_rw [entropy_beta_eq]
  have hlog := (hasDerivAt_betaPartition z β).log (betaPartition_pos z β).ne'
  have hm := (hasDerivAt_id' β).fun_mul (hasDerivAt_betaMean z β)
  convert hlog.sub hm using 1
  change -β * betaVariance z β = betaMean z β -
    (1 * betaMean z β + β * betaVariance z β)
  ring

/-- In positive temperature, the entropy derivative is the weighted variance divided by T cubed. -/
theorem hasDerivAt_entropy_temperature (z : Fin n → ℝ) (T : ℝ) (hT : T ≠ 0) :
    HasDerivAt (fun t : ℝ => entropy (softmax (fun i => z i / t)))
      (betaVariance z T⁻¹ / T^3) T := by
  have hh := (hasDerivAt_entropy_beta z T⁻¹).comp T (hasDerivAt_inv hT)
  have hfun : (fun t : ℝ => entropy (softmax (fun i => z i / t))) =
      ((fun b => entropy (softmax (betaLogits z b))) ∘ fun t : ℝ => t⁻¹) := by
    funext t
    congr 2
    funext i
    simp [betaLogits, div_eq_mul_inv, mul_comm]
  rw [hfun]
  convert hh using 1
  field_simp

theorem hasDerivAt_B2_map (z : Fin n → ℝ) (T₀ lamH T : ℝ) (hT : T ≠ 0) :
    HasDerivAt (T_B2_map z T₀ lamH)
      (lamH * (betaVariance z T⁻¹ / T^3)) T := by
  unfold T_B2_map T_B1
  simpa using ((hasDerivAt_entropy_temperature z T hT).const_mul lamH).const_add T₀

end
end AuditoriaUsuario

namespace AuditoriaUsuario
noncomputable section
variable {n : ℕ} [NeZero n]

theorem betaVariance_eq_centered_sum (z : Fin n → ℝ) (β : ℝ) :
    betaVariance z β =
      ∑ i, softmax (betaLogits z β) i * (z i - betaMean z β)^2 := by
  let p := softmax (betaLogits z β)
  let m := betaMean z β
  have hm : ∑ i, p i * z i = m := (betaMean_eq_sum z β).symm
  have hsum : ∑ i, p i = 1 := softmax_sum _
  symm
  calc
    _ = ∑ i, (p i * (z i)^2 - (2 * m) * (p i * z i) + m^2 * p i) :=
      Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hm, hsum]
      change (∑ i, softmax (betaLogits z β) i * (z i)^2) - 2 * m * m + m^2 * 1 = _
      rw [← betaSecond_eq_sum]
      unfold betaVariance
      change _ = _ - m^2
      ring

theorem betaVariance_nonneg (z : Fin n → ℝ) (β : ℝ) : 0 ≤ betaVariance z β := by
  rw [betaVariance_eq_centered_sum]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (softmax_pos _ i).le (sq_nonneg _)

/-- Popoviciu's bound for the Gibbs weights associated to the logits. -/
theorem betaVariance_le_range_sq_div_four (z : Fin n → ℝ) (β lo hi : ℝ)
    (hlo : ∀ i, lo ≤ z i) (hhi : ∀ i, z i ≤ hi) :
    betaVariance z β ≤ (hi - lo)^2 / 4 := by
  let p := softmax (betaLogits z β)
  have hμ : ∑ i, p i * z i = betaMean z β := (betaMean_eq_sum z β).symm
  have hp : ∑ i, p i = 1 := softmax_sum _
  have hterm (i : Fin n) : p i * (z i)^2 ≤ (lo + hi) * (p i * z i) - (lo * hi) * p i := by
    have hq : (z i)^2 ≤ (lo + hi) * z i - lo * hi := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hlo i)) (sub_nonneg.mpr (hhi i))]
    have hh := mul_le_mul_of_nonneg_left hq (softmax_pos (betaLogits z β) i).le
    change p i * (z i)^2 ≤ p i * ((lo + hi) * z i - lo * hi) at hh
    nlinarith only [hh]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hμ, hp] at hs
  have hs' : betaSecond z β / betaPartition z β ≤
      (lo + hi) * betaMean z β - lo * hi := by
    rw [betaSecond_eq_sum]
    simpa [p] using hs
  unfold betaVariance
  nlinarith only [hs', sq_nonneg (betaMean z β - (lo + hi) / 2)]

end
end AuditoriaUsuario

namespace AuditoriaUsuario
noncomputable section
variable {n : ℕ} [NeZero n]

/-- Certified Lipschitz constant on temperatures at least T₀. -/
def B2LipschitzBound (T₀ lamH lo hi : ℝ) : ℝ := lamH * ((hi - lo)^2 / 4) / T₀^3

theorem B2LipschitzBound_nonneg (T₀ lamH lo hi : ℝ)
    (hT₀ : 0 < T₀) (hlam : 0 ≤ lamH) : 0 ≤ B2LipschitzBound T₀ lamH lo hi := by
  unfold B2LipschitzBound
  positivity

theorem abs_deriv_B2_map_le (z : Fin n → ℝ) (T₀ lamH lo hi T : ℝ)
    (hT₀ : 0 < T₀) (hT : T₀ ≤ T) (hlam : 0 ≤ lamH)
    (hlo : ∀ i, lo ≤ z i) (hhi : ∀ i, z i ≤ hi) :
    |deriv (T_B2_map z T₀ lamH) T| ≤ B2LipschitzBound T₀ lamH lo hi := by
  have hpos := hT₀.trans_le hT
  have hn : 0 ≤ betaVariance z T⁻¹ := betaVariance_nonneg z _
  have hb := betaVariance_le_range_sq_div_four z T⁻¹ lo hi hlo hhi
  rw [(hasDerivAt_B2_map z T₀ lamH T hpos.ne').deriv]
  have hnonneg : 0 ≤ lamH * (betaVariance z T⁻¹ / T^3) := by positivity
  rw [abs_of_nonneg hnonneg]
  calc
    _ ≤ lamH * (((hi - lo)^2 / 4) / T^3) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb (by positivity)) hlam
    _ ≤ B2LipschitzBound T₀ lamH lo hi := by
      unfold B2LipschitzBound
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hT₀.le hT 3)

theorem B2_lipschitz_on_positive_ray (z : Fin n → ℝ) (T₀ lamH lo hi : ℝ)
    (hT₀ : 0 < T₀) (hlam : 0 ≤ lamH) (hlo : ∀ i, lo ≤ z i) (hhi : ∀ i, z i ≤ hi)
    (a b : ℝ) (ha : T₀ ≤ a) (hb : T₀ ≤ b) :
    |T_B2_map z T₀ lamH a - T_B2_map z T₀ lamH b|
      ≤ B2LipschitzBound T₀ lamH lo hi * |a - b| := by
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := T_B2_map z T₀ lamH) (s := Set.Ici T₀)
    (fun t ht => (hasDerivAt_B2_map z T₀ lamH t (hT₀.trans_le ht).ne').differentiableAt)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      exact abs_deriv_B2_map_le z T₀ lamH lo hi t hT₀ ht hlam hlo hhi)
    (convex_Ici T₀) hb ha
  simpa only [Real.norm_eq_abs] using hh

theorem B2LipschitzBound_lt_one_iff (T₀ lamH lo hi : ℝ) (hT₀ : 0 < T₀) :
    B2LipschitzBound T₀ lamH lo hi < 1 ↔ lamH * (hi - lo)^2 < 4 * T₀^3 := by
  unfold B2LipschitzBound
  rw [div_lt_iff₀ (by positivity : 0 < T₀^3)]
  constructor <;> intro h <;> linarith

/-- Banach with an explicit bound instead of an assumed contraction inequality. -/
theorem r64b_B2_fixed_point_of_logit_range (z : Fin n → ℝ) (T₀ lamH lo hi : ℝ)
    (hT₀ : 0 < T₀) (hlam : 0 ≤ lamH) (hlo : ∀ i, lo ≤ z i) (hhi : ∀ i, z i ≤ hi)
    (hsmall : lamH * (hi - lo)^2 < 4 * T₀^3) :
    ∃ T ∈ Set.Icc T₀ (T₀ + lamH * log n), 0 < T ∧ T_B2_map z T₀ lamH T = T ∧
      T_B2_converges z T₀ lamH T ∧
      ∀ U ∈ Set.Icc T₀ (T₀ + lamH * log n), T_B2_map z T₀ lamH U = U → U = T := by
  apply r64b_B2_fixed_point_exists_Icc_local z T₀ lamH hT₀ hlam
  exact ⟨B2LipschitzBound T₀ lamH lo hi, B2LipschitzBound_nonneg T₀ lamH lo hi hT₀ hlam,
    (B2LipschitzBound_lt_one_iff T₀ lamH lo hi hT₀).2 hsmall,
    fun a b ha hb => B2_lipschitz_on_positive_ray z T₀ lamH lo hi hT₀ hlam hlo hhi a b ha.1 hb.1⟩

end
end AuditoriaUsuario

namespace AuditoriaUsuario
noncomputable section
variable {n : ℕ} [NeZero n]

theorem abs_deriv_B2_map_le_of_lower_bound (z : Fin n → ℝ) (T₀ lamH lo hi L T : ℝ)
    (hL : 0 < L) (hT : L ≤ T) (hlo : ∀ i, lo ≤ z i) (hhi : ∀ i, z i ≤ hi) :
    |deriv (T_B2_map z T₀ lamH) T| ≤ B2LipschitzBound L |lamH| lo hi := by
  have hpos := hL.trans_le hT
  have hn : 0 ≤ betaVariance z T⁻¹ := betaVariance_nonneg z _
  have hb := betaVariance_le_range_sq_div_four z T⁻¹ lo hi hlo hhi
  rw [(hasDerivAt_B2_map z T₀ lamH T hpos.ne').deriv, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ betaVariance z T⁻¹ / T^3)]
  calc
    _ ≤ |lamH| * (((hi - lo)^2 / 4) / T^3) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb (by positivity)) (abs_nonneg _)
    _ ≤ B2LipschitzBound L |lamH| lo hi := by
      unfold B2LipschitzBound
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hL.le hT 3)

theorem B2_lipschitz_of_lower_bound (z : Fin n → ℝ) (T₀ lamH lo hi L : ℝ)
    (hL : 0 < L) (hlo : ∀ i, lo ≤ z i) (hhi : ∀ i, z i ≤ hi)
    (a b : ℝ) (ha : L ≤ a) (hb : L ≤ b) :
    |T_B2_map z T₀ lamH a - T_B2_map z T₀ lamH b|
      ≤ B2LipschitzBound L |lamH| lo hi * |a - b| := by
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := T_B2_map z T₀ lamH) (s := Set.Ici L)
    (fun t ht => (hasDerivAt_B2_map z T₀ lamH t (hL.trans_le ht).ne').differentiableAt)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      exact abs_deriv_B2_map_le_of_lower_bound z T₀ lamH lo hi L t hL ht hlo hhi)
    (convex_Ici L) hb ha
  simpa only [Real.norm_eq_abs] using hh

def B2TemperatureLower (n : ℕ) (T₀ lamH : ℝ) : ℝ := T₀ + min 0 lamH * log n
def B2TemperatureUpper (n : ℕ) (T₀ lamH : ℝ) : ℝ := T₀ + max 0 lamH * log n

theorem B2_map_mem_temperature_interval (z : Fin n → ℝ) (T₀ lamH T : ℝ) :
    T_B2_map z T₀ lamH T ∈ Set.Icc (B2TemperatureLower n T₀ lamH)
      (B2TemperatureUpper n T₀ lamH) := by
  have h0 := entropy_nonneg (fun i => z i / T)
  have h1 := entropy_le_log_n (fun i => z i / T)
  unfold B2TemperatureLower B2TemperatureUpper T_B2_map T_B1
  by_cases h : 0 ≤ lamH
  · rw [min_eq_left h, max_eq_right h]
    exact ⟨by linarith [mul_nonneg h h0], by linarith [mul_le_mul_of_nonneg_left h1 h]⟩
  · have h' : lamH ≤ 0 := le_of_not_ge h
    rw [min_eq_right h', max_eq_left h']
    exact ⟨by linarith [mul_le_mul_of_nonpos_left h1 h'],
      by linarith [mul_nonpos_of_nonpos_of_nonneg h' h0]⟩

/-- A sign-independent sufficient criterion based on the positive invariant lower temperature. -/
theorem r64b_B2_fixed_point_of_logit_range_signed (z : Fin n → ℝ) (T₀ lamH lo hi : ℝ)
    (hL : 0 < B2TemperatureLower n T₀ lamH)
    (hlo : ∀ i, lo ≤ z i) (hhi : ∀ i, z i ≤ hi)
    (hsmall : |lamH| * (hi - lo)^2 < 4 * (B2TemperatureLower n T₀ lamH)^3) :
    ∃ T ∈ Set.Icc (B2TemperatureLower n T₀ lamH) (B2TemperatureUpper n T₀ lamH),
      0 < T ∧ T_B2_map z T₀ lamH T = T ∧ T_B2_converges z T₀ lamH T ∧
        ∀ U : ℝ, T_B2_map z T₀ lamH U = U → U = T := by
  let L := B2TemperatureLower n T₀ lamH
  let K := B2LipschitzBound L |lamH| lo hi
  have hK : K < 1 := (B2LipschitzBound_lt_one_iff L |lamH| lo hi hL).2 hsmall
  have hinit : L ≤ T₀ := by
    have hlog : 0 ≤ log (n : ℝ) := by
      apply Real.log_nonneg
      exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne n))
    unfold L B2TemperatureLower
    linarith [mul_nonpos_of_nonpos_of_nonneg (min_le_left 0 lamH) hlog]
  have hd (a b : ℝ) : T_B2_map z T₀ lamH a - T_B2_map z T₀ lamH b =
      lamH * entropy (softmax (fun i => z i / a)) -
      lamH * entropy (softmax (fun i => z i / b)) := by
    unfold T_B2_map T_B1
    ring
  obtain ⟨T, hLT, hfix, hconv⟩ :=
    r64b_B2_fixed_point_of_invariant_ray_local z T₀ lamH L hinit
      (fun T _ => (B2_map_mem_temperature_interval z T₀ lamH T).1)
      ⟨K, B2LipschitzBound_nonneg L |lamH| lo hi hL (abs_nonneg _), hK,
        fun a b ha hb => by
          rw [← hd]
          exact B2_lipschitz_of_lower_bound z T₀ lamH lo hi L hL hlo hhi a b ha hb⟩
  refine ⟨T, hfix ▸ B2_map_mem_temperature_interval z T₀ lamH T, hL.trans_le hLT,
    hfix, hconv, ?_⟩
  intro U hU
  have hLU : L ≤ U := hU ▸ (B2_map_mem_temperature_interval z T₀ lamH U).1
  have hc := B2_lipschitz_of_lower_bound z T₀ lamH lo hi L hL hlo hhi U T hLU hLT
  rw [hU, hfix] at hc
  by_contra hne
  have ht : K * |U - T| < 1 * |U - T| :=
    mul_lt_mul_of_pos_right hK (abs_pos.mpr (sub_ne_zero.mpr hne))
  exact (not_lt_of_ge hc) (by simpa only [K, one_mul] using ht)

end
end AuditoriaUsuario

namespace AuditoriaUsuario
noncomputable section
variable {n : ℕ} [NeZero n]

theorem B2_map_monotoneOn_Ici (z : Fin n → ℝ) (T₀ lamH : ℝ)
    (hT₀ : 0 < T₀) (hlam : 0 ≤ lamH) :
    MonotoneOn (T_B2_map z T₀ lamH) (Set.Ici T₀) := by
  have hd (T : ℝ) (hT : T ∈ Set.Ici T₀) :=
    hasDerivAt_B2_map z T₀ lamH T (hT₀.trans_le hT).ne'
  refine monotoneOn_of_deriv_nonneg (convex_Ici T₀)
    (fun T hT => (hd T hT).continuousAt.continuousWithinAt)
    (fun T hT => (hd T (interior_subset hT)).differentiableAt.differentiableWithinAt)
    (fun T hT => ?_)
  have hpos : 0 < T := hT₀.trans_le (interior_subset hT)
  rw [(hd T (interior_subset hT)).deriv]
  exact mul_nonneg hlam (div_nonneg (betaVariance_nonneg z _) (by positivity))

/-- For a nonnegative coefficient and the prescribed initial T₀, no contraction
assumption is needed for convergence to the least fixed point in the invariant interval. -/
theorem r64b_B2_converges_without_contraction (z : Fin n → ℝ) (T₀ lamH : ℝ)
    (hT₀ : 0 < T₀) (hlam : 0 ≤ lamH) :
    ∃ T ∈ Set.Icc T₀ (T₀ + lamH * log n), 0 < T ∧ T_B2_map z T₀ lamH T = T ∧
      T_B2_converges z T₀ lamH T ∧
      ∀ U ∈ Set.Icc T₀ (T₀ + lamH * log n), T_B2_map z T₀ lamH U = U → T ≤ U := by
  let x := T_B2_iter z T₀ lamH
  let T := ⨆ k, x k
  let f := T_B2_map z T₀ lamH
  have hx (k : ℕ) : x k ∈ Set.Icc T₀ (T₀ + lamH * log n) :=
    T_B2_iter_mem_Icc z T₀ lamH hlam k
  have hf := B2_map_monotoneOn_Ici z T₀ lamH hT₀ hlam
  have hx_mono : Monotone x := by
    apply monotone_nat_of_le_succ
    intro k
    induction k with
    | zero => exact (hx 1).1
    | succ k ih =>
      change f (x k) ≤ f (x (k + 1))
      exact hf (hx k).1 (hx (k + 1)).1 ih
  have hbdd : BddAbove (Set.range x) :=
    ⟨T₀ + lamH * log n, fun _ ⟨k, hk⟩ => hk ▸ (hx k).2⟩
  have hT0 : T₀ ≤ T := le_ciSup hbdd 0
  have hT_hi : T ≤ T₀ + lamH * log n := ciSup_le fun k => (hx k).2
  have hT : 0 < T := hT₀.trans_le hT0
  have hconv : Tendsto x atTop (nhds T) := tendsto_atTop_ciSup hx_mono hbdd
  have hit : Tendsto (fun k => f^[k] T₀) atTop (nhds T) := by
    simpa only [f, ← T_B2_iter_eq_iterate] using hconv
  have hfix : f T = T :=
    isFixedPt_of_tendsto_iterate hit (hasDerivAt_B2_map z T₀ lamH T hT.ne').continuousAt
  refine ⟨T, ⟨hT0, hT_hi⟩, hT, hfix, hconv, ?_⟩
  intro U hU hUfix
  apply ciSup_le
  intro k
  induction k with
  | zero => exact hU.1
  | succ k ih =>
    change f (x k) ≤ U
    exact (hf (hx k).1 hU.1 ih).trans_eq hUfix

end
end AuditoriaUsuario
