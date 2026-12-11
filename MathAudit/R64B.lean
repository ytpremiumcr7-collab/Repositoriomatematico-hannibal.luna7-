module

public import MathAudit.R64C
public import Mathlib.Topology.MetricSpace.Contracting

/-! # R6.4-B: adaptive temperature and the fixed-point iteration

This module separates pointwise statements about attention from convergence.
The original contraction-only convergence claim is refuted at the end.
-/

@[expose] public section

open Finset Real Filter
open scoped Topology NNReal

namespace AuditoriaUsuario
noncomputable section
variable {n : ℕ} [NeZero n]

lemma entropy_nonneg (z : Fin n → ℝ) : 0 ≤ entropy (softmax z) :=
  entropy_softmax_nonneg z

lemma entropy_pos_of_n_ge_2 (z : Fin n → ℝ) (hn : 1 < n) :
    0 < entropy (softmax z) :=
  entropy_softmax_pos z hn

def T_B1 (z : Fin n → ℝ) (T₀ lamH : ℝ) : ℝ :=
  T₀ + lamH * entropy (softmax z)

def P_B1 (z : Fin n → ℝ) (T₀ lamH : ℝ) : Fin n → ℝ :=
  softmax (fun i => z i / T_B1 z T₀ lamH)

lemma T_B1_pos (z : Fin n → ℝ) (T₀ lamH : ℝ) (hT₀ : 0 < T₀) (hlam : 0 ≤ lamH) :
    0 < T_B1 z T₀ lamH :=
  add_pos_of_pos_of_nonneg hT₀ (mul_nonneg hlam (entropy_nonneg z))

theorem r64b_B1_T_differs (z : Fin n → ℝ) (T₀ lamH : ℝ)
    (hlam : lamH ≠ 0) (hn : 1 < n) : T_B1 z T₀ lamH ≠ T₀ := by
  intro h
  have hmul : lamH * entropy (softmax z) = 0 := by
    unfold T_B1 at h
    linarith
  exact (mul_ne_zero hlam (ne_of_gt (entropy_pos_of_n_ge_2 z hn))) hmul

lemma softmax_eq_implies_diff_eq (x y : Fin n → ℝ)
    (h : softmax x = softmax y) (i j : Fin n) :
    x i - x j = y i - y j := by
  obtain ⟨c, hc⟩ := (softmax_eq_iff_exists_shift x y).mp h
  rw [hc i, hc j]
  ring

lemma softmax_eq_iff_sub_const (x y : Fin n → ℝ) :
    softmax x = softmax y ↔ ∃ c : ℝ, ∀ i, x i - y i = c := by
  rw [softmax_eq_iff_exists_shift]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨-c, fun i => by linarith [hc i]⟩
  · rintro ⟨c, hc⟩
    exact ⟨-c, fun i => by linarith [hc i]⟩

lemma softmax_temp_differs (z : Fin n → ℝ) (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (h_nonconst : ∃ i j, z i ≠ z j) :
    softmax (fun i => z i / a) ≠ softmax (fun i => z i / b) := by
  intro h
  obtain ⟨i, j, hij⟩ := h_nonconst
  have hdiff : z i / a - z j / a = z i / b - z j / b :=
    softmax_eq_implies_diff_eq _ _ h i j
  rw [← sub_div, ← sub_div, div_eq_div_iff ha hb] at hdiff
  exact hab ((mul_left_cancel₀ (sub_ne_zero.mpr hij) hdiff).symm)

theorem r64b_B1_attention_differs (z : Fin n → ℝ) (T₀ lamH : ℝ)
    (hT₀ : 0 < T₀) (hlam : 0 < lamH) (h_nonconst : ∃ i j, z i ≠ z j) (hn : 1 < n) :
    P_B1 z T₀ lamH ≠ softmax (fun i => z i / T₀) :=
  softmax_temp_differs z _ _ (ne_of_gt (T_B1_pos z T₀ lamH hT₀ hlam.le)) (ne_of_gt hT₀)
    (r64b_B1_T_differs z T₀ lamH (ne_of_gt hlam) hn) h_nonconst

/-! ### B2: iterates and convergence on an invariant closed half-line -/

def T_B2_map (z : Fin n → ℝ) (T₀ lamH T : ℝ) : ℝ :=
  T_B1 (fun i => z i / T) T₀ lamH

def T_B2_iter (z : Fin n → ℝ) (T₀ lamH : ℝ) : ℕ → ℝ
  | 0 => T₀
  | k + 1 => T_B2_map z T₀ lamH (T_B2_iter z T₀ lamH k)

def T_B2_converges (z : Fin n → ℝ) (T₀ lamH T : ℝ) : Prop :=
  Tendsto (T_B2_iter z T₀ lamH) atTop (nhds T)

def P_B2 (z : Fin n → ℝ) (T : ℝ) : Fin n → ℝ :=
  softmax (fun i => z i / T)

theorem r64b_B2_attention_differs (z : Fin n → ℝ) (T₀ T : ℝ) (hT₀ : T₀ ≠ 0)
    (hT : T ≠ 0) (hT_ne : T ≠ T₀) (h_nonconst : ∃ i j, z i ≠ z j) :
    P_B2 z T ≠ softmax (fun i => z i / T₀) :=
  softmax_temp_differs z T T₀ hT hT₀ hT_ne h_nonconst

/-- The scalar Lipschitz bound from the original statement. -/
def B2ContractOnPositive (z : Fin n → ℝ) (lamH : ℝ) : Prop :=
  ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ a b : ℝ, 0 < a → 0 < b →
    |lamH * entropy (softmax (fun i => z i / a)) -
     lamH * entropy (softmax (fun i => z i / b))| ≤ k * |a - b|

omit [NeZero n] in
theorem T_B2_iter_eq_iterate (z : Fin n → ℝ) (T₀ lamH : ℝ) (k : ℕ) :
    T_B2_iter z T₀ lamH k = (T_B2_map z T₀ lamH)^[k] T₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [T_B2_iter, Function.iterate_succ_apply', ih]

def B2ContractOnRay (z : Fin n → ℝ) (lamH lo : ℝ) : Prop :=
  ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ a b : ℝ, lo ≤ a → lo ≤ b →
    |lamH * entropy (softmax (fun i => z i / a)) -
     lamH * entropy (softmax (fun i => z i / b))| ≤ k * |a - b|

omit [NeZero n] in
/-- Banach on a complete invariant closed ray. When its lower endpoint is positive,
all iterates and the limit are positive. -/
theorem r64b_B2_fixed_point_of_invariant_ray_local
    (z : Fin n → ℝ) (T₀ lamH lo : ℝ) (hinit : lo ≤ T₀)
    (hinv : ∀ T ≥ lo, lo ≤ T_B2_map z T₀ lamH T)
    (hcontract : B2ContractOnRay z lamH lo) :
    ∃ T : ℝ, lo ≤ T ∧ T_B2_map z T₀ lamH T = T ∧ T_B2_converges z T₀ lamH T := by
  obtain ⟨k, hk₀, hk₁, hk⟩ := hcontract
  let K : ℝ≥0 := ⟨k, hk₀⟩
  let f := T_B2_map z T₀ lamH
  have hmap : Set.MapsTo f (Set.Ici lo) (Set.Ici lo) := fun _ hx => hinv _ hx
  have hc : ContractingWith K (hmap.restrict f (Set.Ici lo) (Set.Ici lo)) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul (fun a b => ?_)⟩
    · exact_mod_cast hk₁
    · change dist (f (a : ℝ)) (f (b : ℝ)) ≤ k * dist (a : ℝ) (b : ℝ)
      rw [Real.dist_eq, Real.dist_eq]
      have hd : f (a : ℝ) - f (b : ℝ) =
          lamH * entropy (softmax (fun i => z i / (a : ℝ))) -
          lamH * entropy (softmax (fun i => z i / (b : ℝ))) := by
        unfold f T_B2_map T_B1
        ring
      rw [hd]
      exact hk _ _ a.property b.property
  have hcomplete : IsComplete (Set.Ici lo) := isClosed_Ici.isComplete
  obtain ⟨T, hT, hfix, hlim, _⟩ :=
    hc.exists_fixedPoint' hcomplete hmap (x := T₀) hinit (edist_ne_top _ _)
  refine ⟨T, hT, hfix, ?_⟩
  unfold T_B2_converges
  rw [show T_B2_iter z T₀ lamH = fun k => f^[k] T₀ from
    funext (T_B2_iter_eq_iterate z T₀ lamH)]
  exact hlim

omit [NeZero n] in
/-- Restrict the original bound on positive temperatures to the invariant ray. -/
theorem r64b_B2_fixed_point_of_invariant_ray
    (z : Fin n → ℝ) (T₀ lamH lo : ℝ) (hlo : 0 < lo) (hinit : lo ≤ T₀)
    (hinv : ∀ T ≥ lo, lo ≤ T_B2_map z T₀ lamH T)
    (hcontract : B2ContractOnPositive z lamH) :
    ∃ T : ℝ, lo ≤ T ∧ T_B2_map z T₀ lamH T = T ∧ T_B2_converges z T₀ lamH T := by
  obtain ⟨k, hk₀, hk₁, hk⟩ := hcontract
  exact r64b_B2_fixed_point_of_invariant_ray_local z T₀ lamH lo hinit hinv
    ⟨k, hk₀, hk₁, fun a b ha hb => hk a b (hlo.trans_le ha) (hlo.trans_le hb)⟩

theorem r64b_B2_fixed_point_exists (z : Fin n → ℝ) (T₀ lamH : ℝ)
    (hT₀ : 0 < T₀) (hlam : 0 ≤ lamH) (hcontract : B2ContractOnPositive z lamH) :
    ∃ T : ℝ, T₀ ≤ T ∧ T_B2_map z T₀ lamH T = T ∧ T_B2_converges z T₀ lamH T := by
  refine r64b_B2_fixed_point_of_invariant_ray z T₀ lamH T₀ hT₀ le_rfl ?_ hcontract
  intro T _
  unfold T_B2_map T_B1
  linarith [mul_nonneg hlam (entropy_nonneg (fun i => z i / T))]

omit [NeZero n] in
theorem r64b_B2_positive_fixed_point_unique (z : Fin n → ℝ) (T₀ lamH a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hfa : T_B2_map z T₀ lamH a = a)
    (hfb : T_B2_map z T₀ lamH b = b) (hcontract : B2ContractOnPositive z lamH) : a = b := by
  obtain ⟨k, _, hk, hbound⟩ := hcontract
  have hdiff : T_B2_map z T₀ lamH a - T_B2_map z T₀ lamH b =
      lamH * entropy (softmax (fun i => z i / a)) -
      lamH * entropy (softmax (fun i => z i / b)) := by
    unfold T_B2_map T_B1
    ring
  have ht := hbound a b ha hb
  rw [← hdiff, hfa, hfb] at ht
  by_contra hab
  exact (not_lt_of_ge ht) (by simpa using mul_lt_mul_of_pos_right hk (abs_pos.mpr (sub_ne_zero.mpr hab)))

/-! ### Counterexample to the original statement with arbitrary nonzero coefficient -/

private lemma b2_counter_map (T : ℝ) :
    T_B2_map (fun _ : Fin 2 => (0 : ℝ)) 1 (-(2 : ℝ) / log 2) T = -1 := by
  have hlog : log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  unfold T_B2_map T_B1
  simp only [zero_div]
  rw [entropy_softmax_fin_two_uniform]
  field_simp
  ring

theorem r64b_B2_contraction_without_positive_invariance_counterexample :
    ∃ (z : Fin 2 → ℝ) (T₀ lamH : ℝ),
      0 < T₀ ∧ lamH ≠ 0 ∧ B2ContractOnPositive z lamH ∧
      ¬ ∃ T : ℝ, 0 < T ∧ T_B2_converges z T₀ lamH T := by
  let z : Fin 2 → ℝ := fun _ => 0
  let lamH : ℝ := -(2 : ℝ) / log 2
  have hlog : log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hlam : lamH ≠ 0 := div_ne_zero (by norm_num) hlog
  have hmap (T : ℝ) : T_B2_map z 1 lamH T = -1 := b2_counter_map T
  refine ⟨z, 1, lamH, by norm_num, hlam, ?_, ?_⟩
  · refine ⟨0, le_rfl, by norm_num, fun a b _ _ => ?_⟩
    simp [z]
  · rintro ⟨T, hT, hlim⟩
    have he : (fun k => T_B2_iter z 1 lamH k) =ᶠ[atTop] (fun _ : ℕ => (-1 : ℝ)) := by
      refine eventually_atTop.2 ⟨1, fun k hk => ?_⟩
      cases k with
      | zero => omega
      | succ k =>
        change T_B2_iter z 1 lamH (k + 1) = -1
        exact hmap (T_B2_iter z 1 lamH k)
    have hlim' : Tendsto (T_B2_iter z 1 lamH) atTop (nhds (-1 : ℝ)) :=
      (tendsto_congr' he).2 tendsto_const_nhds
    have heq : T = -1 := tendsto_nhds_unique hlim hlim'
    linarith

end
end AuditoriaUsuario

namespace AuditoriaUsuario
noncomputable section
variable {n : ℕ} [NeZero n]

/-- A negative coefficient also works when a strictly positive lower bound is available. -/
theorem r64b_B2_fixed_point_of_nonpositive_coeff
    (z : Fin n → ℝ) (T₀ lamH : ℝ) (hn : 1 < n) (hlam : lamH ≤ 0)
    (hlo : 0 < T₀ + lamH * log n) (hcontract : B2ContractOnPositive z lamH) :
    ∃ T : ℝ, T₀ + lamH * log n ≤ T ∧ T_B2_map z T₀ lamH T = T ∧
      T_B2_converges z T₀ lamH T := by
  have hlog : 0 ≤ log (n : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast hn.le
  refine r64b_B2_fixed_point_of_invariant_ray z T₀ lamH _ hlo ?_ ?_ hcontract
  · linarith [mul_nonpos_of_nonpos_of_nonneg hlam hlog]
  · intro T _
    unfold T_B2_map T_B1
    linarith [mul_le_mul_of_nonpos_left (entropy_softmax_le_log (fun i => z i / T) hn) hlam]

theorem r64b_B2_fixed_point_differs_from_T₀ (z : Fin n → ℝ) (T₀ lamH T : ℝ)
    (hn : 1 < n) (hlam : lamH ≠ 0) (hfix : T_B2_map z T₀ lamH T = T) : T ≠ T₀ := by
  have hh := r64b_B1_T_differs (fun i => z i / T) T₀ lamH hlam hn
  exact fun he => hh (hfix.trans he)

theorem r64b_B2_convergence_with_attention_difference (z : Fin n → ℝ) (T₀ lamH : ℝ)
    (hn : 1 < n) (hT₀ : 0 < T₀) (hlam : 0 < lamH)
    (h_nonconst : ∃ i j, z i ≠ z j) (hcontract : B2ContractOnPositive z lamH) :
    ∃ T : ℝ, T₀ < T ∧ T_B2_map z T₀ lamH T = T ∧ T_B2_converges z T₀ lamH T ∧
      P_B2 z T ≠ softmax (fun i => z i / T₀) := by
  obtain ⟨T, hle, hfix, hconv⟩ := r64b_B2_fixed_point_exists z T₀ lamH hT₀ hlam.le hcontract
  have hne := r64b_B2_fixed_point_differs_from_T₀ z T₀ lamH T hn hlam.ne' hfix
  have hlt : T₀ < T := lt_of_le_of_ne hle hne.symm
  exact ⟨T, hlt, hfix, hconv,
    r64b_B2_attention_differs z T₀ T hT₀.ne' (ne_of_gt (hT₀.trans hlt)) hne h_nonconst⟩

end
end AuditoriaUsuario

namespace AuditoriaUsuario
noncomputable section
variable {n : ℕ} [NeZero n]

theorem r64b_B2_fixed_point_exists_local (z : Fin n → ℝ) (T₀ lamH : ℝ)
    (hlam : 0 ≤ lamH) (hcontract : B2ContractOnRay z lamH T₀) :
    ∃ T : ℝ, T₀ ≤ T ∧ T_B2_map z T₀ lamH T = T ∧ T_B2_converges z T₀ lamH T := by
  refine r64b_B2_fixed_point_of_invariant_ray_local z T₀ lamH T₀ le_rfl ?_ hcontract
  intro T _
  unfold T_B2_map T_B1
  linarith [mul_nonneg hlam (entropy_nonneg (fun i => z i / T))]

theorem r64b_B2_unique_positive_fixed_point (z : Fin n → ℝ) (T₀ lamH : ℝ)
    (hT₀ : 0 < T₀) (hlam : 0 ≤ lamH) (hcontract : B2ContractOnPositive z lamH) :
    ∃! T : ℝ, 0 < T ∧ T_B2_map z T₀ lamH T = T := by
  obtain ⟨T, hle, hfix, _⟩ := r64b_B2_fixed_point_exists z T₀ lamH hT₀ hlam hcontract
  have hT : 0 < T := hT₀.trans_le hle
  exact ⟨T, ⟨hT, hfix⟩,
    fun S hS => r64b_B2_positive_fixed_point_unique z T₀ lamH S T hS.1 hT hS.2 hfix hcontract⟩

theorem r64b_B2_fixed_point_upper_bound (z : Fin n → ℝ) (T₀ lamH T : ℝ)
    (hn : 1 < n) (hlam : 0 ≤ lamH) (hfix : T_B2_map z T₀ lamH T = T) :
    T ≤ T₀ + lamH * log n := by
  rw [← hfix]
  unfold T_B2_map T_B1
  linarith [mul_le_mul_of_nonneg_left (entropy_softmax_le_log (fun i => z i / T) hn) hlam]

end
end AuditoriaUsuario

/-! ### B2 on the sharp closed interval -/

namespace AuditoriaUsuario
noncomputable section
variable {n : ℕ} [NeZero n]

/-- The terms in the relative-entropy sum need not be individually nonnegative. -/
theorem entropy_relative_summand_can_be_negative :
    softmax binaryLogits 0 * log ((2 : ℝ) * softmax binaryLogits 0) < 0 := by
  rw [binary_softmax_zero]
  exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))

/-- The entropy bound for every nonempty dimension, including one logit.
The individual lower bounds are pᵢ - 1/n, whose sum is zero. -/
lemma entropy_le_log_n (z : Fin n → ℝ) : entropy (softmax z) ≤ log n := by
  let p := softmax z
  have hp (i : Fin n) : 0 < p i := softmax_pos z i
  have hsum : ∑ i, p i = 1 := softmax_sum z
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne n))
  have hterm (i : Fin n) : p i - 1 / (n : ℝ) ≤ p i * log (n * p i) := by
    calc
      p i - 1 / (n : ℝ) = p i * (1 - 1 / (n * p i)) := by
        field_simp [hn.ne', (hp i).ne']
      _ ≤ p i * log (n * p i) :=
        mul_le_mul_of_nonneg_left (log_ge_one_sub_inv _ (mul_pos hn (hp i))) (hp i).le
  have hzero : ∑ i, (p i - 1 / (n : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul]
    field_simp [hn.ne']
    norm_num
  have hs := Finset.sum_le_sum (fun i _ => hterm i) (s := (Finset.univ : Finset (Fin n)))
  rw [hzero, ← log_n_sub_entropy_eq_sum p hp hsum] at hs
  exact sub_nonneg.mp hs

/-- The update lands in the interval; it does not need an interval input for this bound. -/
lemma f_B2_mem_Icc (z : Fin n → ℝ) (T₀ lamH T : ℝ) (hlam : 0 ≤ lamH) :
    T_B2_map z T₀ lamH T ∈ Set.Icc T₀ (T₀ + lamH * log n) := by
  unfold T_B2_map T_B1
  constructor
  · change T₀ ≤ T₀ + lamH * entropy (softmax (fun i => z i / T))
    linarith [mul_nonneg hlam (entropy_nonneg (fun i => z i / T))]
  · change T₀ + lamH * entropy (softmax (fun i => z i / T)) ≤ _
    linarith [mul_le_mul_of_nonneg_left (entropy_le_log_n (fun i => z i / T)) hlam]

lemma f_B2_maps_to_Icc (z : Fin n → ℝ) (T₀ lamH : ℝ) (hlam : 0 ≤ lamH) :
    Set.MapsTo (T_B2_map z T₀ lamH)
      (Set.Icc T₀ (T₀ + lamH * log n)) (Set.Icc T₀ (T₀ + lamH * log n)) :=
  fun T _ => f_B2_mem_Icc z T₀ lamH T hlam

lemma B2_interval_initial_mem (T₀ lamH : ℝ) (hlam : 0 ≤ lamH) :
    T₀ ∈ Set.Icc T₀ (T₀ + lamH * log n) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne n))
  exact ⟨le_rfl, by linarith [mul_nonneg hlam (Real.log_nonneg hn)]⟩

lemma T_B2_iter_mem_Icc (z : Fin n → ℝ) (T₀ lamH : ℝ) (hlam : 0 ≤ lamH) (k : ℕ) :
    T_B2_iter z T₀ lamH k ∈ Set.Icc T₀ (T₀ + lamH * log n) := by
  cases k with
  | zero => exact B2_interval_initial_mem (n := n) T₀ lamH hlam
  | succ k => exact f_B2_mem_Icc z T₀ lamH (T_B2_iter z T₀ lamH k) hlam

/-- Banach on the sharp interval needs a contractive bound only on that interval. -/
theorem r64b_B2_fixed_point_exists_Icc_local
    (z : Fin n → ℝ) (T₀ lamH : ℝ) (hT₀ : 0 < T₀) (hlam : 0 ≤ lamH)
    (hcontract : ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ a b : ℝ,
      a ∈ Set.Icc T₀ (T₀ + lamH * log n) → b ∈ Set.Icc T₀ (T₀ + lamH * log n) →
      |T_B2_map z T₀ lamH a - T_B2_map z T₀ lamH b| ≤ k * |a - b|) :
    ∃ T ∈ Set.Icc T₀ (T₀ + lamH * log n), 0 < T ∧ T_B2_map z T₀ lamH T = T ∧
      T_B2_converges z T₀ lamH T ∧
      ∀ U ∈ Set.Icc T₀ (T₀ + lamH * log n), T_B2_map z T₀ lamH U = U → U = T := by
  obtain ⟨k, hk₀, hk₁, hk⟩ := hcontract
  let I : Set ℝ := Set.Icc T₀ (T₀ + lamH * log n)
  let f := T_B2_map z T₀ lamH
  let K : ℝ≥0 := ⟨k, hk₀⟩
  have hmap : Set.MapsTo f I I := f_B2_maps_to_Icc z T₀ lamH hlam
  have hc : ContractingWith K (hmap.restrict f I I) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul (fun a b => ?_)⟩
    · exact_mod_cast hk₁
    · change dist (f (a : ℝ)) (f (b : ℝ)) ≤ k * dist (a : ℝ) (b : ℝ)
      simp only [Real.dist_eq]
      exact hk _ _ a.property b.property
  have hcomplete : IsComplete I := isClosed_Icc.isComplete
  have hinit : T₀ ∈ I := B2_interval_initial_mem (n := n) T₀ lamH hlam
  obtain ⟨T, hT, hfix, hlim, _⟩ :=
    hc.exists_fixedPoint' hcomplete hmap (x := T₀) hinit (edist_ne_top _ _)
  refine ⟨T, hT, hT₀.trans_le hT.1, hfix, ?_, ?_⟩
  · unfold T_B2_converges
    rw [show T_B2_iter z T₀ lamH = fun k => f^[k] T₀ from
      funext (T_B2_iter_eq_iterate z T₀ lamH)]
    exact hlim
  · intro U hU hUfix
    let u : I := ⟨U, hU⟩
    let t : I := ⟨T, hT⟩
    have hu : Function.IsFixedPt (hmap.restrict f I I) u := Subtype.ext hUfix
    have ht : Function.IsFixedPt (hmap.restrict f I I) t := Subtype.ext hfix
    exact congrArg Subtype.val (hc.fixedPoint_unique' hu ht)

/-- The global positive-temperature bound proposed by the author implies the local one. -/
theorem r64b_B2_fixed_point_exists_Icc
    (z : Fin n → ℝ) (T₀ lamH : ℝ) (hT₀ : 0 < T₀) (hlam : 0 ≤ lamH)
    (hcontract : B2ContractOnPositive z lamH) :
    ∃ T ∈ Set.Icc T₀ (T₀ + lamH * log n), 0 < T ∧ T_B2_map z T₀ lamH T = T ∧
      T_B2_converges z T₀ lamH T ∧
      ∀ U ∈ Set.Icc T₀ (T₀ + lamH * log n), T_B2_map z T₀ lamH U = U → U = T := by
  obtain ⟨k, hk₀, hk₁, hk⟩ := hcontract
  refine r64b_B2_fixed_point_exists_Icc_local z T₀ lamH hT₀ hlam
    ⟨k, hk₀, hk₁, fun a b ha hb => ?_⟩
  have hd : T_B2_map z T₀ lamH a - T_B2_map z T₀ lamH b =
      lamH * entropy (softmax (fun i => z i / a)) -
      lamH * entropy (softmax (fun i => z i / b)) := by
    unfold T_B2_map T_B1
    ring
  rw [hd]
  exact hk a b (hT₀.trans_le ha.1) (hT₀.trans_le hb.1)

end
end AuditoriaUsuario
