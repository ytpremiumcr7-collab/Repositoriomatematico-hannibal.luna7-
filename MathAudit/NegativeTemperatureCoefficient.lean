module

public import MathAudit.R64BQuantitative
public import Mathlib.Topology.Order.IntermediateValue

/-! # The negative entropy coefficient needs no contraction for a unique fixed point -/

@[expose] public section
open Finset Real
namespace AuditoriaUsuario
noncomputable section

variable {n : ℕ} [NeZero n]

theorem B2_map_antitoneOn_positive (z : Fin n → ℝ) (T₀ lamH : ℝ) (hlam : lamH ≤ 0) :
    AntitoneOn (T_B2_map z T₀ lamH) (Set.Ioi 0) := by
  have hd (T : ℝ) (hT : 0 < T) := hasDerivAt_B2_map z T₀ lamH T hT.ne'
  refine antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ))
    (fun T hT => (hd T hT).continuousAt.continuousWithinAt)
    (fun T hT => (hd T (interior_subset hT)).differentiableAt.differentiableWithinAt)
    (fun T hT => ?_)
  have hpos : 0 < T := interior_subset hT
  rw [(hd T hpos).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg hlam (div_nonneg (betaVariance_nonneg z _) (by positivity))

theorem r64b_B2_positive_fixed_exists_without_contraction
    (z : Fin n → ℝ) (T₀ lamH : ℝ) (hL : 0 < B2TemperatureLower n T₀ lamH) :
    ∃ T : ℝ, 0 < T ∧ T_B2_map z T₀ lamH T = T := by
  let L := B2TemperatureLower n T₀ lamH
  let U := B2TemperatureUpper n T₀ lamH
  let f := T_B2_map z T₀ lamH
  let g := fun t => t - f t
  have hf (t : ℝ) : f t ∈ Set.Icc L U := B2_map_mem_temperature_interval z T₀ lamH t
  have hlu : L ≤ U := (hf L).1.trans (hf L).2
  have hcont : ContinuousOn g (Set.Icc L U) := by
    intro t ht
    have htpos := hL.trans_le ht.1
    exact ((continuousAt_id.sub (hasDerivAt_B2_map z T₀ lamH t htpos.ne').continuousAt)).continuousWithinAt
  have hb : (0 : ℝ) ∈ Set.Icc (g L) (g U) :=
    ⟨sub_nonpos.mpr (hf L).1, sub_nonneg.mpr (hf U).2⟩
  obtain ⟨t, ht, hg⟩ := intermediate_value_Icc hlu hcont hb
  have htpos := hL.trans_le ht.1
  have htf : f t = t := (sub_eq_zero.mp hg).symm
  exact ⟨t, htpos, htf⟩

theorem r64b_B2_nonpos_unique_fixed_without_contraction
    (z : Fin n → ℝ) (T₀ lamH : ℝ) (hlam : lamH ≤ 0)
    (hL : 0 < B2TemperatureLower n T₀ lamH) :
    ∃! T : ℝ, 0 < T ∧ T_B2_map z T₀ lamH T = T := by
  obtain ⟨t, htpos, htf⟩ := r64b_B2_positive_fixed_exists_without_contraction z T₀ lamH hL
  let f := T_B2_map z T₀ lamH
  refine ⟨t, ⟨htpos, htf⟩, fun u hu => ?_⟩
  have hu' : f u = u := hu.2
  have ht' : f t = t := htf
  have ha := B2_map_antitoneOn_positive z T₀ lamH hlam
  rcases lt_trichotomy u t with hut | rfl | htu
  · have hh := ha hu.1 htpos hut.le
    change f t ≤ f u at hh
    rw [ht', hu'] at hh
    exact (not_lt_of_ge hh hut).elim
  · rfl
  · have hh := ha htpos hu.1 htu.le
    change f u ≤ f t at hh
    rw [ht', hu'] at hh
    exact (not_lt_of_ge hh htu).elim

/-- The residual bounds absolute error for the nonpositive coefficient. -/
theorem B2_nonpos_error_le_residual (z : Fin n → ℝ) (T₀ lamH T t : ℝ)
    (hlam : lamH ≤ 0) (hT : 0 < T) (ht : 0 < t)
    (hfix : T_B2_map z T₀ lamH T = T) :
    |t - T| ≤ |t - T_B2_map z T₀ lamH t| := by
  have h := B2_map_antitoneOn_positive z T₀ lamH hlam
  rcases le_total t T with le | le
  · have hf := h ht hT le
    rw [hfix] at hf
    rw [abs_of_nonpos (sub_nonpos.mpr le), abs_of_nonpos (sub_nonpos.mpr (le.trans hf))]
    linarith
  · have hf := h hT ht le
    rw [hfix] at hf
    rw [abs_of_nonneg (sub_nonneg.mpr le), abs_of_nonneg (sub_nonneg.mpr (hf.trans le))]
    linarith

end
end AuditoriaUsuario
