module

public import MathAudit.UniformStationary
public import Mathlib.Logic.Relation

/-! # Stationary masses for reversible weights with disconnected support -/

@[expose] public section
open Finset
namespace AuditoriaUsuario
noncomputable section

def maskedDegree {n : ℕ} (w : Fin n → Fin n → ℝ) (i : Fin n) := ∑ j, w i j

def maskedTransition {n : ℕ} (w : Fin n → Fin n → ℝ) (i j : Fin n) :=
  w i j / maskedDegree w i

def maskedStationary {n : ℕ} (w : Fin n → Fin n → ℝ) (μ : Fin n → ℝ) : Prop :=
  ∀ j, ∑ i, μ i * maskedTransition w i j = μ j

theorem weighted_harmonic_iff_edge_constant {n : ℕ}
    (w : Fin n → Fin n → ℝ) (u : Fin n → ℝ)
    (hS : ∀ i j, w i j = w j i) (hN : ∀ i j, 0 ≤ w i j) :
    (∀ i, ∑ j, w i j * u j = maskedDegree w i * u i) ↔
      ∀ i j, 0 < w i j → u i = u j := by
  constructor
  · intro hh
    let f := fun i j => w i j * (u i - u j) * u i
    have hf (i : Fin n) : ∑ j, f i j = 0 := by
      simp only [f, mul_sub]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hh i]
      simp [maskedDegree]
    have hswap : ∑ i, ∑ j, f j i = ∑ i, ∑ j, f i j := Finset.sum_comm
    have he : ∑ i, ∑ j, w i j * (u i - u j)^2 = 0 := by
      calc
        _ = ∑ i, ∑ j, (f i j + f j i) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          dsimp only [f]
          rw [← hS i j]
          ring
        _ = (∑ i, ∑ j, f i j)+(∑ i, ∑ j, f j i) := by
          simp_rw [Finset.sum_add_distrib]
        _ = 0 := by rw [hswap]; simp [hf]
    have hterm (i j : Fin n) : 0 ≤ w i j * (u i - u j)^2 :=
      mul_nonneg (hN i j) (sq_nonneg _)
    have hz i := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => Finset.sum_nonneg (fun j _ => hterm k j))).1 he i (mem_univ i)
    intro i j hpos
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hterm i k)).1
      (hz i) j (mem_univ j)
    have hsq := (mul_eq_zero.mp hzero).resolve_left hpos.ne'
    by_contra hne
    exact (ne_of_gt (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) hsq
  · intro hu i
    calc
      _ = ∑ j, w i j * u i := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : 0 < w i j
        · rw [← hu i j h]
        · have hz := le_antisymm (le_of_not_gt h) (hN i j)
          simp [hz]
      _ = _ := (Finset.sum_mul _ _ _).symm

theorem maskedStationary_iff_ratios_equal_on_edges {n : ℕ}
    (w : Fin n → Fin n → ℝ) (μ : Fin n → ℝ)
    (hS : ∀ i j, w i j = w j i) (hN : ∀ i j, 0 ≤ w i j)
    (hD : ∀ i, 0 < maskedDegree w i) :
    maskedStationary w μ ↔
      ∀ i j, 0 < w i j → μ i / maskedDegree w i = μ j / maskedDegree w j := by
  rw [← weighted_harmonic_iff_edge_constant w _ hS hN]
  unfold maskedStationary
  have he (j : Fin n) :
      (∑ i, μ i * maskedTransition w i j) = ∑ i, w j i * (μ i / maskedDegree w i) := by
    apply Finset.sum_congr rfl
    intro i _
    unfold maskedTransition
    rw [hS i j]
    ring
  simp_rw [he, mul_div_cancel₀ _ (hD _).ne']

theorem maskedStationary_ratio_eq_of_connected_path {n : ℕ}
    (w : Fin n → Fin n → ℝ) (μ : Fin n → ℝ)
    (hS : ∀ i j, w i j = w j i) (hN : ∀ i j, 0 ≤ w i j)
    (hD : ∀ i, 0 < maskedDegree w i) (hμ : maskedStationary w μ)
    {i j : Fin n} (hp : Relation.ReflTransGen (fun a b => 0 < w a b) i j) :
    μ i / maskedDegree w i = μ j / maskedDegree w j := by
  have he := (maskedStationary_iff_ratios_equal_on_edges w μ hS hN hD).1 hμ
  induction hp with
  | refl => rfl
  | tail _ h ih => exact ih.trans (he _ _ h)

theorem maskedUniformStationary_iff_degree_equal_on_edges {n : ℕ}
    (w : Fin n → Fin n → ℝ) (hS : ∀ i j, w i j = w j i)
    (hN : ∀ i j, 0 ≤ w i j) (hD : ∀ i, 0 < maskedDegree w i) :
    maskedStationary w (fun _ => 1) ↔
      ∀ i j, 0 < w i j → maskedDegree w i = maskedDegree w j := by
  rw [maskedStationary_iff_ratios_equal_on_edges w _ hS hN hD]
  simp only [one_div, inv_inj]

theorem maskedUniformStationary_iff_degree_equal_on_components {n : ℕ}
    (w : Fin n → Fin n → ℝ) (hS : ∀ i j, w i j = w j i)
    (hN : ∀ i j, 0 ≤ w i j) (hD : ∀ i, 0 < maskedDegree w i) :
    maskedStationary w (fun _ => 1) ↔
      ∀ i j, Relation.ReflTransGen (fun a b => 0 < w a b) i j →
        maskedDegree w i = maskedDegree w j := by
  constructor
  · intro hu i j hp
    have hh := maskedStationary_ratio_eq_of_connected_path w (fun _ => 1) hS hN hD hu hp
    simpa only [one_div, inv_inj] using hh
  · intro hc
    exact (maskedUniformStationary_iff_degree_equal_on_edges w hS hN hD).2
      (fun i j he => hc i j (Relation.ReflTransGen.single he))

theorem maskedUniformStationary_iff_transition_symmetric {n : ℕ}
    (w : Fin n → Fin n → ℝ) (hS : ∀ i j, w i j = w j i)
    (hN : ∀ i j, 0 ≤ w i j) (hD : ∀ i, 0 < maskedDegree w i) :
    maskedStationary w (fun _ => 1) ↔
      ∀ i j, maskedTransition w i j = maskedTransition w j i := by
  rw [maskedUniformStationary_iff_degree_equal_on_edges w hS hN hD]
  constructor
  · intro he i j
    unfold maskedTransition
    rw [← hS i j]
    by_cases hp : 0 < w i j
    · rw [he i j hp]
    · simp [le_antisymm (le_of_not_gt hp) (hN i j)]
  · intro hp i j hpos
    have hh := hp i j
    unfold maskedTransition at hh
    rw [← hS i j, div_eq_div_iff (hD i).ne' (hD j).ne'] at hh
    exact (mul_left_cancel₀ hpos.ne' hh).symm

end
end AuditoriaUsuario
