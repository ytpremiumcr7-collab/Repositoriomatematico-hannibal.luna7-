module

public import MathAudit.LegoComposition

/-! # Strict masks and the difference between changing attention and changing an output -/

@[expose] public section
open Finset Real
namespace AuditoriaUsuario
noncomputable section

def strictSoftmax {n : ℕ} (S : Finset (Fin n)) (z : Fin n → ℝ) (j : Fin n) : ℝ :=
  if j ∈ S then exp (z j) / ∑ k ∈ S, exp (z k) else 0

theorem strictSoftmax_of_not_mem {n : ℕ} {S : Finset (Fin n)} (z : Fin n → ℝ)
    {j : Fin n} (hj : j ∉ S) : strictSoftmax S z j = 0 := by
  simp [strictSoftmax, hj]

theorem strictSoftmax_denom_pos {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    (z : Fin n → ℝ) : 0 < ∑ k ∈ S, exp (z k) :=
  Finset.sum_pos (fun _ _ => exp_pos _) hS

theorem strictSoftmax_sum {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty)
    (z : Fin n → ℝ) : ∑ j, strictSoftmax S z j = 1 := by
  simp only [strictSoftmax, ← Finset.sum_filter]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div]
  exact div_self (strictSoftmax_denom_pos hS z).ne'

theorem strictSoftmax_empty {n : ℕ} (z : Fin n → ℝ) :
    strictSoftmax ∅ z = fun _ => 0 := by
  funext j
  simp [strictSoftmax]

theorem strictSoftmax_odds_on {n : ℕ} {S : Finset (Fin n)}
    (z : Fin n → ℝ) {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) :
    strictSoftmax S z i / strictSoftmax S z j = exp (z i - z j) := by
  simp only [strictSoftmax, ite_eq_left hi, ite_eq_left hj, Real.exp_sub]
  have hD := (strictSoftmax_denom_pos ⟨i,hi⟩ z).ne'
  field_simp [hD]

theorem strictSoftmax_eq_of_shift_on {n : ℕ} (S : Finset (Fin n)) (z w : Fin n → ℝ)
    (c : ℝ) (hc : ∀ j ∈ S, w j = z j + c) :
    strictSoftmax S w = strictSoftmax S z := by
  have hD : (∑ j ∈ S, exp (w j)) = (∑ j ∈ S, exp (z j)) * exp c := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j hj => by rw [hc j hj, exp_add])
  funext j
  by_cases hj : j ∈ S
  · simp only [strictSoftmax, ite_eq_left hj, hc j hj, exp_add, hD]
    exact mul_div_mul_right _ _ (exp_ne_zero c)
  · simp [strictSoftmax, hj]

def strictPenalized {n : ℕ} (S : Finset (Fin n)) (z H : Fin n → ℝ)
    (lamH : ℝ) : Fin n → ℝ :=
  strictSoftmax S (fun j => z j - lamH * H j)

theorem strictPenalized_eq_iff {n : ℕ} (S : Finset (Fin n)) (z H : Fin n → ℝ) (lamH : ℝ) :
    strictPenalized S z H lamH = strictSoftmax S z ↔
      lamH = 0 ∨ ∀ j ∈ S, ∀ k ∈ S, H j = H k := by
  constructor
  · intro hp
    by_cases hl : lamH = 0
    · exact Or.inl hl
    · right
      intro j hj k hk
      have e := strictSoftmax_odds_on (fun i => z i - lamH * H i) hj hk
      change strictPenalized S z H lamH j / strictPenalized S z H lamH k = _ at e
      rw [hp, strictSoftmax_odds_on z hj hk] at e
      have he := Real.exp_injective e
      have hh : lamH * H j = lamH * H k := by linarith
      exact mul_left_cancel₀ hl hh
  · intro h
    rcases h with rfl | h
    · simp [strictPenalized]
    · by_cases hs : S.Nonempty
      · obtain ⟨k,hk⟩ := hs
        apply strictSoftmax_eq_of_shift_on _ _ _ (-(lamH * H k))
        intro j hj
        rw [h j hj k hk, sub_eq_add_neg]
      · have he := Finset.not_nonempty_iff_eq_empty.mp hs
        simp [strictPenalized, he, strictSoftmax_empty]

theorem strictPenalized_changes_iff {n : ℕ} (S : Finset (Fin n)) (z H : Fin n → ℝ) (lamH : ℝ) :
    strictPenalized S z H lamH ≠ strictSoftmax S z ↔
      lamH ≠ 0 ∧ ∃ j ∈ S, ∃ k ∈ S, H j ≠ H k := by
  rw [ne_eq, strictPenalized_eq_iff]
  push Not
  rfl

def strictPairChannels {n d : ℕ} (S : Finset (Fin n)) (a : Fin n → Fin d → ℝ) (j : Fin n) :
    Fin d → ℝ :=
  if j ∈ S then softmax (a j) else fun _ => 0

theorem strictPairChannels_valid_sum {n d : ℕ} [NeZero d] (S : Finset (Fin n))
    (a : Fin n → Fin d → ℝ) (j : Fin n) (hj : j ∈ S) :
    ∑ k, strictPairChannels S a j k = 1 := by
  simpa only [strictPairChannels, ite_eq_left hj] using softmax_sum (a j)

theorem strictPairChannels_invalid {n d : ℕ} (S : Finset (Fin n))
    (a : Fin n → Fin d → ℝ) (j : Fin n) (hj : j ∉ S) :
    strictPairChannels S a j = fun _ => 0 := by
  simp [strictPairChannels, hj]

def strictPairEntropy {n d : ℕ} (S : Finset (Fin n)) (a : Fin n → Fin d → ℝ) (j : Fin n) : ℝ :=
  entropy (strictPairChannels S a j)

theorem strictPairEntropy_invalid {n d : ℕ} (S : Finset (Fin n))
    (a : Fin n → Fin d → ℝ) (j : Fin n) (hj : j ∉ S) : strictPairEntropy S a j = 0 := by
  rw [strictPairEntropy, strictPairChannels_invalid S a j hj]
  simp [entropy]

theorem strictPair_changes_iff {n d : ℕ} (S : Finset (Fin n)) (z : Fin n → ℝ)
    (a : Fin n → Fin d → ℝ) (lamH : ℝ) :
    strictPenalized S z (strictPairEntropy S a) lamH ≠ strictSoftmax S z ↔
      lamH ≠ 0 ∧ ∃ j ∈ S, ∃ k ∈ S, strictPairEntropy S a j ≠ strictPairEntropy S a k :=
  strictPenalized_changes_iff _ _ _ _

def weightedValue {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (p : Fin n → ℝ) (V : Fin n → E) : E := ∑ j, p j • V j

theorem strict_output_empty {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (z H : Fin n → ℝ) (V : Fin n → E) (lamH : ℝ) :
    weightedValue (strictPenalized ∅ z H lamH) V = 0 := by
  simp [weightedValue, strictPenalized, strictSoftmax_empty]

theorem strict_output_changes_iff {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Finset (Fin n)) (z H : Fin n → ℝ) (V : Fin n → E) (lamH : ℝ) :
    weightedValue (strictPenalized S z H lamH) V ≠ weightedValue (strictSoftmax S z) V ↔
      (∑ j, (strictPenalized S z H lamH j - strictSoftmax S z j) • V j) ≠ 0 := by
  simp only [sub_smul, Finset.sum_sub_distrib, sub_ne_zero]
  rfl

/-- Affine injectivity of the value vectors on the allowed keys suffices. -/
theorem strict_output_changes_of_affine_injective {n : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] (S : Finset (Fin n)) (hS : S.Nonempty)
    (z H : Fin n → ℝ) (V : Fin n → E) (lamH : ℝ)
    (hV : ∀ d : Fin n → ℝ, (∀ j ∉ S, d j = 0) → (∑ j, d j) = 0 →
      weightedValue d V = 0 → d = 0)
    (hP : strictPenalized S z H lamH ≠ strictSoftmax S z) :
    weightedValue (strictPenalized S z H lamH) V ≠ weightedValue (strictSoftmax S z) V := by
  rw [strict_output_changes_iff]
  intro he
  let p := strictPenalized S z H lamH
  let q := strictSoftmax S z
  have hq (j : Fin n) (hj : j ∉ S) : p j - q j = 0 := by
    simp [p, q, strictPenalized, strictSoftmax_of_not_mem _ hj]
  have hs : (∑ j, (p j - q j)) = 0 := by
    rw [Finset.sum_sub_distrib]
    change (∑ j, strictSoftmax S (fun j => z j - lamH * H j) j) -
      (∑ j, strictSoftmax S z j) = 0
    rw [strictSoftmax_sum S hS, strictSoftmax_sum S hS, sub_self]
  have hh := hV (fun j => p j - q j) hq hs he
  apply hP
  funext j
  exact sub_eq_zero.mp (congrFun hh j)

theorem strict_output_changes_empty_iff_false {n : ℕ} (z H : Fin n → ℝ)
    (V : Fin n → ℝ) (lamH : ℝ) :
    ¬ weightedValue (strictPenalized ∅ z H lamH) V ≠ weightedValue (strictSoftmax ∅ z) V := by
  rw [strict_output_empty]
  simp [weightedValue, strictSoftmax_empty]

end
end AuditoriaUsuario
