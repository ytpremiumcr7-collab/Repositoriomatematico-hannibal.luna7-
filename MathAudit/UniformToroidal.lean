module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

/-! # §1: azar uniforme en el toro discreto -/

@[expose] public section

namespace AuditoriaUsuario

/-- The count at zero is valid even for the empty modulus q = 0. -/
theorem card_min_le_all (q τ : ℕ) :
    ((Finset.range q).filter (fun a => min a (q - a) ≤ τ)).card = min q (2 * τ + 1) := by
  rcases lt_or_ge (2 * τ + 1) q with h | h
  · have hS : (Finset.range q).filter (fun a => min a (q - a) ≤ τ) =
          Finset.Ico 0 (τ + 1) ∪ Finset.Ico (q - τ) q := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hd : Disjoint (Finset.Ico 0 (τ + 1)) (Finset.Ico (q - τ) q) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_Ico] at ha hb
      omega
    rw [hS, Finset.card_union_of_disjoint hd, Nat.card_Ico, Nat.card_Ico]
    omega
  · have hS : (Finset.range q).filter (fun a => min a (q - a) ≤ τ) =
          Finset.range q := by
      apply Finset.filter_true_of_mem
      intro a ha
      simp only [Finset.mem_range] at ha
      omega
    rw [hS, Finset.card_range]
    omega

theorem card_min_le (q : ℕ) (_hq : 0 < q) (τ : ℕ) :
    ((Finset.range q).filter (fun a => min a (q - a) ≤ τ)).card = min q (2 * τ + 1) :=
  card_min_le_all q τ

/-- Cyclic distance on canonical residues. Subtraction in Fin is modular. -/
def toroidalDistance {q : ℕ} (a b : Fin q) : ℕ :=
  min (a - b).val (q - (a - b).val)

theorem fin_sub_val_as_int_mod {q : ℕ} (a b : Fin q) :
    ((a - b).val : ℤ) = ((a.val : ℤ) - (b.val : ℤ)) % (q : ℤ) := by
  rw [Fin.val_sub, Int.natCast_emod, Int.natCast_add, Int.natCast_sub b.isLt.le]
  have h : ((q : ℤ) - (b.val : ℤ)) + a.val = ((a.val : ℤ) - b.val) + q := by omega
  rw [h, Int.add_emod_right]

theorem card_toroidal_ball {q : ℕ} [NeZero q] (b : Fin q) (τ : ℕ) :
    ((Finset.univ : Finset (Fin q)).filter (fun a => toroidalDistance a b ≤ τ)).card =
      min q (2 * τ + 1) := by
  let e : Fin q ≃ Fin q :=
    { toFun := fun a => a - b
      invFun := fun a => a + b
      left_inv := fun a => sub_add_cancel a b
      right_inv := fun a => add_sub_cancel_right a b }
  calc
    _ = ((Finset.univ : Finset (Fin q)).filter
        (fun a => min a.val (q - a.val) ≤ τ)).card := by
      apply Finset.card_equiv e
      intro a
      simp [e, toroidalDistance]
    _ = ((Finset.range q).filter (fun a => min a (q - a) ≤ τ)).card := by
      apply Finset.card_bij (fun a _ => a.val)
      · intro a ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr a.isLt, (Finset.mem_filter.mp ha).2⟩
      · intro a _ b _ h
        exact Fin.ext h
      · intro a ha
        obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp ha
        exact ⟨⟨a, Finset.mem_range.mp h₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂⟩, rfl⟩
    _ = min q (2 * τ + 1) := card_min_le_all q τ

/-- Exact rational probability for a uniform draw on all q residues, with respect to b. -/
def uniformToroidalProb {q : ℕ} (b : Fin q) (τ : ℕ) : ℚ :=
  (((Finset.univ : Finset (Fin q)).filter (fun a => toroidalDistance a b ≤ τ)).card : ℚ) / (q : ℚ)

theorem p_uniforme {q : ℕ} [NeZero q] (b : Fin q) (τ : ℕ) :
    uniformToroidalProb b τ = (min q (2 * τ + 1) : ℕ) / (q : ℚ) := by
  unfold uniformToroidalProb
  rw [card_toroidal_ball]

theorem acc_q16 : uniformToroidalProb (0 : Fin 16) 4 = 9 / 16 := by
  rw [p_uniforme]
  norm_num

theorem acc_q17 : uniformToroidalProb (0 : Fin 17) 4 = 9 / 17 := by
  rw [p_uniforme]
  norm_num

theorem acc_q3329 : uniformToroidalProb (0 : Fin 3329) 832 = 1665 / 3329 := by
  rw [p_uniforme]
  norm_num

end AuditoriaUsuario
