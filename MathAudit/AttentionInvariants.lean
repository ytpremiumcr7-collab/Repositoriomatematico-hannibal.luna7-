module

public import MathAudit.R64B
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Piezas de atención: reindexación, términos por fila y softmax estable -/

@[expose] public section

open Finset Real

namespace AuditoriaUsuario
noncomputable section

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- Reindexing candidates and scores together just reindexes the probabilities. -/
theorem softmax_reindex (e : Fin n ≃ Fin n) (z : Fin n → ℝ) :
    softmax (fun j => z (e j)) = fun j => softmax z (e j) := by
  funext j
  unfold softmax
  change exp (z (e j)) / (∑ k : Fin n, (fun j => exp (z j)) (e k)) =
    exp (z (e j)) / ∑ k : Fin n, exp (z k)
  have hs := e.sum_comp (fun k => exp (z k))
  rw [hs]

omit [NeZero n] in
theorem rowSoftmax_reindex {m : ℕ} (r : Fin m ≃ Fin m) (c : Fin n ≃ Fin n)
    (scores : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin n) :
    softmax (fun k => scores (r i) (c k)) j = softmax (scores (r i)) (c j) :=
  congrFun (softmax_reindex c (scores (r i))) j

omit [NeZero n] in
theorem rankOne_penalty_rank_le_one {m : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    (Matrix.vecMulVec a b).rank ≤ 1 :=
  Matrix.rank_vecMulVec_le a b

/-- A rank-one penalty cancels in a given row precisely when the row coefficient is
zero or the entire key-side vector is constant. -/
theorem softmax_rankOne_penalty_eq_iff (z b : Fin n → ℝ) (a : ℝ) :
    softmax (fun j => z j - a * b j) = softmax z ↔ a = 0 ∨ ∀ j k, b j = b k := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      obtain ⟨c, hc⟩ := (softmax_eq_iff_sub_const (fun j => z j - a * b j) z).1 h
      intro j k
      have he : a * b j = a * b k := by
        linarith only [hc j, hc k]
      exact mul_left_cancel₀ ha he
  · rintro (rfl | hb)
    · simp
    · let j₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
      have hz : (fun j => z j - a * b j) = fun j => z j + (-(a * b j₀)) := by
        funext j
        rw [hb j j₀, sub_eq_add_neg]
      rw [hz, softmax_add_const]

theorem all_rowsSoftmax_rankOne_penalty_eq_iff {m : ℕ}
    (z : Fin m → Fin n → ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ) :
    (∀ i, softmax (fun j => z i j - a i * b j) = softmax (z i)) ↔
      (∀ i, a i = 0) ∨ ∀ j k, b j = b k := by
  constructor
  · intro h
    by_cases hb : ∀ j k, b j = b k
    · exact Or.inr hb
    · exact Or.inl (fun i => ((softmax_rankOne_penalty_eq_iff (z i) b (a i)).1 (h i)).resolve_right hb)
  · intro h i
    rcases h with ha | hb
    · exact (softmax_rankOne_penalty_eq_iff (z i) b (a i)).2 (Or.inl (ha i))
    · exact (softmax_rankOne_penalty_eq_iff (z i) b (a i)).2 (Or.inr hb)

omit [NeZero n] in
theorem softmax_sub_constant (z : Fin n → ℝ) (c : ℝ) :
    softmax (fun j => z j - c) = softmax z := by
  simpa only [sub_eq_add_neg] using softmax_add_const z (-c)

theorem exists_logit_max (z : Fin n → ℝ) : ∃ i : Fin n, ∀ j, z j ≤ z i := by
  have hs : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ z hs
  exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩

omit [NeZero n] in
/-- In exact real arithmetic, centering at a maximum puts every exponential in (0,1]. -/
theorem stabilized_exp_bounds (z : Fin n → ℝ) (iMax : Fin n)
    (hmax : ∀ j, z j ≤ z iMax) (i : Fin n) :
    0 < exp (z i - z iMax) ∧ exp (z i - z iMax) ≤ 1 :=
  ⟨exp_pos _, Real.exp_le_one_iff.2 (sub_nonpos.mpr (hmax i))⟩

omit [NeZero n] in
/-- The shifted denominator lies in [1,n]: at least one term is exactly one. -/
theorem stabilized_denom_bounds (z : Fin n → ℝ) (iMax : Fin n)
    (hmax : ∀ j, z j ≤ z iMax) :
    1 ≤ ∑ j, exp (z j - z iMax) ∧ (∑ j, exp (z j - z iMax)) ≤ (n : ℝ) := by
  constructor
  · calc
      1 = exp (z iMax - z iMax) := by simp
      _ ≤ ∑ j, exp (z j - z iMax) :=
        Finset.single_le_sum (f := fun j : Fin n => exp (z j - z iMax))
          (fun j _ => (exp_pos (z j - z iMax)).le) (Finset.mem_univ iMax)
  · calc
      _ ≤ ∑ _j : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum (fun j _ => (stabilized_exp_bounds z iMax hmax j).2)
      _ = (n : ℝ) := by simp

end
end AuditoriaUsuario

namespace AuditoriaUsuario
noncomputable section

/-- A concrete failure of joint permutation equivariance when positional penalties
remain attached to slot indices. The content scores are zero. -/
theorem positional_penalty_not_equivariant :
    let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
    let scores := fun i j : Fin 3 => -(((i.val : ℝ) - (j.val : ℝ))^2)
    ¬ ∀ i j, softmax (scores i) j = softmax (scores (e i)) (e j) := by
  dsimp only
  intro h
  have hi : Equiv.swap (0 : Fin 3) 1 2 = 2 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hj : Equiv.swap (0 : Fin 3) 1 0 = 1 := Equiv.swap_apply_left _ _
  have h20 := h 2 0
  rw [hi, hj] at h20
  have hscore := softmax_injective (fun j : Fin 3 =>
    -((((2 : Fin 3).val : ℝ) - (j.val : ℝ))^2)) 0 1 h20
  norm_num at hscore

end
end AuditoriaUsuario

namespace AuditoriaUsuario
noncomputable section

variable {n : ℕ}

/-- A softmax-weighted sum in any real module. -/
def attentionPool {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (z : Fin n → ℝ) (v : Fin n → V) : V :=
  ∑ j, softmax z j • v j

/-- Jointly reindexing logits and values preserves the aggregated output. -/
theorem attentionPool_reindex {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (e : Fin n ≃ Fin n) (z : Fin n → ℝ) (v : Fin n → V) :
    attentionPool (fun j => z (e j)) (fun j => v (e j)) = attentionPool z v := by
  unfold attentionPool
  rw [softmax_reindex]
  exact e.sum_comp (fun j => softmax z j • v j)

/-- Per-query output equivariance when the score matrix and values are reindexed together. -/
theorem row_attentionPool_reindex {m : ℕ} {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (r : Fin m ≃ Fin m) (c : Fin n ≃ Fin n) (z : Fin m → Fin n → ℝ)
    (v : Fin n → V) (i : Fin m) :
    attentionPool (fun j => z (r i) (c j)) (fun j => v (c j)) = attentionPool (z (r i)) v :=
  attentionPool_reindex c (z (r i)) v

/-- Stable and unshifted formulas are identical as real functions. -/
theorem stabilized_softmax_formula (z : Fin n → ℝ) (iMax i : Fin n) :
    softmax z i = exp (z i - z iMax) / ∑ j, exp (z j - z iMax) :=
  (congrFun (softmax_sub_constant z (z iMax)) i).symm

end
end AuditoriaUsuario
