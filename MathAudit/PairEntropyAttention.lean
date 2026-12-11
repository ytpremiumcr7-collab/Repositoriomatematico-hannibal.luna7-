module

public import MathAudit.AttentionInterface

/-! # Entropy of a distribution per query/key pair, not entropy of the key row -/

@[expose] public section

open Finset Real
namespace AuditoriaUsuario
noncomputable section

def pairEntropy {n d : ℕ} (a : Fin n → Fin d → ℝ) (j : Fin n) : ℝ :=
  entropy (softmax (a j))

def pairEntropyAttention {n d : ℕ} (z : Fin n → ℝ)
    (a : Fin n → Fin d → ℝ) (lamH : ℝ) : Fin n → ℝ :=
  softmax (fun j => z j - lamH * pairEntropy a j)

theorem r64a_pair_entropy_cancels_iff {n d : ℕ} [NeZero n]
    (z : Fin n → ℝ) (a : Fin n → Fin d → ℝ) (lamH : ℝ) :
    pairEntropyAttention z a lamH = softmax z ↔
      lamH = 0 ∨ ∀ j k, pairEntropy a j = pairEntropy a k :=
  softmax_rankOne_penalty_eq_iff z (pairEntropy a) lamH

theorem r64a_pair_entropy_not_cancels_iff {n d : ℕ} [NeZero n]
    (z : Fin n → ℝ) (a : Fin n → Fin d → ℝ) (lamH : ℝ) :
    pairEntropyAttention z a lamH ≠ softmax z ↔
      lamH ≠ 0 ∧ ∃ j k, pairEntropy a j ≠ pairEntropy a k := by
  rw [ne_eq, r64a_pair_entropy_cancels_iff]
  push Not
  rfl

theorem pairEntropyAttention_odds {n d : ℕ} [NeZero n]
    (z : Fin n → ℝ) (a : Fin n → Fin d → ℝ) (lamH : ℝ) (j k : Fin n) :
    pairEntropyAttention z a lamH j / pairEntropyAttention z a lamH k =
      exp (z j - z k) * exp (-lamH * (pairEntropy a j - pairEntropy a k)) := by
  rw [pairEntropyAttention, softmax_odds, ← Real.exp_add]
  congr 1
  ring

theorem entropy_softmax_reindex_pair {d : ℕ} (e : Fin d ≃ Fin d) (a : Fin d → ℝ) :
    entropy (softmax (fun k => a (e k))) = entropy (softmax a) := by
  rw [softmax_reindex]
  unfold entropy
  rw [e.sum_comp (fun k => softmax a k * log (softmax a k))]

theorem pairEntropyAttention_cancel_of_reordered_channels {n d : ℕ} [NeZero n]
    (z : Fin n → ℝ) (a : Fin n → Fin d → ℝ) (u : Fin d → ℝ) (lamH : ℝ)
    (h : ∀ j, ∃ (e : Fin d ≃ Fin d) (c : ℝ), a j = fun k => u (e k) + c) :
    pairEntropyAttention z a lamH = softmax z := by
  apply (r64a_pair_entropy_cancels_iff z a lamH).2
  right
  have he (j : Fin n) : pairEntropy a j = entropy (softmax u) := by
    obtain ⟨e, c, hc⟩ := h j
    unfold pairEntropy
    rw [hc, softmax_add_const, entropy_softmax_reindex_pair]
  intro j k
  rw [he j, he k]

theorem pairEntropyAttention_single_channel {n : ℕ} (z : Fin n → ℝ)
    (a : Fin n → Fin 1 → ℝ) (lamH : ℝ) :
    pairEntropyAttention z a lamH = softmax z := by
  simp [pairEntropyAttention, pairEntropy, entropy_softmax_fin_one]

end
end AuditoriaUsuario
