module

public import MathAudit.FiniteChecks

/-! # Exact finite binomial tail thresholds for rational null probabilities -/

@[expose] public section
open Finset
namespace AuditoriaUsuario
noncomputable section

/-- For a rational Bernoulli probability a/b, multiply the upper tail by b^n. -/
def rationalBinomialTail (n a b k : ℕ) : ℕ :=
  ∑ j ∈ range (n+1), if k ≤ j then n.choose j * a^j * (b-a)^(n-j) else 0

theorem rationalBinomialTail_antitone (n a b : ℕ) : Antitone (rationalBinomialTail n a b) := by
  intro s t hst
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : t ≤ j
  · simp [hj,hst.trans hj]
  · simp [hj]

theorem rationalBinomial_cutoff_of_adjacent (n a b cap k : ℕ) (hcap : 0 < cap)
    (hpass : 20 * rationalBinomialTail n a b cap ≤ b^n)
    (hfail : b^n < 20 * rationalBinomialTail n a b (cap-1)) :
    20 * rationalBinomialTail n a b k ≤ b^n ↔ cap ≤ k := by
  constructor
  · intro h
    by_contra! hn
    have hh := rationalBinomialTail_antitone n a b (show k ≤ cap-1 by omega)
    omega
  · intro h
    have hh := rationalBinomialTail_antitone n a b h
    omega

theorem binomial50_p9_16_level5_iff (k : ℕ) :
    20 * rationalBinomialTail 50 9 16 k ≤ 16^50 ↔ 35 ≤ k :=
  rationalBinomial_cutoff_of_adjacent 50 9 16 35 k (by decide) (by decide) (by decide)

theorem binomial50_p9_17_level5_iff (k : ℕ) :
    20 * rationalBinomialTail 50 9 17 k ≤ 17^50 ↔ 33 ≤ k :=
  rationalBinomial_cutoff_of_adjacent 50 9 17 33 k (by decide) (by decide) (by decide)

theorem binomial50_p1665_3329_level5_iff (k : ℕ) :
    20 * rationalBinomialTail 50 1665 3329 k ≤ 3329^50 ↔ 32 ≤ k :=
  rationalBinomial_cutoff_of_adjacent 50 1665 3329 32 k (by decide) (by decide) (by decide)

end
end AuditoriaUsuario
