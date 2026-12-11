module

public import MathAudit.KernelComposition
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Finite Gibbs targets and reusable transition interfaces -/

@[expose] public section

open Finset Real
namespace AuditoriaUsuario
noncomputable section

def gibbsPartition {n : ℕ} (E : Fin n → ℝ) (β _x : ℝ) : ℝ :=
  ∑ i, exp (-β * E i)

theorem gibbs_global_logPartition_deriv_zero {n : ℕ} (E : Fin n → ℝ) (β x : ℝ) :
    deriv (fun y => log (gibbsPartition E β y)) x = 0 := by
  unfold gibbsPartition
  simp

theorem gibbs_affine_claim_counterexample :
    (¬ ∃ c : ℝ, ∀ x : ℝ, x = c) ∧ (∀ x : ℝ, deriv (fun s : ℝ => s) x = 1) := by
  constructor
  · rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc 1
    linarith
  · intro x
    change deriv id x = 1
    exact (hasDerivAt_id x).deriv

def finiteGibbs {n : ℕ} (E : Fin n → ℝ) (β : ℝ) : Fin n → ℝ :=
  softmax (fun i => -β * E i)

theorem finiteGibbs_pos {n : ℕ} [NeZero n] (E : Fin n → ℝ) (β : ℝ) (i : Fin n) :
    0 < finiteGibbs E β i := softmax_pos _ _

theorem finiteGibbs_sum {n : ℕ} [NeZero n] (E : Fin n → ℝ) (β : ℝ) :
    ∑ i, finiteGibbs E β i = 1 := softmax_sum _

theorem finiteGibbs_energy_shift {n : ℕ} (E : Fin n → ℝ) (β c : ℝ) :
    finiteGibbs (fun i => E i + c) β = finiteGibbs E β := by
  unfold finiteGibbs
  simp_rw [mul_add]
  exact softmax_add_const _ _

theorem finiteGibbs_odds {n : ℕ} [NeZero n] (E : Fin n → ℝ) (β : ℝ) (i j : Fin n) :
    finiteGibbs E β i / finiteGibbs E β j = exp (-β * (E i - E j)) := by
  rw [finiteGibbs, softmax_odds]
  congr 1
  ring

def rowMarkov {n : ℕ} (K : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ K i j) ∧ ∀ i, ∑ j, K i j = 1

def detailedBalance {n : ℕ} (p : Fin n → ℝ) (K : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j, p i * K i j = p j * K j i

theorem stationary_of_detailedBalance {n : ℕ} {p : Fin n → ℝ}
    {K : Fin n → Fin n → ℝ} (hK : rowMarkov K) (hbal : detailedBalance p K) (j : Fin n) :
    ∑ i, p i * K i j = p j := by
  simp_rw [hbal _ j]
  rw [← Finset.mul_sum, hK.2, mul_one]

/-- The balanced directed flow for an arbitrary discrete proposal. -/
def mhFlow {n : ℕ} (p : Fin n → ℝ) (Q : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  min (p i * Q i j) (p j * Q j i)

theorem mhFlow_symm {n : ℕ} (p : Fin n → ℝ) (Q : Fin n → Fin n → ℝ) (i j : Fin n) :
    mhFlow p Q i j = mhFlow p Q j i := min_comm _ _

def mhOffDiag {n : ℕ} (p : Fin n → ℝ) (Q : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  mhFlow p Q i j / p i

/-- Fill the diagonal with the probability of staying at the current state. -/
def finiteMH {n : ℕ} (p : Fin n → ℝ) (Q : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  if i = j then 1 - ∑ k ∈ univ.erase i, mhOffDiag p Q i k else mhOffDiag p Q i j

theorem finiteMH_rowMarkov {n : ℕ} (p : Fin n → ℝ) (Q : Fin n → Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hQ : rowMarkov Q) : rowMarkov (finiteMH p Q) := by
  have hnon (i j : Fin n) : 0 ≤ mhOffDiag p Q i j :=
    div_nonneg (le_min (mul_nonneg (hp i).le (hQ.1 i j))
      (mul_nonneg (hp j).le (hQ.1 j i))) (hp i).le
  have hle (i j : Fin n) : mhOffDiag p Q i j ≤ Q i j := by
    apply (div_le_iff₀ (hp i)).2
    rw [mul_comm (Q i j)]
    exact min_le_left _ _
  have hsum (i : Fin n) : ∑ k ∈ univ.erase i, mhOffDiag p Q i k ≤ 1 := calc
    _ ≤ ∑ k ∈ univ.erase i, Q i k := sum_le_sum (fun j _ => hle i j)
    _ ≤ ∑ k, Q i k := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun j _ _ => hQ.1 i j)
    _ = 1 := hQ.2 i
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · unfold finiteMH
    split
    · exact sub_nonneg.mpr (hsum i)
    · exact hnon i j
  · rw [← Finset.add_sum_erase _ _ (mem_univ i)]
    have he : ∑ k ∈ univ.erase i, finiteMH p Q i k =
        ∑ k ∈ univ.erase i, mhOffDiag p Q i k := by
      apply sum_congr rfl
      intro k hk
      rw [finiteMH, ite_eq_right (Finset.ne_of_mem_erase hk).symm]
    rw [he, finiteMH, ite_eq_left rfl]
    ring

theorem finiteMH_balance {n : ℕ} (p : Fin n → ℝ) (Q : Fin n → Fin n → ℝ)
    (hp : ∀ i, 0 < p i) : detailedBalance p (finiteMH p Q) := by
  intro i j
  by_cases h : i = j
  · subst j
    rfl
  · simp only [finiteMH, ite_eq_right h, ite_eq_right (Ne.symm h), mhOffDiag,
      mul_div_cancel₀ _ (ne_of_gt (hp i)), mul_div_cancel₀ _ (ne_of_gt (hp j))]
    exact mhFlow_symm p Q i j

theorem finiteGibbs_mh_stationary {n : ℕ} [NeZero n] (E : Fin n → ℝ)
    (β : ℝ) (Q : Fin n → Fin n → ℝ) (hQ : rowMarkov Q) (j : Fin n) :
    ∑ i, finiteGibbs E β i * finiteMH (finiteGibbs E β) Q i j = finiteGibbs E β j :=
  stationary_of_detailedBalance (finiteMH_rowMarkov _ _ (finiteGibbs_pos E β) hQ)
    (finiteMH_balance _ _ (finiteGibbs_pos E β)) j

end
end AuditoriaUsuario
