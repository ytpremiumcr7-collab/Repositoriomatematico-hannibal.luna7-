module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic
public import MathAudit.StrictAttention

@[expose] public section
open Finset
open scoped BigOperators
namespace AuditoriaUsuario.Reticula
noncomputable section

/- ▲1: a finite matrix commutator cannot be a nonzero scalar identity. -/
theorem finite_commutator_ne_scalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A B : Matrix ι ι ℂ) (c : ℂ) (hc : c ≠ 0) :
    A * B - B * A ≠ c • (1 : Matrix ι ι ℂ) := by
  intro h
  have ht := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self,
    Matrix.trace_smul, Matrix.trace_one] at ht
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  exact (mul_ne_zero hc hn) (by simpa using ht.symm)

/- ▲19: Gibbs is the unique minimizer, including boundary distributions. -/
def gibbsWeight {ι : Type*} (E : ι → ℝ) (t : ℝ) (i : ι) :=
  Real.exp (-E i / t)

def partition {ι : Type*} [Fintype ι] (E : ι → ℝ) (t : ℝ) :=
  ∑ i, gibbsWeight E t i

def gibbsLaw {ι : Type*} [Fintype ι] (E : ι → ℝ) (t : ℝ) (i : ι) :=
  gibbsWeight E t i / partition E t

theorem partition_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    (E : ι → ℝ) (t : ℝ) : 0 < partition E t := by
  unfold partition
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) univ_nonempty

theorem gibbsLaw_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    (E : ι → ℝ) (t : ℝ) (i : ι) : 0 < gibbsLaw E t i :=
  div_pos (Real.exp_pos _) (partition_pos E t)

theorem gibbsLaw_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    (E : ι → ℝ) (t : ℝ) : ∑ i, gibbsLaw E t i = 1 := by
  unfold gibbsLaw
  rw [← Finset.sum_div]
  exact div_self (partition_pos E t).ne'

def shannon {ι : Type*} [Fintype ι] (p : ι → ℝ) :=
  -(∑ i, p i * Real.log (p i))

def freeEnergy {ι : Type*} [Fintype ι] (E p : ι → ℝ) (t : ℝ) :=
  (∑ i, p i * E i) - t * shannon p

def kl {ι : Type*} [Fintype ι] (p q : ι → ℝ) :=
  ∑ i, p i * Real.log (p i / q i)

theorem freeEnergy_gap {ι : Type*} [Fintype ι] [Nonempty ι]
    (E p : ι → ℝ) (t : ℝ) (ht : 0 < t) (hp : ∑ i, p i = 1) :
    freeEnergy E p t = -t * Real.log (partition E t) + t * kl p (gibbsLaw E t) := by
  have hlog (i : ι) : Real.log (gibbsLaw E t i) =
      -E i / t - Real.log (partition E t) := by
    unfold gibbsLaw gibbsWeight
    rw [Real.log_div (Real.exp_ne_zero _) (partition_pos E t).ne', Real.log_exp]
  have he (i : ι) : t * (p i * Real.log (p i / gibbsLaw E t i)) =
      p i * E i + t * (p i * Real.log (p i)) + p i * (t * Real.log (partition E t)) := by
    by_cases hi : p i = 0
    · simp [hi]
    · rw [Real.log_div hi (gibbsLaw_pos E t i).ne', hlog]
      field_simp [ht.ne']
      ring
  unfold freeEnergy shannon kl
  rw [Finset.mul_sum]
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp]
  ring

private theorem point_gap (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) :
    0 ≤ p * Real.log (p / q) - p + q ∧
    (p * Real.log (p / q) - p + q = 0 ↔ p = q) := by
  rcases hp.eq_or_lt with h | h
  · have hp0 : p = 0 := h.symm
    simp [hp0, hq.le, hq.ne', ne_of_lt hq]
  by_cases he : p = q
  · subst q
    simp [h.ne']
  have hd : q / p ≠ 1 := by
    intro hh
    apply he
    have hh' := (div_eq_iff h.ne').mp hh
    linarith
  have hh := Real.log_lt_sub_one_of_pos (div_pos hq h) hd
  have hm := mul_lt_mul_of_pos_left hh h
  rw [Real.log_div hq.ne' h.ne'] at hm
  have hr : p * (q / p - 1) = q - p := by
    field_simp [h.ne']
  rw [hr] at hm
  rw [Real.log_div h.ne' hq.ne']
  have hh' : 0 < p * (Real.log p - Real.log q) - p + q := by linarith
  simp [hh'.le, hh'.ne', he]

theorem kl_nonneg_eq_zero_iff {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hs : ∑ i, p i = ∑ i, q i) :
    0 ≤ kl p q ∧ (kl p q = 0 ↔ p = q) := by
  classical
  let gap (i : ι) := p i * Real.log (p i / q i) - p i + q i
  have he : ∑ i, gap i = kl p q := by
    simp only [gap, Finset.sum_add_distrib, Finset.sum_sub_distrib, kl]
    rw [hs]
    ring
  have hn (i : ι) : 0 ≤ gap i := (point_gap _ _ (hp i) (hq i)).1
  rw [← he]
  refine ⟨Finset.sum_nonneg (fun i _ => hn i), ?_⟩
  constructor
  · intro hz
    funext i
    apply (point_gap _ _ (hp i) (hq i)).2.mp
    have hi := Finset.single_le_sum (f := gap) (fun j _ => hn j) (Finset.mem_univ i)
    change gap i = 0
    rw [hz] at hi
    exact le_antisymm hi (hn i)
  · intro heq
    subst q
    apply Finset.sum_eq_zero
    intro i _
    exact (point_gap _ _ (hp i) (hq i)).2.mpr rfl

theorem gibbs_unique_minimum {ι : Type*} [Fintype ι] [Nonempty ι]
    (E p : ι → ℝ) (t : ℝ) (ht : 0 < t) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    -t * Real.log (partition E t) ≤ freeEnergy E p t ∧
    (freeEnergy E p t = -t * Real.log (partition E t) ↔ p = gibbsLaw E t) := by
  have h := kl_nonneg_eq_zero_iff p (gibbsLaw E t) hp (gibbsLaw_pos E t)
    (hs.trans (gibbsLaw_sum E t).symm)
  rw [freeEnergy_gap E p t ht hs]
  refine ⟨le_add_of_nonneg_right (mul_nonneg ht.le h.1), ?_⟩
  constructor
  · intro hh
    apply h.2.mp
    have hz : t * kl p (gibbsLaw E t) = 0 := by linarith
    exact (mul_eq_zero.mp hz).resolve_left ht.ne'
  · intro hh
    rw [h.2.mpr hh, mul_zero, add_zero]

/- ▲28: add one coordinate and keep the original scale. -/
def extendVector {ι : Type*} (x : ι → ℝ) (a : ℝ) : Option ι → ℝ :=
  fun i => i.elim a x

theorem augmented_logit {ι : Type*} [Fintype ι] (Q K : ι → ℝ)
    (scale lam H : ℝ) (hs : scale ≠ 0) :
    (∑ i, extendVector Q (-lam * scale) i * extendVector K H i) / scale =
      (∑ i, Q i * K i) / scale - lam * H := by
  rw [Fintype.sum_option]
  simp only [extendVector, Option.elim_none, Option.elim_some]
  field_simp [hs]
  ring

def rowSoftmax {J : Type*} [DecidableEq J] (S : Finset J) (z : J → ℝ) (j : J) : ℝ :=
  if j ∈ S then Real.exp (z j) / ∑ k ∈ S, Real.exp (z k) else 0

theorem masked_attention_augmented {ι J : Type*} [Fintype ι] [DecidableEq J]
    (S : Finset J) (Q : ι → ℝ) (K : J → ι → ℝ) (H : J → ℝ) (scale lam : ℝ)
    (hs : scale ≠ 0) :
    rowSoftmax S (fun j =>
      (∑ i, extendVector Q (-lam * scale) i * extendVector (K j) (H j) i) / scale) =
    rowSoftmax S (fun j => (∑ i, Q i * K j i) / scale - lam * H j) := by
  congr 1
  funext j
  exact augmented_logit Q (K j) scale lam (H j) hs

/-- The extra coordinate uses the library's strict mask, including empty rows. -/
theorem strictPenalized_eq_augmented {ι : Type*} [Fintype ι] {n : ℕ}
    (S : Finset (Fin n)) (Q : ι → ℝ) (K : Fin n → ι → ℝ) (H : Fin n → ℝ)
    (scale lam : ℝ) (hs : scale ≠ 0) :
    strictPenalized S (fun j => (∑ i, Q i * K j i) / scale) H lam =
      strictSoftmax S (fun j =>
        (∑ i, extendVector Q (-lam * scale) i * extendVector (K j) (H j) i) / scale) :=
  (masked_attention_augmented S Q K H scale lam hs).symm

theorem strictPenalized_readout_eq_augmented {ι : Type*} [Fintype ι] {n : ℕ}
    {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (S : Finset (Fin n)) (Q : ι → ℝ) (K : Fin n → ι → ℝ) (H : Fin n → ℝ)
    (v : Fin n → V) (scale lam : ℝ) (hs : scale ≠ 0) :
    weightedValue (strictPenalized S (fun j => (∑ i, Q i * K j i) / scale) H lam) v =
      weightedValue (strictSoftmax S (fun j =>
        (∑ i, extendVector Q (-lam * scale) i * extendVector (K j) (H j) i) / scale)) v := by
  rw [strictPenalized_eq_augmented S Q K H scale lam hs]

theorem uniform_shannon {ι : Type*} [Fintype ι] [Nonempty ι] :
    shannon (fun _ : ι => (Fintype.card ι : ℝ)⁻¹) = Real.log (Fintype.card ι) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [shannon, Real.log_inv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul, neg_neg]

/-- ▲29: finite spectral-weight bound and the exact equality condition. -/
theorem spectral_average_ge_and_eq_iff {ι : Type*} [Fintype ι]
    (e w : ι → ℝ) (e0 : ℝ) (he : ∀ i, e0 ≤ e i)
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) :
    e0 ≤ (∑ i, w i * e i) ∧
      ((∑ i, w i * e i) = e0 ↔ ∀ i, 0 < w i → e i = e0) := by
  classical
  let d (i : ι) := w i * (e i - e0)
  have hd (i : ι) : 0 ≤ d i := mul_nonneg (hw i) (sub_nonneg.mpr (he i))
  have hs : ∑ i, d i = (∑ i, w i * e i) - e0 := by
    simp only [d, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, h1, one_mul]
  constructor
  · exact sub_nonneg.mp (hs ▸ Finset.sum_nonneg (fun i _ => hd i))
  constructor
  · intro h i hi
    have hzi : d i ≤ 0 := by
      calc
        d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ => hd j) (mem_univ i)
        _ = 0 := by rw [hs, h, sub_self]
    have hz : d i = 0 := le_antisymm hzi (hd i)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hi.ne')
  · intro h
    have hz : ∑ i, d i = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rcases (hw i).eq_or_lt with hi | hi
      · simp [d, ← hi]
      · simp [d, h i hi]
    exact sub_eq_zero.mp (hs ▸ hz)

end
end AuditoriaUsuario.Reticula
