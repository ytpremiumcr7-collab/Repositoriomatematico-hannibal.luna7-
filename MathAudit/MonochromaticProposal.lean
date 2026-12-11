module

public import MathAudit.ReversibleTilt

/-! # Merely preserving support does not preserve proposal probabilities -/

@[expose] public section
open Finset Real
namespace AuditoriaUsuario
noncomputable section

def flipGroup {n : ℕ} (s : Fin n → Bool) (G : Finset (Fin n)) (j : Fin n) : Bool :=
  if j ∈ G then ! s j else s j

theorem flipGroup_involutive {n : ℕ} (G : Finset (Fin n)) :
    Function.Involutive (fun s : Fin n → Bool => fun j => flipGroup s G j) := by
  intro s
  funext j
  by_cases hj : j ∈ G <;> simp [flipGroup, hj]

theorem uniform_spin_cluster_reverse_support {n : ℕ} (s : Fin n → Bool)
    (G : Finset (Fin n)) (sign : Bool) (hm : ∀ j ∈ G, s j = sign) :
    ∀ j ∈ G, flipGroup s G j = !sign := by
  intro j hj
  simp [flipGroup, hj, hm j hj]

/-- q for one eligible group after selecting its size and sign with probability c. -/
def eligibleGroupProb (c : ℝ) (count : ℕ) : ℝ := c / count

theorem eligible_group_symmetry_iff_count_eq (c : ℝ) (hc : 0 < c)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    eligibleGroupProb c a = eligibleGroupProb c b ↔ a = b := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  constructor
  · intro h
    have h' := (div_eq_div_iff ha' hb').1 h
    exact_mod_cast (mul_left_cancel₀ hc.ne' h').symm
  · rintro rfl
    rfl

theorem eligible_group_reverse_forward_ratio (c : ℝ) (hc : 0 < c)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    eligibleGroupProb c b / eligibleGroupProb c a = (a : ℝ) / b := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold eligibleGroupProb
  field_simp [ha',hb',hc.ne']

def eligibleGroupAccept (p p' : ℝ) (a b : ℕ) : ℝ :=
  min 1 (p' / p * ((a : ℝ) / b))

/-- The corrected probability flux for an eligible edge is symmetric.
The count a belongs to the forward pool, b to the reverse pool. -/
theorem mh_counted_spin_cluster_detailed_balance (p p' c : ℝ)
    (hp : 0 < p) (hp' : 0 < p') (hc : 0 < c)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (p * eligibleGroupProb c a) * eligibleGroupAccept p p' a b =
      (p' * eligibleGroupProb c b) * eligibleGroupAccept p' p b a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hflux (x y : ℝ) (u v : ℕ) (hx : 0 < x)
      (hu : (0 : ℝ) < u) (hv : (0 : ℝ) < v) :
      (x * eligibleGroupProb c u) * eligibleGroupAccept x y u v =
        min (x * eligibleGroupProb c u) (y * eligibleGroupProb c v) := by
    rw [eligibleGroupAccept, eligibleGroupProb, eligibleGroupProb, mul_min_of_nonneg _ _
      (mul_nonneg hx.le (div_nonneg hc.le hu.le)), mul_one]
    congr 1
    field_simp [hx.ne',hu.ne',hv.ne']
  rw [hflux p p' a b hp ha' hb', hflux p' p b a hp' hb' ha', min_comm]

/-- A geometry library supplies the candidate groups; the spin state filters it. -/
def monochromaticPool {n : ℕ} (family : Finset (Finset (Fin n))) (k : ℕ)
    (s : Fin n → Bool) (sign : Bool) : Finset (Finset (Fin n)) := by
  classical
  exact family.filter (fun G => G.card = k ∧ ∀ j ∈ G, s j = sign)

theorem monochromaticPool_reverse_mem {n : ℕ} (family : Finset (Finset (Fin n)))
    (k : ℕ) (s : Fin n → Bool) (sign : Bool) (G : Finset (Fin n))
    (h : G ∈ monochromaticPool family k s sign) :
    G ∈ monochromaticPool family k (fun j => flipGroup s G j) (!sign) := by
  classical
  simp only [monochromaticPool, Finset.mem_filter] at h ⊢
  exact ⟨h.1,h.2.1,uniform_spin_cluster_reverse_support _ _ _ h.2.2⟩

theorem monochromaticPool_balance {n : ℕ} (family : Finset (Finset (Fin n)))
    (k : ℕ) (s : Fin n → Bool) (sign : Bool) (G : Finset (Fin n))
    (h : G ∈ monochromaticPool family k s sign)
    (p p' c : ℝ) (hp : 0 < p) (hp' : 0 < p') (hc : 0 < c) :
    let a := (monochromaticPool family k s sign).card
    let b := (monochromaticPool family k (fun j => flipGroup s G j) (!sign)).card
    (p * eligibleGroupProb c a) * eligibleGroupAccept p p' a b =
      (p' * eligibleGroupProb c b) * eligibleGroupAccept p' p b a := by
  exact mh_counted_spin_cluster_detailed_balance _ _ _ hp hp' hc _ _
    (Finset.card_pos.mpr ⟨G,h⟩)
    (Finset.card_pos.mpr ⟨G,monochromaticPool_reverse_mem family k s sign G h⟩)

end
end AuditoriaUsuario
