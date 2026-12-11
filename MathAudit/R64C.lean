module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

open Finset Real

namespace AuditoriaUsuario

variable {n : ℕ} [NeZero n]

noncomputable section

/-- Softmax de un vector no vacío de logits. -/
def softmax (z : Fin n → ℝ) : Fin n → ℝ :=
  fun i => exp (z i) / ∑ j, exp (z j)

/-- Entropía de Shannon de una distribución. -/
def entropy (p : Fin n → ℝ) : ℝ :=
  -∑ i, p i * log (p i)

/-- El denominador de softmax es estrictamente positivo. -/
lemma softmax_denom_pos (z : Fin n → ℝ) :
    0 < ∑ j : Fin n, exp (z j) := by
  refine Finset.sum_pos (fun j _ => exp_pos (z j)) ?_
  exact ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, Finset.mem_univ _⟩

/-- Cada componente de softmax es estrictamente positiva. -/
lemma softmax_pos (z : Fin n → ℝ) (i : Fin n) : 0 < softmax z i := by
  unfold softmax
  exact div_pos (exp_pos _) (softmax_denom_pos z)

/-- La suma de softmax es 1. -/
lemma softmax_sum (z : Fin n → ℝ) : ∑ i, softmax z i = 1 := by
  unfold softmax
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (softmax_denom_pos z))

/-- Softmax de logits constantes es la distribución uniforme. -/
lemma softmax_const (c : ℝ) :
    softmax (fun _ : Fin n => c) = fun _ => (1 : ℝ) / n := by
  funext i
  unfold softmax
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h_num : ∑ j : Fin n, exp c = (n : ℝ) * exp c := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h_num]
  field_simp

/-- Entropía de la distribución uniforme sobre `n` puntos: `log n`. -/
lemma entropy_uniform :
    entropy (fun _ : Fin n => (1 : ℝ) / n) = log n := by
  unfold entropy
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h_sum : ∑ _i : Fin n, (1 : ℝ) / n * log ((1 : ℝ) / n)
             = (n : ℝ) * ((1 : ℝ) / n * log ((1 : ℝ) / n)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h_sum]
  have h_log : log ((1 : ℝ) / n) = -log n := by
    rw [one_div, Real.log_inv]
  rw [h_log]
  field_simp

/-- Softmax de logits constantes tiene entropía `log n`. -/
lemma entropy_softmax_const (c : ℝ) :
    entropy (softmax (fun _ : Fin n => c)) = log n := by
  rw [softmax_const]
  exact entropy_uniform

/-- Para un vector fijo, probabilidades iguales en dos índices implican logits iguales. -/
lemma softmax_injective (z : Fin n → ℝ) (i j : Fin n)
    (h : softmax z i = softmax z j) : z i = z j := by
  unfold softmax at h
  have hD : ∑ k, exp (z k) ≠ 0 := ne_of_gt (softmax_denom_pos z)
  rw [div_eq_div_iff hD hD] at h
  exact Real.exp_injective (mul_right_cancel₀ hD h)

/-- Desigualdad clave: `log x ≥ 1 - 1/x` para `x > 0`, con igualdad solo en `x = 1`. -/
lemma log_ge_one_sub_inv (x : ℝ) (hx : 0 < x) :
    log x ≥ 1 - 1 / x := by
  have h_inv_pos : 0 < 1 / x := by positivity
  have := Real.log_le_sub_one_of_pos h_inv_pos
  rw [one_div, Real.log_inv] at this
  rw [one_div]
  linarith

/-- Versión estricta: `log x > 1 - 1/x` si `x > 0` y `x ≠ 1`. -/
lemma log_gt_one_sub_inv (x : ℝ) (hx : 0 < x) (hx1 : x ≠ 1) :
    log x > 1 - 1 / x := by
  have h_inv_pos : 0 < 1 / x := by positivity
  have h_inv_ne : 1 / x ≠ 1 := by
    intro h
    apply hx1
    field_simp at h
    linarith
  have := Real.log_lt_sub_one_of_pos h_inv_pos h_inv_ne
  rw [one_div, Real.log_inv] at this
  rw [one_div]
  linarith

/-- Identidad: `log n - H(p) = ∑ p_i · log(n p_i)` para `p` distribución. -/
lemma log_n_sub_entropy_eq_sum
    (p : Fin n → ℝ) (hp : ∀ i, 0 < p i) (h_sum : ∑ i, p i = 1) :
    log n - entropy p = ∑ i, p i * log (n * p i) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn
  -- Desarrollar el lado derecho
  have h_each : ∀ i, p i * log (n * p i)
              = p i * log n + p i * log (p i) := by
    intro i
    rw [Real.log_mul hn_ne (ne_of_gt (hp i))]
    ring
  simp_rw [h_each]
  rw [Finset.sum_add_distrib]
  have h_left : ∑ i, p i * log n = log n := by
    rw [← Finset.sum_mul, h_sum, one_mul]
  have h_right : ∑ i, p i * log (p i) = -entropy p := by
    simp [entropy]
  rw [h_left, h_right]
  ring

/-- **Lema central**: si `softmax z` no es uniforme, su entropía es `< log n`. -/
lemma entropy_lt_log_n_of_not_uniform
    (z : Fin n → ℝ) (h_n : 1 < n)
    (h_not_uniform : ∃ i j, z i ≠ z j) :
    entropy (softmax z) < log n := by
  -- Setup
  set p := softmax z with hp_def
  have hp_pos : ∀ i, 0 < p i := softmax_pos z
  have hp_sum : ∑ i, p i = 1 := softmax_sum z
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_one.trans h_n)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn
  -- Identidad: log n - H(p) = ∑ p_i log(n p_i)
  have h_ident : log n - entropy p = ∑ i, p i * log (n * p i) :=
    log_n_sub_entropy_eq_sum p hp_pos hp_sum
  -- Paso 1: existe al menos un i con p_i ≠ 1/n
  have h_nonunif : ∃ i, p i ≠ 1 / n := by
    obtain ⟨i, j, hij⟩ := h_not_uniform
    -- Como z i ≠ z j, por inyectividad de softmax, p i ≠ p j
    have hp_ne : p i ≠ p j := by
      intro h
      exact hij (softmax_injective z i j h)
    -- Si todos p_k = 1/n, todos iguales, contradicción
    by_cases hi : p i = 1 / (n : ℝ)
    · exact ⟨j, fun hj => hp_ne (hi.trans hj.symm)⟩
    · exact ⟨i, hi⟩
  obtain ⟨i₀, hi₀⟩ := h_nonunif
  -- Paso 2: ∑ p_i log(n p_i) > 0
  have h_pos : 0 < ∑ i, p i * log (n * p i) := by
    -- Cada término es ≥ p_i - 1/n
    have h_each_le : ∀ i, p i * log (n * p i) ≥ p i - 1 / n := by
      intro i
      have hpi : 0 < p i := hp_pos i
      have h_npi : 0 < n * p i := mul_pos hn hpi
      have h_log := log_ge_one_sub_inv (n * p i) h_npi
      have h_mul : p i * log (n * p i) ≥ p i * (1 - 1 / (n * p i)) := by
        exact mul_le_mul_of_nonneg_left h_log hpi.le
      have h_simp : p i * (1 - 1 / (n * p i)) = p i - 1 / n := by
        field_simp
      linarith
    -- Un término es estricto
    have h_i₀_strict : p i₀ * log (n * p i₀) > p i₀ - 1 / n := by
      have hpi : 0 < p i₀ := hp_pos i₀
      have h_npi : 0 < n * p i₀ := mul_pos hn hpi
      have h_npi_ne : n * p i₀ ≠ 1 := by
        intro h
        apply hi₀
        field_simp at h
        have : p i₀ = 1 / n := by field_simp; linarith
        exact this
      have h_log := log_gt_one_sub_inv (n * p i₀) h_npi h_npi_ne
      have h_mul : p i₀ * log (n * p i₀) > p i₀ * (1 - 1 / (n * p i₀)) := by
        exact mul_lt_mul_of_pos_left h_log hpi
      have h_simp : p i₀ * (1 - 1 / (n * p i₀)) = p i₀ - 1 / n := by
        field_simp
      linarith
    -- Suma: estricta en i₀, no estricta en el resto
    have h_sum_le : ∑ i, p i * log (n * p i) ≥ ∑ i, (p i - 1 / n) :=
      Finset.sum_le_sum (fun i _ => h_each_le i)
    have h_sum_lt : ∑ i, p i * log (n * p i) > ∑ i, (p i - 1 / n) := by
      apply Finset.sum_lt_sum
      · intro i _
        exact h_each_le i
      · exact ⟨i₀, Finset.mem_univ i₀, h_i₀_strict⟩
    have h_eq : ∑ i, (p i - 1 / n : ℝ) = 0 := by
      rw [Finset.sum_sub_distrib, hp_sum]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp only [nsmul_eq_mul]
      field_simp
      norm_num
    linarith
  -- Conclusión
  linarith

/-- **R6.4-C, forma 1**: la entropía de softmax no es constante. -/
theorem r64c_entropy_not_constant (h_n : 1 < n) :
    ¬ ∃ c : ℝ, ∀ z : Fin n → ℝ, entropy (softmax z) = c := by
  rintro ⟨c, hc⟩
  -- Evaluar en z = 0
  have h_const : c = log n := by
    have := hc (fun _ => 0)
    rw [entropy_softmax_const] at this
    exact this.symm
  -- Construir z con dos componentes distintas: 0 y log 3
  let z' : Fin n → ℝ := fun i => if i = (0 : Fin n) then 0 else log 3
  have h_z'_nonunif : ∃ i j, z' i ≠ z' j := by
    let i₀ : Fin n := ⟨0, Nat.lt_trans Nat.zero_lt_one h_n⟩
    let i₁ : Fin n := ⟨1, h_n⟩
    have h0 : i₀ = (0 : Fin n) := by apply Fin.ext; simp [i₀]
    have h1 : i₁ ≠ (0 : Fin n) := by
      intro h
      have hv := congrArg Fin.val h
      simp [i₁] at hv
    refine ⟨i₀, i₁, ?_⟩
    simpa [z', h0, h1] using (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne
  have h_lt : entropy (softmax z') < log n :=
    entropy_lt_log_n_of_not_uniform z' h_n h_z'_nonunif
  have h_eq : entropy (softmax z') = c := hc z'
  linarith

/-- **R6.4-C, forma 2**: si `lamH ≠ 0` y `n ≥ 2`, el término `lamH · H(P)` 
    no es constante en `z`. El enunciado no formaliza el gradiente. -/
theorem r64c_term_not_constant
    (h_n : 1 < n) (lamH : ℝ) (hlam : lamH ≠ 0) :
    ¬ ∃ c : ℝ, ∀ z : Fin n → ℝ,
      lamH * entropy (softmax z) = c := by
  rintro ⟨c, hc⟩
  apply r64c_entropy_not_constant h_n
  refine ⟨c / lamH, fun z => ?_⟩
  apply (eq_div_iff hlam).2
  simpa [mul_comm] using hc z

end

end AuditoriaUsuario

namespace AuditoriaUsuario
noncomputable section
open Finset Real
variable {n : ℕ} [NeZero n]

theorem entropy_softmax_eq_log_iff (z : Fin n → ℝ) (hn : 1 < n) :
    entropy (softmax z) = log n ↔ ∀ i j, z i = z j := by
  let i₀ : Fin n := ⟨0, Nat.zero_lt_one.trans hn⟩
  constructor
  · intro he i j
    by_contra hij
    exact (ne_of_lt (entropy_lt_log_n_of_not_uniform z hn ⟨i, j, hij⟩)) he
  · intro hz
    have he : z = (fun _ => z i₀) := funext fun i => hz i i₀
    rw [he, entropy_softmax_const]

theorem entropy_softmax_le_log (z : Fin n → ℝ) (hn : 1 < n) :
    entropy (softmax z) ≤ log n := by
  by_cases hz : ∀ i j, z i = z j
  · exact ((entropy_softmax_eq_log_iff z hn).2 hz).le
  · push Not at hz
    exact (entropy_lt_log_n_of_not_uniform z hn hz).le

omit [NeZero n] in
theorem softmax_add_const (z : Fin n → ℝ) (c : ℝ) :
    softmax (fun i => z i + c) = softmax z := by
  funext i
  unfold softmax
  simp only [Real.exp_add]
  rw [← Finset.sum_mul]
  exact mul_div_mul_right _ _ (ne_of_gt (exp_pos c))

omit [NeZero n] in
theorem entropy_softmax_add_const (z : Fin n → ℝ) (c : ℝ) :
    entropy (softmax (fun i => z i + c)) = entropy (softmax z) := by
  rw [softmax_add_const]

theorem softmax_noninjective :
    ¬ Function.Injective (softmax : (Fin n → ℝ) → (Fin n → ℝ)) := by
  intro hinj
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have h := hinj (softmax_add_const (fun _ : Fin n => (0 : ℝ)) 1)
  have hk := congrFun h i₀
  norm_num at hk

theorem softmax_le_one (z : Fin n → ℝ) (i : Fin n) : softmax z i ≤ 1 := by
  calc
    softmax z i ≤ ∑ j, softmax z j :=
      Finset.single_le_sum (fun j _ => (softmax_pos z j).le) (Finset.mem_univ i)
    _ = 1 := softmax_sum z

theorem entropy_softmax_nonneg (z : Fin n → ℝ) : 0 ≤ entropy (softmax z) := by
  unfold entropy
  apply neg_nonneg.mpr
  refine Finset.sum_nonpos (fun i _ => ?_)
  exact mul_nonpos_of_nonneg_of_nonpos (softmax_pos z i).le
    (Real.log_nonpos (softmax_pos z i).le (softmax_le_one z i))

theorem entropy_softmax_fin_one (z : Fin 1 → ℝ) :
    entropy (softmax z) = 0 := by
  have hz : z = (fun _ => z 0) := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
  rw [hz, entropy_softmax_const]
  simp

theorem differentiable_softmax_coord (i : Fin n) :
    Differentiable ℝ (fun z : Fin n → ℝ => softmax z i) := by
  have hexp (j : Fin n) :
      Differentiable ℝ (fun z : Fin n → ℝ => exp (z j)) :=
    Real.differentiable_exp.comp (differentiable_apply j)
  have hsum : Differentiable ℝ (fun z : Fin n → ℝ => ∑ j : Fin n, exp (z j)) :=
    Differentiable.fun_sum (fun j _ => hexp j)
  unfold softmax
  simp only [div_eq_mul_inv]
  exact (hexp i).mul (hsum.inv (fun z => ne_of_gt (softmax_denom_pos z)))

theorem differentiable_entropy_softmax :
    Differentiable ℝ (fun z : Fin n → ℝ => entropy (softmax z)) := by
  unfold entropy
  have h (i : Fin n) : Differentiable ℝ (fun z : Fin n → ℝ =>
      softmax z i * log (softmax z i)) := by
    apply (differentiable_softmax_coord i).mul
    intro z
    exact ((differentiable_softmax_coord i) z).log (ne_of_gt (softmax_pos z i))
  exact (Differentiable.fun_sum (u := Finset.univ) (fun i _ => h i)).neg

theorem r64c_fderiv_ne_zero_somewhere (hn : 1 < n) (lamH : ℝ) (hlam : lamH ≠ 0) :
    ∃ z : Fin n → ℝ, fderiv ℝ (fun w : Fin n → ℝ => lamH * entropy (softmax w)) z ≠ 0 := by
  by_contra! hz
  apply r64c_term_not_constant hn lamH hlam
  let f : (Fin n → ℝ) → ℝ := fun z => lamH * entropy (softmax z)
  have hf : Differentiable ℝ f := (differentiable_const lamH).mul differentiable_entropy_softmax
  exact ⟨f 0, fun z => is_const_of_fderiv_eq_zero hf hz z 0⟩

theorem r64c_euclidean_gradient_ne_zero_somewhere (hn : 1 < n) (lamH : ℝ)
    (hlam : lamH ≠ 0) :
    ∃ z : EuclideanSpace ℝ (Fin n),
      gradient (fun w : EuclideanSpace ℝ (Fin n) =>
        lamH * entropy (softmax (EuclideanSpace.equiv (Fin n) ℝ w))) z ≠ 0 := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun z => lamH * entropy (softmax (e z))
  have hf : Differentiable ℝ f :=
    ((differentiable_const lamH).mul differentiable_entropy_softmax).comp e.differentiable
  by_contra! hz
  have hd (z : EuclideanSpace ℝ (Fin n)) : fderiv ℝ f z = 0 := by
    rw [← toDual_gradient, show gradient f z = 0 from hz z, map_zero]
  apply r64c_term_not_constant hn lamH hlam
  refine ⟨f 0, fun z => ?_⟩
  simpa [f] using is_const_of_fderiv_eq_zero hf hd (e.symm z) 0

end
end AuditoriaUsuario

namespace AuditoriaUsuario
noncomputable section
open Finset Real
variable {n : ℕ} [NeZero n]

theorem log_softmax_coord (z : Fin n → ℝ) (i : Fin n) :
    log (softmax z i) = z i - log (∑ j, exp (z j)) := by
  unfold softmax
  rw [Real.log_div (ne_of_gt (exp_pos _)) (ne_of_gt (softmax_denom_pos z)), Real.log_exp]

/-- La traslación común es exactamente la ambigüedad de softmax. -/
theorem softmax_eq_iff_exists_shift (z w : Fin n → ℝ) :
    softmax z = softmax w ↔ ∃ c : ℝ, ∀ i, w i = z i + c := by
  constructor
  · intro h
    refine ⟨log (∑ j, exp (w j)) - log (∑ j, exp (z j)), fun i => ?_⟩
    have hi := congrArg (fun p : Fin n → ℝ => log (p i)) h
    change log (softmax z i) = log (softmax w i) at hi
    rw [log_softmax_coord, log_softmax_coord] at hi
    linarith
  · rintro ⟨c, hc⟩
    have hw : w = (fun i => z i + c) := funext hc
    rw [hw, softmax_add_const]

theorem r64c_euclidean_gradient_zero_iff (hn : 1 < n) (lamH : ℝ) :
    (∀ z : EuclideanSpace ℝ (Fin n),
      gradient (fun w : EuclideanSpace ℝ (Fin n) =>
        lamH * entropy (softmax (EuclideanSpace.equiv (Fin n) ℝ w))) z = 0) ↔ lamH = 0 := by
  constructor
  · intro hz
    by_contra hlam
    obtain ⟨z, hz'⟩ := r64c_euclidean_gradient_ne_zero_somewhere hn lamH hlam
    exact hz' (hz z)
  · rintro rfl z
    simp [gradient]

theorem entropy_softmax_fin_two_uniform :
    entropy (softmax (fun _ : Fin 2 => (0 : ℝ))) = log 2 := by
  simpa using entropy_softmax_const (n := 2) 0

theorem entropy_softmax_fin_two_nonuniform :
    entropy (softmax (fun i : Fin 2 => if i = 0 then 0 else log 3)) < log 2 := by
  have hz : ∃ i j : Fin 2,
      (if i = 0 then 0 else log 3) ≠ (if j = 0 then 0 else log 3) := by
    refine ⟨0, 1, ?_⟩
    have h : (1 : Fin 2) ≠ 0 := by decide
    simpa [h] using (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne
  simpa using entropy_lt_log_n_of_not_uniform
    (fun i : Fin 2 => if i = 0 then 0 else log 3) (by decide) hz

end
end AuditoriaUsuario

namespace AuditoriaUsuario
noncomputable section
open Finset Real
variable {n : ℕ} [NeZero n]

theorem softmax_lt_one (z : Fin n → ℝ) (hn : 1 < n) (i : Fin n) :
    softmax z i < 1 := by
  let a : Fin n := ⟨0, Nat.zero_lt_one.trans hn⟩
  let b : Fin n := ⟨1, hn⟩
  have hab : a ≠ b := by
    intro h
    have h' := congrArg Fin.val h
    simp [a, b] at h'
  obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
    by_cases h : a = i
    · exact ⟨b, fun hb => hab (h.trans hb.symm)⟩
    · exact ⟨a, h⟩
  have hsum :
      (∑ k : Fin n, if k = i then softmax z i else 0) < ∑ k, softmax z k := by
    apply Finset.sum_lt_sum
    · intro k _
      by_cases hk : k = i
      · subst k; simp
      · simpa [hk] using (softmax_pos z k).le
    · exact ⟨j, Finset.mem_univ j, by simpa [hj] using softmax_pos z j⟩
  simpa [softmax_sum z] using hsum

theorem entropy_softmax_pos (z : Fin n → ℝ) (hn : 1 < n) :
    0 < entropy (softmax z) := by
  unfold entropy
  rw [neg_pos]
  refine Finset.sum_neg (fun i _ => ?_) ?_
  · exact mul_neg_of_pos_of_neg (softmax_pos z i)
      (Real.log_neg (softmax_pos z i) (softmax_lt_one z hn i))
  · exact ⟨⟨0, Nat.zero_lt_one.trans hn⟩, Finset.mem_univ _⟩

theorem entropy_fderiv_zero_at_constant_logits (hn : 1 < n) (c : ℝ) :
    fderiv ℝ (fun z : Fin n → ℝ => entropy (softmax z)) (fun _ => c) = 0 := by
  have h : IsLocalMax (fun z : Fin n → ℝ => entropy (softmax z)) (fun _ => c) := by
    unfold IsLocalMax
    exact Filter.Eventually.of_forall (fun z => by
      change entropy (softmax z) ≤ entropy (softmax (fun _ : Fin n => c))
      rw [entropy_softmax_const]
      exact entropy_softmax_le_log z hn)
  exact h.fderiv_eq_zero

theorem entropy_gradient_fin_one_zero
    (z : EuclideanSpace ℝ (Fin 1)) (lamH : ℝ) :
    gradient (fun w : EuclideanSpace ℝ (Fin 1) =>
      lamH * entropy (softmax (EuclideanSpace.equiv (Fin 1) ℝ w))) z = 0 := by
  have h : (fun w : EuclideanSpace ℝ (Fin 1) =>
      lamH * entropy (softmax (EuclideanSpace.equiv (Fin 1) ℝ w))) = fun _ => (0 : ℝ) := by
    funext w
    rw [entropy_softmax_fin_one, mul_zero]
  rw [h]
  simp [gradient]

end
end AuditoriaUsuario

namespace AuditoriaUsuario
noncomputable section
open Finset Real
variable {n : ℕ} [NeZero n]

theorem entropy_softmax_logsumexp (z : Fin n → ℝ) :
    entropy (softmax z) = log (∑ j, exp (z j)) - ∑ i, softmax z i * z i := by
  unfold entropy
  simp_rw [log_softmax_coord, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, softmax_sum, one_mul]
  ring

def binaryLogits (i : Fin 2) : ℝ := if i = 0 then 0 else log 3

theorem binary_softmax_zero : softmax binaryLogits 0 = 1 / 4 := by
  have h : (1 : Fin 2) ≠ 0 := by decide
  norm_num [softmax, binaryLogits, Fin.sum_univ_two, h,
    Real.exp_log (by norm_num : (0 : ℝ) < 3)]

theorem binary_softmax_one : softmax binaryLogits 1 = 3 / 4 := by
  have h : (1 : Fin 2) ≠ 0 := by decide
  norm_num [softmax, binaryLogits, Fin.sum_univ_two, h,
    Real.exp_log (by norm_num : (0 : ℝ) < 3)]

theorem binary_entropy_exact : entropy (softmax binaryLogits) = log 4 - (3 / 4) * log 3 := by
  have h : (1 : Fin 2) ≠ 0 := by decide
  rw [entropy_softmax_logsumexp, Fin.sum_univ_two, Fin.sum_univ_two,
    binary_softmax_zero, binary_softmax_one]
  norm_num [binaryLogits, h, Real.exp_log (by norm_num : (0 : ℝ) < 3)]

end
end AuditoriaUsuario
