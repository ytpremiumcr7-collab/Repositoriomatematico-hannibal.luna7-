module

import MathAudit
import Mathlib.Tactic.NormNum

open AuditoriaUsuario Real

-- A constant key term cancels even for nonzero row coefficient.
example (z : Fin 2 → ℝ) :
    softmax (fun i => z i - 3 * 2) = softmax z :=
  (softmax_rankOne_penalty_eq_iff z (fun _ => 2) 3).2 (Or.inr (fun _ _ => rfl))

-- A nonconstant key term changes a row whenever its coefficient is nonzero.
example (z : Fin 2 → ℝ) :
    softmax (fun i => z i - (i.val : ℝ)) ≠ softmax z := by
  intro h
  have h' := (softmax_rankOne_penalty_eq_iff z (fun i => (i.val : ℝ)) 1).1 (by simpa using h)
  rcases h' with h₀ | hc
  · norm_num at h₀
  · have hc' := hc 0 1
    norm_num at hc'

-- In the singleton case the key vector is always constant.
example (z b : Fin 1 → ℝ) (a : ℝ) :
    softmax (fun i => z i - a * b i) = softmax z :=
  (softmax_rankOne_penalty_eq_iff z b a).2 (Or.inr (fun j k => congrArg b (Subsingleton.elim j k)))

-- Tied maxima are allowed; this denominator is exactly the upper bound.
example : (∑ _j : Fin 2, exp ((7 : ℝ) - 7)) = 2 := by norm_num

-- Contrast the joint reindexing theorem with the fixed-slot positional counterexample.
#check row_attentionPool_reindex
#check positional_penalty_not_equivariant

#print axioms AuditoriaUsuario.softmax_reindex
#print axioms AuditoriaUsuario.rowSoftmax_reindex
#print axioms AuditoriaUsuario.rankOne_penalty_rank_le_one
#print axioms AuditoriaUsuario.softmax_rankOne_penalty_eq_iff
#print axioms AuditoriaUsuario.all_rowsSoftmax_rankOne_penalty_eq_iff
#print axioms AuditoriaUsuario.softmax_sub_constant
#print axioms AuditoriaUsuario.exists_logit_max
#print axioms AuditoriaUsuario.stabilized_exp_bounds
#print axioms AuditoriaUsuario.stabilized_denom_bounds
#print axioms AuditoriaUsuario.positional_penalty_not_equivariant
#print axioms AuditoriaUsuario.attentionPool_reindex
#print axioms AuditoriaUsuario.row_attentionPool_reindex
#print axioms AuditoriaUsuario.stabilized_softmax_formula

-- It is the softmax, not the matrix, that loses a nonzero constant row.
example : Matrix.vecMulVec (fun _ : Fin 1 => (3 : ℝ)) (fun _ : Fin 2 => (2 : ℝ)) 0 0 = 6 := by
  norm_num [Matrix.vecMulVec]

-- Test actual weighted outputs as well as scores and probabilities.
example (v : Fin 3 → ℝ) (z : Fin 3 → ℝ) :
    attentionPool (fun j => z (Equiv.swap 0 1 j)) (fun j => v (Equiv.swap 0 1 j)) =
      attentionPool z v :=
  attentionPool_reindex (Equiv.swap 0 1) z v
