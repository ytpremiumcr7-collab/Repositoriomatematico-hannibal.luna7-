import MathAudit

open AuditoriaUsuario Real Finset

example : deriv spinEntropy 0 = 0 := by
  rw [(spinEntropy_hasDerivAt 0 (by norm_num) (by norm_num)).deriv]
  norm_num [spinEntropySlope]

example : deriv spinEntropy (1 / 2) ≠ 0 := by
  rw [spinEntropy_deriv_ne_zero_iff _ (by norm_num) (by norm_num)]
  norm_num

-- A nonuniform pair of marginals can have zero derivative along a state path.
example :
    deriv (fun t => meanFieldEntropy (fun i : Fin 2 => (1 / 2 : ℝ) + t * (![1, -1] i))) 0 =
      0 := by
  rw [meanFieldEntropy_directional _ _ (fun _ => by norm_num)]
  simp [Fin.sum_univ_two]

noncomputable def examplePairLogits (j : Fin 2) (k : Fin 2) : ℝ :=
  if j = 0 then 0 else binaryLogits k

example (z : Fin 2 → ℝ) (lamH : ℝ) (h : lamH ≠ 0) :
    pairEntropyAttention z examplePairLogits lamH ≠ softmax z := by
  apply (r64a_pair_entropy_not_cancels_iff _ _ _).2
  refine ⟨h, 0, 1, ?_⟩
  have h0 : pairEntropy examplePairLogits 0 = log 2 := by
    unfold pairEntropy examplePairLogits
    exact entropy_softmax_fin_two_uniform
  have h1 : pairEntropy examplePairLogits 1 < log 2 := by
    unfold pairEntropy examplePairLogits
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [ite_eq_right hne]
    exact entropy_softmax_fin_two_nonuniform
  rw [h0]
  exact (ne_of_lt h1).symm

example (z : Fin 2 → ℝ) : pairEntropyAttention z examplePairLogits 0 = softmax z :=
  (r64a_pair_entropy_cancels_iff _ _ _).2 (Or.inl rfl)

#print axioms spinEntropy_eq
#print axioms spinEntropy_endpoints
#print axioms spinEntropy_not_differentiable_endpoints
#print axioms spinEntropy_hasDerivAt
#print axioms spinEntropySlope_zero_iff
#print axioms spinEntropy_deriv_ne_zero_iff
#print axioms meanFieldEntropy_path_hasDerivAt
#print axioms meanFieldEntropy_directional
#print axioms meanFieldEntropy_stationary_iff
#print axioms r64a_pair_entropy_cancels_iff
#print axioms r64a_pair_entropy_not_cancels_iff
#print axioms pairEntropyAttention_odds
#print axioms pairEntropyAttention_single_channel
#print axioms entropy_softmax_reindex_pair
#print axioms pairEntropyAttention_cancel_of_reordered_channels
