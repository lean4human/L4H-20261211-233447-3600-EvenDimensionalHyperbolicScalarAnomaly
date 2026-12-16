import Target

open Finset Polynomial

private theorem bernoulliHalf (n : ℕ) :
    (Polynomial.bernoulli n).eval (1 / 2 : ℚ) =
      (2 / (2 : ℚ)^n - 1) * _root_.bernoulli n := by
  apply Rat.cast_injective (α := ℝ)
  push_cast
  change (algebraMap ℚ ℝ) ((Polynomial.bernoulli n).eval (1/2)) = _
  rw [← Polynomial.eval_map_apply (algebraMap ℚ ℝ)]
  simpa [bernoulliFun, one_div] using bernoulliFun_eval_half n

private theorem two_div_pow_succ (n : ℕ) :
    (2 : ℚ) / 2^(n+1) = (1/2)^n := by
  rw [pow_succ, div_pow, one_pow]
  field_simp

private noncomputable def sphereTerm (b : ℚ) (k : ℕ) : ℚ :=
  (-1 : ℚ)^k * b / ((k : ℚ)+1) *
    ((Polynomial.bernoulli (2*k+2)).eval (1/2) +
      (2 * (k : ℚ) + 1) * (1/2)^ (2*k+2))

private noncomputable def hyperbolicTerm (b : ℚ) (k : ℕ) : ℚ :=
  (-1 : ℚ)^(k+1) * b / ((k : ℚ)+1) *
    ((1/2)^(2*k+2) + (1 - (1/2)^(2*k+1)) * _root_.bernoulli (2*k+2))

private theorem power_relation (k : ℕ) :
    (-1 : ℚ)^k * (1/2)^(2*k+2) = (1/4) * (-1/4 : ℚ)^k := by
  rw [pow_add (1/2 : ℚ), pow_mul, ← mul_assoc, ← mul_pow]
  norm_num [mul_comm]

private theorem term_difference (b : ℚ) (k : ℕ) :
    sphereTerm b k - hyperbolicTerm b k = (1/2) * (b * (-1/4 : ℚ)^k) := by
  unfold sphereTerm hyperbolicTerm
  rw [bernoulliHalf, show 2*k+2 = (2*k+1)+1 by omega,
    two_div_pow_succ, pow_succ (-1 : ℚ) k]
  have hk : (k : ℚ) + 1 ≠ 0 := by positivity
  calc
    _ = 2 * b * ((-1 : ℚ)^k * (1/2)^(2*k+2)) := by
      field_simp
      ring
    _ = _ := by rw [power_relation]; ring

theorem wishpool_solution : wishpool_target_prop := by
  intro m hm
  let P : ℚ[X] := ∏ j ∈ range (m-1), (X + C (((j : ℚ) + 1/2)^2))
  let N : ℚ := (-1 : ℚ)^m / (Nat.factorial (2*m-1) : ℚ)
  let correction : ℚ := if m=1 then 1/2 else 0
  let S := ∑ k ∈ range m, sphereTerm (P.coeff k) k
  let H := ∑ k ∈ range m, hyperbolicTerm (P.coeff k) k
  change N / 2 * H = (N*S + correction)/2
  have deg : P.natDegree < m := by
    have hdeg := Polynomial.natDegree_prod_le (range (m-1))
      (fun j => (X + C (((j : ℚ) + 1/2)^2) : ℚ[X]))
    have hbound : P.natDegree ≤ m-1 := by
      refine hdeg.trans_eq ?_
      calc
        _ = ∑ _ ∈ range (m-1), (1 : ℕ) :=
          Finset.sum_congr rfl (fun _ _ => natDegree_X_add_C _)
        _ = _ := by simp
    omega
  have diff : S - H = (1/2) * P.eval (-1/4) := by
    unfold S H
    rw [← Finset.sum_sub_distrib]
    simp_rw [term_difference]
    rw [← Finset.mul_sum, ← Polynomial.eval_eq_sum_range' deg]
  have vanishes : N * ((1/2) * P.eval (-1/4)) + correction = 0 := by
    by_cases h : m = 1
    · subst m
      norm_num [N, P, correction]
    · have hmember : 0 ∈ range (m-1) := by simp; omega
      have evalZero : P.eval (-1/4) = 0 := by
        unfold P
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero hmember (by norm_num)
      simp [evalZero, correction, h]
  have product := congrArg (fun x : ℚ => N * x) diff
  change N * (S - H) = N * ((1/2) * P.eval (-1/4)) at product
  rw [mul_sub] at product
  linarith [product, vanishes]
