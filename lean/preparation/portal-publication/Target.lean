import Mathlib

def wishpool_target_prop : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    let plancherelPolynomial : Polynomial ℚ :=
      Finset.prod (Finset.range (m - 1)) fun j =>
        Polynomial.X + Polynomial.C (((j : ℚ) + 1 / 2) ^ 2)
    let beta : ℕ → ℚ := fun k => plancherelPolynomial.coeff k
    let half : ℚ := 1 / 2
    let normalization : ℚ := (-1 : ℚ) ^ m / (Nat.factorial (2 * m - 1) : ℚ)
    let sphereAnomaly : ℚ :=
      normalization *
        (Finset.sum (Finset.range m) fun k =>
          (-1 : ℚ) ^ k * beta k / ((k : ℚ) + 1) *
            (Polynomial.eval half (Polynomial.bernoulli (2 * k + 2)) +
              (2 * (k : ℚ) + 1) * half ^ (2 * k + 2))) +
        (if m = 1 then half else 0)
    let hyperbolicAnomaly : ℚ :=
      normalization / 2 *
        (Finset.sum (Finset.range m) fun k =>
          (-1 : ℚ) ^ (k + 1) * beta k / ((k : ℚ) + 1) *
            (half ^ (2 * k + 2) + (1 - half ^ (2 * k + 1)) * bernoulli (2 * k + 2)))
    hyperbolicAnomaly = sphereAnomaly / 2
