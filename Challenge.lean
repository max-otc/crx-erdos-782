module

public import Mathlib

/-!
# Erdős Problem 782, parts (i) and (ii), negative answers

The definitions `Erdos782.ContainsQuasiProgression` and `Erdos782.hilbertCube` are copied verbatim
from formal-conjectures (https://github.com/google-deepmind/formal-conjectures, commit `80b5e12`,
Apache-2.0), file `FormalConjectures/ErdosProblems/782.lean`. `Erdos782.not_erdos_782_i` and
`Erdos782.not_erdos_782_ii` are the negations of `Erdos782.erdos_782.parts.i` and
`Erdos782.erdos_782.parts.ii` there, with the bodies verbatim.
-/

@[expose] public section

namespace Erdos782

/-- `ContainsQuasiProgression S C k` says that `S` contains a $k$-term quasi-progression of
diameter $C$: terms $x_1,\ldots,x_k\in S$ and a difference $d\geq 1$ with
$x_i+d\leq x_{i+1}\leq x_i+d+C$ for all $1\leq i<k$ (indexed from $0$ in Lean). The condition
$d\geq 1$ makes the terms strictly increasing, as in [BFS03]. -/
def ContainsQuasiProgression (S : Set ℕ) (C k : ℕ) : Prop :=
  ∃ (x : ℕ → ℕ) (d : ℕ), 0 < d ∧ (∀ i < k, x i ∈ S) ∧
    ∀ i, i + 1 < k → x i + d ≤ x (i + 1) ∧ x (i + 1) ≤ x i + d + C

/-- The Hilbert cube with presentation $(a_0; b_1,\ldots,b_d)$, that is,
$$a_0+\left\{ \sum_i \epsilon_ib_i : \epsilon_i\in \{0,1\}\right\}.$$
The index set of the sum is the set of $i$ with $\epsilon_i=1$. -/
def hilbertCube {d : ℕ} (a₀ : ℤ) (b : Fin d → ℤ) : Set ℤ :=
  {x | ∃ ε : Finset (Fin d), x = a₀ + ∑ i ∈ ε, b i}

/-- Part (i) of Erdős Problem 782 has a negative answer: for no $C > 0$ do the squares contain
quasi-progressions of diameter $C$ of every length. This is the negation of formal-conjectures
`Erdos782.erdos_782.parts.i`. -/
theorem not_erdos_782_i :
    ¬ ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, ContainsQuasiProgression {n : ℕ | IsSquare n} C k := by
  sorry

/-- Part (ii) of Erdős Problem 782 has a negative answer: the squares do not contain Hilbert cubes
with nonzero generators of every dimension. This is the negation of formal-conjectures
`Erdos782.erdos_782.parts.ii`. -/
theorem not_erdos_782_ii :
    ¬ ∀ d : ℕ, ∃ (a : ℤ) (b : Fin d → ℤ),
      (∀ i, b i ≠ 0) ∧ hilbertCube a b ⊆ {n : ℤ | IsSquare n} := by
  sorry

end Erdos782
