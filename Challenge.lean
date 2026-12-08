module

public import Mathlib

/-!
# Erdős Problem 782, parts (i) and (ii) (negative answers), from a uniform bound for points on curves of genus 5

Each theorem in this file proves a statement of formal-conjectures
(https://github.com/google-deepmind/formal-conjectures, commit `599cfdf`) from a hypothesis.

The hypothesis is a uniform bound: there is `B` such that for all distinct integers `s₁, …, s₄`, at
most `B` integers `x` make every `x + sⱼ` a square. These `x` are integral points of the curve
`yⱼ ^ 2 = x + sⱼ` (`j = 1, …, 4`) of genus 5, so the bound follows from the Bombieri–Lang conjecture by
Caporaso, Harris and Mazur (J. Amer. Math. Soc. 10 (1997)); for part (ii) this is the observation of
Cilleruelo and Granville (2007). It is open.

The definitions `Erdos782.ContainsQuasiProgression` and `Erdos782.hilbertCube` and the formal-conjectures statements are copied verbatim from
formal-conjectures (Apache-2.0), files `FormalConjectures/ErdosProblems/782.lean`, with the same names. The hypothesis is written out in
each theorem.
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
quasi-progressions of diameter $C$ of every length.

The conclusion is the negation of formal-conjectures `Erdos782.erdos_782.parts.i`, whose statement is copied verbatim; the hypothesis is described in the module documentation. -/
theorem not_erdos_782.parts.i_of_uniformShiftedSquares4
    (hu : ∃ B : ℕ, ∀ s : Fin 4 → ℤ, Function.Injective s →
      ∀ X : Finset ℤ, (∀ x ∈ X, ∀ j, IsSquare (x + s j)) → X.card ≤ B) :
    ¬ ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, ContainsQuasiProgression {n : ℕ | IsSquare n} C k :=
  sorry

/-- Part (ii) of Erdős Problem 782 has a negative answer: the squares do not contain Hilbert cubes
with nonzero generators of every dimension.

The conclusion is the negation of formal-conjectures `Erdos782.erdos_782.parts.ii`, whose statement is copied verbatim; the hypothesis is described in the module documentation. -/
theorem not_erdos_782.parts.ii_of_uniformShiftedSquares4
    (hu : ∃ B : ℕ, ∀ s : Fin 4 → ℤ, Function.Injective s →
      ∀ X : Finset ℤ, (∀ x ∈ X, ∀ j, IsSquare (x + s j)) → X.card ≤ B) :
    ¬ ∀ d : ℕ, ∃ (a : ℤ) (b : Fin d → ℤ),
      (∀ i, b i ≠ 0) ∧ hilbertCube a b ⊆ {n : ℤ | IsSquare n} :=
  sorry

end Erdos782
