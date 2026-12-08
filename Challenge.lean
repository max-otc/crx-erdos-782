module

public import Mathlib
public import Alpoge.UniformBombieriLang

/-!
# Erdős Problem 782, parts (i) and (ii) (negative answers), from L. Alpöge's uniform Bombieri–Lang statement

L. Alpöge released Lean statements of results he announced, without their proofs, on 7 December 2026
(https://alpo.ge/statements_only.tar.gz). Each theorem in this file proves an implication from one of
those statements, `UniformBombieriLang.Statement`, to statements of formal-conjectures
(https://github.com/google-deepmind/formal-conjectures, commit `599cfdf`). No theorem proves
`UniformBombieriLang.Statement`: it is a hypothesis of each theorem.

`UniformBombieriLang.Statement` is a uniform form of the Bombieri–Lang conjecture in three parts
(`Uniform`, `Lang`, `Count`). The proofs use only `Count`: let `k` be algebraically closed of
characteristic zero, `N ≤ σ`, `t ⊆ k` algebraically independent over `ℚ`, `K ⊆ k` a field of degree
at most `σ` over `ℚ(t)`, and `X ⊆ k^N` the zero set of polynomials of total degree at most `σ`. If
every point of `X`, over every extension field of `k`, generates a field of general type over `k`
(`BirationalTypes.GeneralType`), then `X` has at most `ack 23 (σ + 1)` points with all coordinates
in `K` (`ack` is the Ackermann function).

`UniformBombieriLang.Statement` is imported, with the definitions it uses, from `Alpoge/UniformBombieriLang.lean`: his file
`UniformBombieriLang.lean` (SHA-256 `67d4daeeba9253703487c9841615dcdecb04a47f4baf911fb9728593e371ede4`) with the module header. The file is not part of this
repository; `fetch-alpoge.sh` downloads it and checks the hash. The definitions and statements copied
from formal-conjectures (`FormalConjectures/ErdosProblems/782.lean`) are verbatim; each theorem is named after its formal-conjectures
statement, with the suffix `_of_statement`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3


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

The conclusion is the negation of formal-conjectures `Erdos782.erdos_782.parts.i`, whose statement is copied verbatim; the hypothesis is
`UniformBombieriLang.Statement`. -/
theorem not_erdos_782.parts.i_of_statement (h : UniformBombieriLang.Statement) :
    ¬ ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, ContainsQuasiProgression {n : ℕ | IsSquare n} C k :=
  sorry

/-- Part (ii) of Erdős Problem 782 has a negative answer: the squares do not contain Hilbert cubes
with nonzero generators of every dimension.

The conclusion is the negation of formal-conjectures `Erdos782.erdos_782.parts.ii`, whose statement is copied verbatim; the hypothesis is
`UniformBombieriLang.Statement`. -/
theorem not_erdos_782.parts.ii_of_statement (h : UniformBombieriLang.Statement) :
    ¬ ∀ d : ℕ, ∃ (a : ℤ) (b : Fin d → ℤ),
      (∀ i, b i ≠ 0) ∧ hilbertCube a b ⊆ {n : ℤ | IsSquare n} :=
  sorry

end Erdos782
