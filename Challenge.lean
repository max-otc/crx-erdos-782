module

public import Mathlib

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

The text from the first `set_option` to `end UniformBombieriLang` is copied byte for byte from his file
`UniformBombieriLang.lean`
(SHA-256 `67d4daeeba9253703487c9841615dcdecb04a47f4baf911fb9728593e371ede4`), with two changes: this module header replaces `import Mathlib`, and his closing
declaration `theorem statement : Statement := sorry` is omitted. The definitions and statements copied
from formal-conjectures (`FormalConjectures/ErdosProblems/782.lean`) are verbatim; each theorem is named after its formal-conjectures
statement, with the suffix `_of_statement`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace UniformBombieriLang

noncomputable section

namespace DynamicalSetting

open MvPolynomial Filter Topology

section basics

variable {k : Type} [Field k] {ι : Type}

def Closed (U Z : Set (ι → k)) : Prop := ∃ T : Set (MvPolynomial ι k), Z = {x ∈ U | ∀ A ∈ T, eval x A = 0}

def Irred (U Z : Set (ι → k)) : Prop :=
  Closed U Z ∧ Z.Nonempty ∧ ∀ A B : MvPolynomial ι k, (∀ x ∈ Z, eval x (A * B) = 0) →
    (∀ x ∈ Z, eval x A = 0) ∨ ∀ x ∈ Z, eval x B = 0

end basics

end DynamicalSetting

end

noncomputable section

namespace BirationalTypes

open MvPolynomial DynamicalSetting

section forms

variable (k K : Type) [Field k] [Field K] [Algebra k K]

variable {k K} in
def Regular {n : ℕ} (D : Fin n → Derivation k K K) (m : ℕ) (g : K) : Prop :=
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
    ∃ (a : O) (u : Fin n → O), g = a * (Matrix.of fun i j => D i (u j)).det ^ m

def GeneralType : Prop := (⊤ : IntermediateField k K).FG ∧
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K), IsTranscendenceBasis k z ∧
    (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ g ≠ 0 ∧ Regular D m g ∧ ∀ i, Regular D m (g * z i)

end forms

end BirationalTypes

end

noncomputable section

namespace UniformBounds.GeneralPosition

open MvPolynomial IntermediateField DynamicalSetting BirationalTypes

section

variable {k : Type} [Field k] {N : ℕ}

def CutOutInWeight (δ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ T : Set (MvPolynomial (Fin N) k), (∀ A ∈ T, A.totalDegree ≤ δ) ∧ X = {x | ∀ A ∈ T, eval x A = 0}

def Dominates (δ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin N → L) (a : Fin δ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k)
    (W : IntermediateField k L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ i, (a i).totalDegree ≤ δ) ∧ b.totalDegree ≤ δ ∧
    W = adjoin k (Set.range fun i => aeval ξ (a i) / aeval ξ b) ∧ W ≠ ⊥ ∧ GeneralType k W

def points (K : Set k) (X : Set (Fin N → k)) : Set (Fin N → k) := {x ∈ X | ∀ i, x i ∈ K}

end

end UniformBounds.GeneralPosition

end

namespace UniformPoints.PointBounds

open MvPolynomial IntermediateField DynamicalSetting BirationalTypes UniformBounds.GeneralPosition Set

def Uniformly (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → Set k → Set (Fin N → k) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ), N ≤ σ → ∀ t : Set k, AlgebraicIndepOn ℚ id t →
    ∀ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ σ → ∀ X : Set (Fin N → k), CutOutInWeight σ X → p (ack 23 (σ + 1)) (K : Set k) X

def Uniform : Prop := Uniformly fun B K X => (∃ e, Dominates e X) → ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ points K X, eval x P = 0

def Lang : Prop := Uniformly fun B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred X Z ∧ CutOutInWeight B Z ∧ ∀ e, ¬ Dominates e Z

def Count : Prop := Uniformly fun {k _ N} B K X => (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → GeneralType k (adjoin k (range ξ))) → (points K X).encard ≤ B

end UniformPoints.PointBounds

def Statement : Prop :=
  UniformPoints.PointBounds.Uniform ∧ UniformPoints.PointBounds.Lang ∧ UniformPoints.PointBounds.Count

end UniformBombieriLang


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
