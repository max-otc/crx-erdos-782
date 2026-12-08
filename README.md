# Erdős Problem #782 (i) and (ii) from L. Alpöge's uniform Bombieri–Lang statement

**Credit.** Part (i) already has an unconditional negative answer with a Lean proof: K. Kitamura, `KitaKen1/erdos782-square-quasiprogressions` (20 November 2026). For part (ii), Cilleruelo and Granville (2007) observed that uniform bounds for rational points on curves, which Caporaso, Harris and Mazur derive from the Bombieri–Lang conjecture, give a negative answer. This repository follows their route with four shifts and adds a Lean 4 proof of the negative answer to both parts from Alpöge's statement.

**Statements.** Parts (i) and (ii) of Erdős Problem #782, copied verbatim from formal-conjectures (`ErdosProblems/782.lean`) as `FC_parts_i` and `FC_parts_ii` (`AbcCond/Erdos782.lean`). The Lean proves `¬ FC_parts_i ∧ ¬ FC_parts_ii`.

**Hypothesis.** `UniformBombieriLang.Statement`, released by L. Alpöge on 7 December 2026 (`Alpoge/`, fetched by `fetch-alpoge.sh` and checked by SHA-256; its proof is not yet released). Only its `Count` part is used.

**Method.** Both parts reduce to a uniform bound on the integers `x` for which every `x + s_j` is a square, with four distinct shifts `s_j`. These `x` give rational points on `{y_j² = x + s_j}` in `ℂ⁵`. `AbcCond/FourSquaresUBL.lean` checks the *general type* condition of `Count` directly. The derivation `d/dy₀` extends from `ℂ(y₀)` to the function field, and the forms `1/(y₁y₂y₃)` and `y₀/(y₁y₂y₃)` are regular at every valuation ring that contains `ℂ`. No genus is computed. The count is at most `ack 23 6`.

**Theorems** (namespace `AbcCond.Erdos782UBL`):

| Theorem | Statement | Axioms |
|---|---|---|
| `uniformShiftedSquares4_of_uniformBombieriLang` | `UniformBombieriLang.Statement → UniformShiftedSquares4` | propext, Classical.choice, Quot.sound |
| `erdos_782_of_uniformBombieriLang` | `UniformBombieriLang.Statement → ¬ FC_parts_i ∧ ¬ FC_parts_ii` | propext, Classical.choice, Quot.sound |
| `erdos_782` | the same from Alpöge's statement | also `sorryAx` until his proof is released |

**Build.** Lean v4.37.0-rc1, Mathlib `31ce06ea`: `./fetch-alpoge.sh && lake exe cache get && lake build`.

**License.** Apache-2.0 for `AbcCond/`. The files in `Alpoge/` belong to their author (`Alpoge/SOURCE.md`).

Max Guillabert (CRX), 8 December 2026.
