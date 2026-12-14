# Erdős Problem #782 (i) and (ii): negative answers

Lean 4 proof of negative answers to both parts of Erdős Problem #782, with no hypothesis. `Erdos782.not_erdos_782_i` and `Erdos782.not_erdos_782_ii` are the negations of formal-conjectures `Erdos782.erdos_782.parts.i` and `Erdos782.erdos_782.parts.ii` (commit `80b5e12`, `ErdosProblems/782.lean`), with the bodies verbatim. Version 1 (PALOMAR-2026-12-09-000017, commit `ac8b5d3`) derived the negative answers from L. Alpöge's released `UniformBombieriLang.Statement`, taken as a hypothesis; this version has no hypothesis.

**Statements.** (i) For no C > 0 do the squares contain quasi-progressions of diameter C of every length. (ii) The squares do not contain Hilbert cubes with nonzero generators of every dimension.

**Proof.** `GridChart.obstruction` shows that one nonzero rational polynomial in ten variables vanishes on every 5 by 5 grid of rationals whose mixed differences are squares. `Erdos885.grid_bound` turns this, by the Combinatorial Nullstellensatz, into a bound B: for finite sets X, Y of integers with every x + y a square, X or Y has at most B elements. `no_progressions` (part (i)) and `no_cubes` (part (ii)) derive the negative answers from this bound. `Proof.md` gives the argument.

**Credit.** The rational Jacobian estimate is OpenAI's: `Jacobian.integerJacobianBound` and `Menu.bound_charge` from the [openai/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) Vojta development (commit `0a7d702`). `Access.lean` applies the bound through `import all`. Part (i) already has an unconditional negative answer with a Lean proof: K. Kitamura, `KitaKen1/erdos782-square-quasiprogressions` (20 November 2026), not used here. For part (ii), Cilleruelo and Granville (2007) observed that the Bombieri–Lang conjecture gives a negative answer. An earlier written proof, public before this Lean proof: peilinliu66-dev, *Quasi-progressions and Hilbert cubes in a finite union of rational square classes* ([number-theory-notes `550a62e`](https://github.com/peilinliu66-dev/number-theory-notes/blob/550a62e60cbfd12c7ab0c0f00f410b7700b7febb/JSP-000642.md), 12 December 2026); not used here.

**Files.** `Challenge.lean` (statements), `Definitions.lean` (the formal-conjectures definitions, with the imports of `Challenge.lean`), `Solution.lean` and `Grid*.lean` (proof), `Access.lean`, and `OAI/` (the 521 files of the openai/math import closure, unchanged, with `OAI/SHA256SUMS` and `OAI/LICENSE`).

**Axioms.** Both theorems depend on propext, Classical.choice and Quot.sound.

**Build.** Lean v4.35.0-rc2, Mathlib `065356127b1d`: `lake exe cache get && lake build`.

**License.** Apache-2.0. The files under `OAI/` are from openai/math, Apache-2.0 (`OAI/LICENSE`). The definitions and the statements come from formal-conjectures, Apache-2.0.

AI systems (Claude, Anthropic; GPT, OpenAI) wrote the Lean proof in a research process run by CRX. No human mathematician has yet checked the proofs. Max Guillabert (CRX), 12 December 2026.
