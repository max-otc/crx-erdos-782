# Erdős Problem #782 (ii): negative answer

Lean 4 proof of the negative answer to part (ii) of Erdős Problem #782, with no hypothesis. `Erdos782.not_erdos_782_ii` is the negation of formal-conjectures `Erdos782.erdos_782.parts.ii` (commit `80b5e12`, `ErdosProblems/782.lean`), with the body verbatim. Version 1 (PALOMAR-2026-12-09-000017, commit `ac8b5d3`) derived the negative answers to parts (i) and (ii) from L. Alpöge's released `UniformBombieriLang.Statement`, taken as a hypothesis; this version has no hypothesis.

**Statement.** (ii) The squares do not contain Hilbert cubes with nonzero generators of every dimension.

**Not claimed.** The files also prove `Erdos782.not_erdos_782_i`, the negative answer to part (i): for no C > 0 do the squares contain quasi-progressions of diameter C of every length. K. Kitamura's Lean proof of part (i) (`KitaKen1/erdos782-square-quasiprogressions`, 20 November 2026) is prior work and is not used here. `comparator.json` compares part (ii) only.

**Proof.** `GridChart.obstruction` shows that one nonzero rational polynomial in ten variables vanishes on every 5 by 5 grid of rationals whose mixed differences are squares. `Erdos885.grid_bound` turns this, by the Combinatorial Nullstellensatz, into a bound B: for finite sets X, Y of integers with every x + y a square, X or Y has at most B elements. `no_cubes` derives the negative answer to part (ii) from this bound; `no_progressions` derives part (i). `Proof.md` gives the argument.

**Credit.** The rational Jacobian estimate is OpenAI's: `Jacobian.integerJacobianBound` and `Menu.bound_charge` from the [openai/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) Vojta development (commit `0a7d702`). `Access.lean` applies the bound through `import all`. For part (ii), Cilleruelo and Granville (2007) observed that the Bombieri–Lang conjecture gives a negative answer.

**Files.** `Challenge.lean` (statements), `Definitions.lean` (the formal-conjectures definitions, with the imports of `Challenge.lean`), `Solution.lean` and `Grid*.lean` (proof), `Access.lean`, and `OAI/` (the 521 files of the openai/math import closure, with `OAI/SHA256SUMS` and `OAI/LICENSE`; `OAI/PATCHES.md` lists four proof-only changes for Mathlib renames).

**Axioms.** `Erdos782.not_erdos_782_ii` depends on propext, Classical.choice and Quot.sound.

**Build.** Lean v4.35.0-rc2, Mathlib `065356127b1d`: `lake exe cache get && lake build`.

**License.** Apache-2.0. The files under `OAI/` are from openai/math, Apache-2.0 (`OAI/LICENSE`). The definitions and the statements come from formal-conjectures, Apache-2.0.

AI systems (Claude, Anthropic; GPT, OpenAI) wrote the Lean proof in a research process run by CRX. No human mathematician has yet checked the proofs. Max Guillabert (CRX), 12 December 2026.
