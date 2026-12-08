# Erdős Problem #782 (i) and (ii) (negative answers) from a uniform bound for points on curves of genus 5: Palomar snapshot

This branch is the snapshot submitted to the Palomar registry. The `main` branch holds the full release.

**Result.** `Challenge.lean` states, and `Solution.lean` proves, that a uniform bound for the integral points of the curves y_j² = x + s_j (j = 1, …, 4; distinct integers s_j) implies the negations of parts (i) and (ii) of Erdős Problem 782 in their formal-conjectures form (`Erdos782.erdos_782.parts.i`, `Erdos782.erdos_782.parts.ii`, commit 599cfdf). Axioms: propext, Classical.choice, Quot.sound.

**Proof.** Both parts reduce to the bound with four distinct shifts. The bound follows from the Bombieri–Lang conjecture by Caporaso, Harris and Mazur (J. Amer. Math. Soc. 10 (1997)); for part (ii) this is the observation of Cilleruelo and Granville (2007). Part (i) already has an unconditional negative answer: K. Kitamura, `KitaKen1/erdos782-square-quasiprogressions` (November 2026), which this proof does not use.

**Build.** Lean v4.37.0-rc1, Mathlib `31ce06ea`: `lake exe cache get && lake build`.

**License.** Apache-2.0 for the whole snapshot (`LICENSE`). Definitions and statements copied from formal-conjectures (Google DeepMind) are under its Apache-2.0 licence, as noted in each file.

Max Guillabert (CRX), 8 December 2026.
