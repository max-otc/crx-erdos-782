module

public import AbcCond.Erdos782
public import AbcCond.FourSquaresUBL

@[expose] public section

/-!
# Erdős Problem 782 from the uniform Bombieri–Lang statement

`erdos_782_of_uniformBombieriLang` proves the negation of both formal-conjectures statements
`Erdos782.erdos_782.parts.i` and `Erdos782.erdos_782.parts.ii` (copied verbatim as
`AbcCond.Erdos782.FC_parts_i` and `FC_parts_ii`) from `UniformBombieriLang.Statement`, stated by
L. Alpöge.

`uniformShiftedSquares4_of_uniformBombieriLang` gives `UniformShiftedSquares4` with
`B = ack 23 6`: integers `x` with every `x + s_j` a square are rationals with the same property,
and `FourSquaresUBL.card_le_of_uniformBombieriLang` bounds those.
-/

namespace AbcCond.Erdos782UBL

open AbcCond.Erdos782

/-- `UniformShiftedSquares4` from the uniform Bombieri–Lang statement, with `B = ack 23 6`. -/
theorem uniformShiftedSquares4_of_uniformBombieriLang (h : UniformBombieriLang.Statement) :
    UniformShiftedSquares4 := by
  refine ⟨ack 23 6, fun s hs X hX => ?_⟩
  have hcard := FourSquaresUBL.card_le_of_uniformBombieriLang h (fun j => (s j : ℚ))
    (Int.cast_injective.comp hs) (X.image fun x : ℤ => (x : ℚ)) (by
      intro y hy j
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨r, hr⟩ := hX x hx j
      exact ⟨r, by exact_mod_cast hr⟩)
  rwa [Finset.card_image_of_injective _ Int.cast_injective] at hcard

/-- Both parts of Erdős Problem 782 have a negative answer under the uniform Bombieri–Lang
statement. -/
theorem erdos_782_of_uniformBombieriLang (h : UniformBombieriLang.Statement) :
    ¬ FC_parts_i ∧ ¬ FC_parts_ii :=
  erdos_782_of_uniform (uniformShiftedSquares4_of_uniformBombieriLang h)

/-- The same from `UniformBombieriLang.statement`; its proof is not released (`sorryAx`). -/
theorem erdos_782 : ¬ FC_parts_i ∧ ¬ FC_parts_ii :=
  erdos_782_of_uniformBombieriLang UniformBombieriLang.statement

end AbcCond.Erdos782UBL
