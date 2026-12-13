module

public import Definitions
public import GridVojta

/-!
# Proof of the theorems of `Challenge.lean`

`GridChart.obstruction` (`GridVojta.lean`) proves `Erdos885.GridObstruction`: one nonzero rational
polynomial vanishes on every 5 by 5 grid of rationals whose mixed differences are squares. Its
arithmetic input is the chart bound of openai/math (https://github.com/openai/math, commit
`0a7d702`), `Menu.bound_charge` applied to `Jacobian.integerJacobianBound` (`Access.lean`).
`Erdos885.grid_bound` turns it, by the Combinatorial Nullstellensatz, into a bound `B`: for finite
sets `X`, `Y` of integers with every `x + y` a square, `X` or `Y` has at most `B` elements.
`no_progressions` (part (i)) and `no_cubes` (part (ii)) derive the negative answers from this bound.
`Proof.md` gives the argument.
-/

@[expose] public section

namespace Erdos885

theorem grid_bound (H : GridObstruction) :
    ∃ B : ℕ, ∀ X Y : Finset ℤ, (∀ x ∈ X, ∀ y ∈ Y, IsSquare (x+y)) →
      X.card ≤ B ∨ Y.card ≤ B := by
  obtain ⟨P,hp,h⟩ := H
  refine ⟨P.totalDegree, ?_⟩
  intro X Y hs
  by_contra! hbig
  let f := fun n : ℤ => -(n : ℚ)
  let g := fun d : ℤ => (d : ℚ)
  have hi : Function.Injective f := fun a b he => Int.cast_injective (neg_injective he)
  have hj : Function.Injective g := Int.cast_injective
  let B : Label → Finset ℚ := Sum.elim (fun _ => X.image f) (fun _ => Y.image g)
  apply hp
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P B
  · intro i
    apply (P.degreeOf_le_totalDegree i).trans_lt
    cases i <;> simp [B, Finset.card_image_of_injective _ hi,
      Finset.card_image_of_injective _ hj, hbig.1, hbig.2]
  · intro z hz
    apply h
    intro i j
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (show z (.inl i) ∈ X.image f from hz _)
    obtain ⟨y,hy,he'⟩ := Finset.mem_image.mp (show z (.inr j) ∈ Y.image g from hz _)
    rw [← he, ← he']
    obtain ⟨m,hm⟩ := hs x hx y hy
    exact ⟨(m : ℚ), by unfold f g; rw [sub_neg_eq_add,add_comm]; exact_mod_cast hm⟩

end Erdos885

namespace Erdos782
open Finset

/-- A nonzero generator extends the attainable sums past one of their extrema. -/
lemma many_sums {d : ℕ} (a : ℤ) (b : Fin d → ℤ) (hb : ∀ i, b i ≠ 0)
    (S : Finset (Fin d)) : ∃ X : Finset ℤ, S.card < X.card ∧
      ∀ x ∈ X, ∃ ε ⊆ S, x = a + ∑ i ∈ ε, b i := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨{a}, by simp, ?_⟩
    intro x hx
    exact ⟨∅, Subset.rfl, by simpa using hx⟩
  | @insert i S hi ih =>
    obtain ⟨X,hc,hX⟩ := ih
    have hn := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hc)
    have hex : ∃ x ∈ X, x + b i ∉ X := by
      rcases lt_or_gt_of_ne (hb i) with h | h
      · refine ⟨X.min' hn, X.min'_mem hn, fun hmem => ?_⟩
        have := X.min'_le _ hmem
        omega
      · refine ⟨X.max' hn, X.max'_mem hn, fun hmem => ?_⟩
        have := X.le_max' _ hmem
        omega
    obtain ⟨x,hx,hnew⟩ := hex
    refine ⟨insert (x+b i) X, ?_, ?_⟩
    · rw [card_insert_of_notMem hi, card_insert_of_notMem hnew]
      omega
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · obtain ⟨ε,hε,h⟩ := hX x hx
      refine ⟨insert i ε, insert_subset_insert i hε, ?_⟩
      rw [sum_insert (fun he => hi (hε he)), h]
      ring
    · obtain ⟨ε,hε,h⟩ := hX y hy
      exact ⟨ε, hε.trans (subset_insert _ _), h⟩

theorem no_cubes (B : ℕ) (bound : ∀ X Y : Finset ℤ,
    (∀ x ∈ X, ∀ y ∈ Y, IsSquare (x+y)) → X.card ≤ B ∨ Y.card ≤ B) :
    ¬ (∀ d : ℕ, ∃ (a : ℤ) (b : Fin d → ℤ),
      (∀ i, b i ≠ 0) ∧ hilbertCube a b ⊆ {n : ℤ | IsSquare n}) := by
  intro cubes
  obtain ⟨a,b,hb,hs⟩ := cubes (B+B)
  obtain ⟨S,hS,he⟩ := exists_subset_card_eq
    (show B ≤ (univ : Finset (Fin (B+B))).card by simp)
  obtain ⟨X,hx,hX⟩ := many_sums a b hb S
  obtain ⟨Y,hy,hY⟩ := many_sums 0 b hb (univ \ S)
  rw [he] at hx
  rw [card_sdiff_of_subset hS, card_univ, Fintype.card_fin, he, Nat.add_sub_cancel] at hy
  apply (not_or.mpr ⟨hx.not_ge, hy.not_ge⟩)
  apply bound
  intro x h y k
  obtain ⟨ε,hε,rfl⟩ := hX x h
  obtain ⟨δ,hδ,rfl⟩ := hY y k
  refine hs ⟨ε ∪ δ, ?_⟩
  rw [sum_union (Disjoint.mono hε hδ disjoint_sdiff), zero_add, add_assoc]

theorem not_erdos_782_parts_ii (H : Erdos885.GridObstruction) :
    ¬ (∀ d : ℕ, ∃ (a : ℤ) (b : Fin d → ℤ),
      (∀ i, b i ≠ 0) ∧ hilbertCube a b ⊆ {n : ℤ | IsSquare n}) := by
  obtain ⟨B,hB⟩ := Erdos885.grid_bound H
  exact no_cubes B hB

end Erdos782

namespace Erdos782

theorem no_progressions
    (h : ∃ B : ℕ, ∀ X Y : Finset ℤ, (∀ x ∈ X, ∀ y ∈ Y, IsSquare (x+y)) →
      X.card ≤ B ∨ Y.card ≤ B) :
    ¬ (∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, ContainsQuasiProgression {n : ℕ | IsSquare n} C k) := by
  classical
  obtain ⟨B, hb⟩ := h
  rintro ⟨C, _, hall⟩
  let N := Fintype.card (Fin B → Fin (C+1)) * B + 1
  obtain ⟨x,d,hd,hx,hstep⟩ := hall (N+B)
  have inc : ∀ i j : ℕ, i < j → j < N+B → x i < x j := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      have h := (hstep j hj).1
      by_cases he : i = j
      · subst i; omega
      exact (ih (by omega) (by omega)).trans (by omega)
  have inj (i j : ℕ) (hi : i < N+B) (hj : j < N+B) (he : x i = x j) : i = j := by
    rcases lt_trichotomy i j with a|a|a
    · exact False.elim ((inc i j a hj).ne he)
    · exact a
    · exact False.elim ((inc j i a hi).ne he.symm)
  let sig : Fin N → Fin B → Fin (C+1) := fun i j =>
    ⟨x (i.val+j.val+1) - (x (i.val+j.val)+d), by
      have h := (hstep (i.val+j.val) (by omega)).2
      omega⟩
  obtain ⟨w, hw⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card sig
    (show Fintype.card (Fin B → Fin (C+1)) * B < Fintype.card (Fin N) by
      rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  let S := Finset.univ.filter (fun i : Fin N => sig i = w)
  change B < S.card at hw
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have offset (i : Fin N) (hi : i ∈ S) (j : ℕ) (hj : j ≤ B) :
      (x (i.val+j) : ℤ) - x i.val = (x (u.val+j) : ℤ) - x u.val := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hsig : sig i = sig u :=
        (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hu).2.symm
      have he := congrArg Fin.val (congrFun hsig ⟨j, by omega⟩)
      change x (i.val+j+1) - (x (i.val+j)+d) = x (u.val+j+1) - (x (u.val+j)+d) at he
      have ha := (hstep (i.val+j) (by omega)).1
      have hb := (hstep (u.val+j) (by omega)).1
      have ih' := ih (by omega)
      rw [← Nat.add_assoc, ← Nat.add_assoc]
      omega
  let f (i : Fin N) := (x i.val : ℤ)
  let g (j : Fin (B+1)) := (x (u.val+j.val) : ℤ) - x u.val
  have hf : Function.Injective f := by
    intro i j e
    apply Fin.ext
    exact inj _ _ (by omega) (by omega) (by simpa [f] using e)
  have hg : Function.Injective g := by
    intro i j e
    have he : x (u.val+i.val) = x (u.val+j.val) := by simpa [g] using e
    exact Fin.ext (Nat.add_left_cancel (inj _ _ (by omega) (by omega) he))
  have hs : ∀ a ∈ S.image f, ∀ b ∈ Finset.univ.image g, IsSquare (a+b) := by
    intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    have e := offset i hi j.val (by omega)
    obtain ⟨q,hq⟩ := hx (i.val+j.val) (by omega)
    refine ⟨(q : ℤ), ?_⟩
    unfold f g
    rw [← e, add_sub_cancel, hq, Nat.cast_mul]
  have bound := hb _ _ hs
  rw [Finset.card_image_of_injective _ hf, Finset.card_image_of_injective _ hg,
    Finset.card_univ, Fintype.card_fin] at bound
  omega

theorem not_erdos_782_parts_i (H : Erdos885.GridObstruction) :
    ¬ (∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, ContainsQuasiProgression {n : ℕ | IsSquare n} C k) :=
  no_progressions (Erdos885.grid_bound H)

end Erdos782

namespace Erdos782

/-- Part (i) of Erdős Problem 782 has a negative answer: for no $C > 0$ do the squares contain
quasi-progressions of diameter $C$ of every length. This is the negation of formal-conjectures
`Erdos782.erdos_782.parts.i`. -/
theorem not_erdos_782_i :
    ¬ ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, ContainsQuasiProgression {n : ℕ | IsSquare n} C k :=
  not_erdos_782_parts_i GridChart.obstruction

/-- Part (ii) of Erdős Problem 782 has a negative answer: the squares do not contain Hilbert cubes
with nonzero generators of every dimension. This is the negation of formal-conjectures
`Erdos782.erdos_782.parts.ii`. -/
theorem not_erdos_782_ii :
    ¬ ∀ d : ℕ, ∃ (a : ℤ) (b : Fin d → ℤ),
      (∀ i, b i ≠ 0) ∧ hilbertCube a b ⊆ {n : ℤ | IsSquare n} :=
  not_erdos_782_parts_ii GridChart.obstruction

end Erdos782
