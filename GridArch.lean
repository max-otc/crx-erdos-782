module

public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Choose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Tactic.Convert
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.AtTopBot.Finite
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.Order.Filter.Ultrafilter.Defs

@[expose] public section

/-!
# Projective distances at a place of ℚ

`GridArch.delta` is the logarithmic distance of two points of the projective line at an absolute
value of ℚ. `GridArch.gain` bounds `250 Σ M - 104 Σ mixed + 5 Σ same` from below for distances on
ten labels that satisfy the chordal triangle inequality up to a constant (`Proof.md`, Infinite place).
-/

noncomputable section
namespace GridArch

abbrev x (i : Fin 5) : Fin 10 := i.castAdd 5
abbrev y (i : Fin 5) : Fin 10 := Fin.natAdd 5 i

def mixed (d : Fin 10 → Fin 10 → ℝ) := ∑ i : Fin 5, ∑ j : Fin 5, d (x i) (y j)

def same (d : Fin 10 → Fin 10 → ℝ) :=
  ∑ i : Fin 5, ∑ j ∈ Finset.Iio i, (d (x i) (x j) + d (y i) (y j))

private lemma add_max_min (a b : ℝ) : a + b = max a b + min a b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h, add_comm]
  · rw [max_eq_left h, min_eq_right h]

private lemma max_step {a b c K : ℝ} (ha : min a c ≤ K) (hb : min b c ≤ K) :
    min (max a b) c ≤ K := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

private lemma row_bound (a b c d e N A B C : ℝ)
    (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) (hd : d ≤ N) (he : e ≤ N)
    (hab : min a b ≤ C) (hac : min a c ≤ C) (hbc : min b c ≤ C)
    (had : min a d ≤ A + C) (hbd : min b d ≤ A + C) (hcd : min c d ≤ A + C)
    (hae : min a e ≤ B + C) (hbe : min b e ≤ B + C) (hce : min c e ≤ B + C)
    (hde : min d e ≤ B + C) :
    7 * (a + b + c + d + e) ≤ 15 * N + 3 * (A + B) + 20 * C := by
  let p := max a b
  let q := max p c
  let r := max q d
  have hp : min p c ≤ C := max_step hac hbc
  have hq : min q d ≤ A + C := max_step (max_step had hbd) hcd
  have hr : min r e ≤ B + C := max_step (max_step (max_step hae hbe) hce) hde
  have hq' : min q d ≤ N := (min_le_right _ _).trans hd
  have hr' : min r e ≤ N := (min_le_right _ _).trans he
  have hm : max r e ≤ N := max_le (max_le (max_le (max_le ha hb) hc) hd) he
  have h₁ : a + b = p + min a b := add_max_min a b
  have h₂ : p + c = q + min p c := add_max_min p c
  have h₃ : q + d = r + min q d := add_max_min q d
  linarith only [hab, hp, hq, hr, hq', hr', hm, h₁, h₂, h₃, add_max_min r e]

variable (d : Fin 10 → Fin 10 → ℝ) (M : Fin 10 → ℝ) (C : ℝ)

/-- A running maximum on the three anchors and the two remaining x labels. -/
theorem mixed_bound
    (sym : ∀ i j, d i j = d j i)
    (tri : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → min (d i k) (d j k) ≤ d i j + C)
    (anc : d 0 1 = 0 ∧ d 0 2 = 0 ∧ d 1 2 = 0)
    (hn : ∀ i, 0 ≤ M i) (hm : ∀ i k, k < i → d i k ≤ M i) :
    7 * mixed d ≤ 15 * (∑ i, M i) + 100 * C := by
  have hx (i j : Fin 5) : x i < y j := by
    change i.val < 5 + j.val
    omega
  have h (j : Fin 5) :
      7 * (∑ i : Fin 5, d (x i) (y j)) ≤
        15 * M (y j) + 3 * (M 3 + M 4) + 20 * C := by
    have upper (i : Fin 5) : d (x i) (y j) ≤ M (y j) := by
      rw [sym]
      exact hm _ _ (hx i j)
    have t (i k : Fin 5) (hik : i < k) :
        min (d (x i) (y j)) (d (x k) (y j)) ≤ d (x i) (x k) + C :=
      tri _ _ _ (ne_of_lt (show x i < x k from hik)) (hx i j).ne (hx k j).ne
    have t' (i k : Fin 5) (hik : i < k) :
        min (d (x i) (y j)) (d (x k) (y j)) ≤ M (x k) + C := by
      apply (t i k hik).trans
      rw [sym (x i) (x k)]
      exact add_le_add (hm _ _ (show x i < x k from hik)) le_rfl
    rw [Fin.sum_univ_five]
    refine row_bound _ _ _ _ _ _ _ _ _ (upper _) (upper _) (upper _) (upper _) (upper _)
      ?_ ?_ ?_ (t' 0 3 (by decide)) (t' 1 3 (by decide)) (t' 2 3 (by decide))
      (t' 0 4 (by decide)) (t' 1 4 (by decide)) (t' 2 4 (by decide)) (t' 3 4 (by decide))
    · exact (t 0 1 (by decide)).trans_eq ((congrArg (· + C) anc.1).trans (zero_add C))
    · exact (t 0 2 (by decide)).trans_eq ((congrArg (· + C) anc.2.1).trans (zero_add C))
    · exact (t 1 2 (by decide)).trans_eq ((congrArg (· + C) anc.2.2).trans (zero_add C))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.sum_const] at hs
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hs
  have hex : (∑ i, M i) = (∑ i : Fin 5, M (x i)) + ∑ i : Fin 5, M (y i) :=
    Fin.sum_univ_add (a := 5) (b := 5) M
  rw [Fin.sum_univ_five] at hex
  change (∑ i, M i) = M 0 + M 1 + M 2 + M 3 + M 4 + ∑ i : Fin 5, M (y i) at hex
  unfold mixed
  rw [Finset.sum_comm]
  linarith only [hs, hex, hn 0, hn 1, hn 2]

theorem gain
    (hc : 0 ≤ C) (lo : ∀ i j, i ≠ j → -C ≤ d i j)
    (sym : ∀ i j, d i j = d j i)
    (tri : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → min (d i k) (d j k) ≤ d i j + C)
    (anc : d 0 1 = 0 ∧ d 0 2 = 0 ∧ d 1 2 = 0)
    (hn : ∀ i, 0 ≤ M i) (hm : ∀ i k, k < i → d i k ≤ M i) :
    5 * (∑ i, M i) - 1800 * C ≤
      250 * (∑ i, M i) - 104 * mixed d + 5 * same d := by
  have hs : (∑ _i : Fin 5, ∑ _j : Fin 5, -(2 * C)) ≤ same d := by
    unfold same
    refine Finset.sum_le_sum fun i _ => ?_
    rw [show Finset.Iio i = Finset.univ.filter (fun j => j < i) by ext; simp, Finset.sum_filter]
    refine Finset.sum_le_sum fun j _ => ?_
    split
    next h =>
      have hx : x j < x i := h
      have hy : y j < y i := by
        change 5 + j.val < 5 + i.val
        omega
      linarith only [lo _ _ hx.ne', lo _ _ hy.ne']
    next => linarith only [hc]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hs
  have hM : 0 ≤ ∑ i, M i := Finset.sum_nonneg fun i _ => hn i
  linarith only [hs, hc, hM, mixed_bound d M C sym tri anc hn hm]

end GridArch

namespace GridArch

abbrev Point := ℚ × ℚ
def det (P Q : Point) : ℚ := P.1 * Q.2 - Q.1 * P.2
def size (v : AbsoluteValue ℚ ℝ) (P : Point) : ℝ := max (v P.1) (v P.2)
def delta (v : AbsoluteValue ℚ ℝ) (P Q : Point) : ℝ :=
  Real.log (size v P) + Real.log (size v Q) - Real.log (v (det P Q))

variable (v : AbsoluteValue ℚ ℝ) {b : ℝ} (hb : 0 < b)
    (hv : ∀ s t, v (s - t) ≤ b * max (v s) (v t))

lemma arch_sub (s t : ℚ) : v (s - t) ≤ 2 * max (v s) (v t) := by
  rw [sub_eq_add_neg, two_mul]
  apply (v.add_le _ _).trans
  rw [v.map_neg]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

lemma finite_sub (hu : ∀ a b, v (a + b) ≤ max (v a) (v b)) (s t : ℚ) :
    v (s - t) ≤ 1 * max (v s) (v t) := by
  rw [sub_eq_add_neg, one_mul]
  exact (hu _ _).trans_eq (by rw [v.map_neg])

lemma delta_symm (P Q : Point) : delta v P Q = delta v Q P := by
  unfold delta det
  rw [add_comm, v.map_sub]

include hb hv

lemma delta_lower {P Q : Point} (hp : 0 < size v P) (hq : 0 < size v Q)
    (hpq : det P Q ≠ 0) : -Real.log b ≤ delta v P Q := by
  have h : v (det P Q) ≤ b * (size v P * size v Q) := by
    apply (hv _ _).trans
    apply mul_le_mul_of_nonneg_left _ hb.le
    rw [map_mul, map_mul, mul_comm (v Q.1)]
    exact max_le
      (mul_le_mul (le_max_left _ _) (le_max_right _ _) (v.nonneg _) hp.le)
      (mul_le_mul (le_max_right _ _) (le_max_left _ _) (v.nonneg _) hp.le)
  have t := Real.log_le_log (v.pos hpq) h
  rw [Real.log_mul hb.ne' (mul_pos hp hq).ne', Real.log_mul hp.ne' hq.ne'] at t
  unfold delta
  linarith

private lemma det_triangle (P Q R : Point) :
    v (det P Q) * size v R ≤
      b * max (v (det P R) * size v Q) (v (det Q R) * size v P) := by
  have aux (s t u : ℚ) (e : det P Q * u = det P R * t - det Q R * s)
      (hs : v s ≤ size v P) (ht : v t ≤ size v Q) :
      v (det P Q) * v u ≤ b * max (v (det P R) * size v Q) (v (det Q R) * size v P) := by
    rw [← map_mul, e]
    apply (hv _ _).trans
    apply mul_le_mul_of_nonneg_left _ hb.le
    rw [map_mul, map_mul]
    exact max_le_max (mul_le_mul_of_nonneg_left ht (v.nonneg _))
      (mul_le_mul_of_nonneg_left hs (v.nonneg _))
  rcases le_total (v R.1) (v R.2) with h | h
  · rw [show size v R = v R.2 from max_eq_right h]
    exact aux P.2 Q.2 R.2 (by unfold det; ring) (le_max_right _ _) (le_max_right _ _)
  · rw [show size v R = v R.1 from max_eq_left h]
    exact aux P.1 Q.1 R.1 (by unfold det; ring) (le_max_left _ _) (le_max_left _ _)

lemma delta_tri {P Q R : Point} (hp : 0 < size v P) (hq : 0 < size v Q)
    (hr : 0 < size v R) (hpq : det P Q ≠ 0) (hpr : det P R ≠ 0) (hqr : det Q R ≠ 0) :
    min (delta v P R) (delta v Q R) ≤ delta v P Q + Real.log b := by
  have t := Real.log_le_log (mul_pos (v.pos hpq) hr) (det_triangle v hb hv P Q R)
  rw [Real.log_mul (v.pos hpq).ne' hr.ne'] at t
  unfold delta
  rcases le_total (v (det P R) * size v Q) (v (det Q R) * size v P) with h | h
  · rw [max_eq_right h, Real.log_mul hb.ne' (mul_pos (v.pos hqr) hp).ne',
      Real.log_mul (v.pos hqr).ne' hp.ne'] at t
    exact (min_le_right _ _).trans (by linarith only [t])
  · rw [max_eq_left h, Real.log_mul hb.ne' (mul_pos (v.pos hpr) hq).ne',
      Real.log_mul (v.pos hpr).ne' hq.ne'] at t
    exact (min_le_left _ _).trans (by linarith only [t])

end GridArch

namespace GridArch
open Finset

private lemma pairs (f : Fin 5 → ℝ) :
    (∑ i : Fin 5, ∑ j ∈ Iio i, (f i + f j)) = 4 * ∑ i, f i := by
  have h : (∑ i : Fin 5, ∑ j ∈ Iio i, f j) =
      ∑ j : Fin 5, ∑ _i ∈ Ioi j, f j := by
    have a (i : Fin 5) : Iio i = univ.filter (fun j => j < i) := by ext; simp
    have b (j : Fin 5) : Ioi j = univ.filter (fun i => j < i) := by ext; simp
    simp_rw [a, b, sum_filter]
    rw [sum_comm]
  simp_rw [sum_add_distrib]
  rw [h, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  have e : (Iio i).card + (Ioi i).card = 4 := by
    rw [Fin.card_Iio, Fin.card_Ioi]
    omega
  rw [sum_const, sum_const, ← add_smul, e, nsmul_eq_mul, Nat.cast_ofNat]

lemma weighted (h : Fin 10 → ℝ) (l : Fin 10 → Fin 10 → ℝ) :
    let d := fun i j => h i + h j - l i j
    104 * mixed d - 5 * same d =
      500 * (∑ i, h i) - 104 * mixed l + 5 * same l := by
  have e : (∑ i, h i) = (∑ i : Fin 5, h (x i)) + ∑ i : Fin 5, h (y i) :=
    Fin.sum_univ_add (a := 5) (b := 5) h
  have hm : mixed (fun i j => h i + h j - l i j) = 5 * (∑ i, h i) - mixed l := by
    unfold mixed
    simp_rw [sum_sub_distrib, sum_add_distrib]
    rw [e]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, ← mul_sum]
    ring
  have hs : same (fun i j => h i + h j - l i j) = 4 * (∑ i, h i) - same l := by
    unfold same
    simp only [sum_add_distrib, sum_sub_distrib]
    rw [e]
    have ex := pairs (fun i => h (x i))
    have ey := pairs (fun i => h (y i))
    simp_rw [sum_add_distrib] at ex ey
    linarith only [ex, ey]
  dsimp only
  rw [hm, hs]
  ring

end GridArch
