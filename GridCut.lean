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
# Finite places

`GridCut.jacobian_dvd` bounds the order of a Jacobian of derivations. `GridCut.Ultrametric.gain`
bounds `250 Σ M - 104 Σ mixed + 5 Σ same` from below for integral ultrametric distances on ten
labels (`Proof.md`, Finite places).
-/

namespace GridCut

open Matrix

variable {k R n : Type*} [CommSemiring k] [CommRing R] [Algebra k R]
  [Fintype n] [DecidableEq n]

/-- The extra row records the differential of p, shared by all coordinates. -/
theorem jacobian_factor (D : n → Derivation k R R) (p : R) (e : n → ℕ) (u : n → R) :
    p ^ (∑ i, e i) ∣ p * (Matrix.of fun i j => D j (p ^ e i * u i)).det := by
  let P : Matrix Unit Unit R := Matrix.of fun _ _ => p
  let B : Matrix Unit n R := Matrix.of fun _ j => D j p
  let C : Matrix n Unit R := Matrix.of fun i _ => -(e i : R) * u i
  let L : Matrix n Unit R := Matrix.of fun i _ => -(e i : R) * p ^ (e i - 1) * u i
  let U : Matrix n n R := Matrix.of fun i j => D j (u i)
  let J : Matrix n n R := Matrix.of fun i j => D j (p ^ e i * u i)
  let H := diagonal (fun i => p ^ e i)
  have hC : L * P = H * C := by
    ext i j
    rw [show H = diagonal (fun i => p ^ e i) from rfl, diagonal_mul]
    simp [L, P, C, Matrix.mul_apply]
    cases e i with
    | zero => simp
    | succ m => simp [pow_succ]; ring
  have hU : L * B + J = H * U := by
    ext i j
    rw [show H = diagonal (fun i => p ^ e i) from rfl, diagonal_mul]
    simp [L, B, J, U, Matrix.mul_apply, smul_eq_mul, nsmul_eq_mul]
    ring
  have hblock :
      fromBlocks (1 : Matrix Unit Unit R) 0 L (1 : Matrix n n R) * fromBlocks P B 0 J =
      fromBlocks (1 : Matrix Unit Unit R) 0 0 H * fromBlocks P B C U := by
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hC, hU]
  refine ⟨(fromBlocks P B C U).det, ?_⟩
  have heq := congrArg Matrix.det hblock
  simp only [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, one_mul,
    H, det_diagonal, Finset.prod_pow_eq_pow_sum] at heq
  rw [det_unique P] at heq
  exact heq

/-- The Jacobian loses at most one order, even without adapted derivations. -/
theorem jacobian_dvd [IsDomain R] (D : n → Derivation k R R) {p : R} (hp : p ≠ 0)
    (e : n → ℕ) (f : n → R) (hf : ∀ i, p ^ e i ∣ f i) :
    p ^ ((∑ i, e i) - 1) ∣ (Matrix.of fun i j => D j (f i)).det := by
  classical
  have hf' : ∀ i, ∃ x, f i = p ^ e i * x := hf
  choose u hu using hf'
  have h := jacobian_factor D p e u
  have heq : f = fun i => p ^ e i * u i := funext hu
  rw [heq]
  by_cases hz : ∑ i, e i = 0
  · simp [hz]
  apply (mul_dvd_mul_iff_left hp).mp
  rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hz)]
  exact h

end GridCut

namespace GridCut

/-- Order in the denominator for one congruence class at one depth. -/
def denominator (a b : ℕ) : ℤ :=
  104 * (a : ℤ) * b - 5 * ((a.choose 2 : ℤ) + (b.choose 2 : ℤ))

/-- The edge orders contribute one for every vertex after the first. -/
def edges (a b : ℕ) : ℤ := (a : ℤ) + b - 1

set_option maxHeartbeats 800000 in
theorem cut_table (a b : ℕ) (ha : a ≤ 5) (hb : b ≤ 5)
    (hl : 2 ≤ a + b) (hu : a + b ≤ 8) :
    146 ≤ 250 * edges a b - denominator a b ∧
    (255 ≤ 250 * edges a b - denominator a b ∨
      (0 < a ∧ a < 5 ∧ 0 < b ∧ b < 5)) := by
  interval_cases a <;> interval_cases b <;> first | decide | omega

abbrev Labels := Finset (Fin 5)

variable {ι : Type*}

/-- The valuation of one mixed difference, counting repeated classes separately. -/
def depth (s : Finset ι) (X Y : ι → Labels) (i j : Fin 5) : ℤ :=
  ∑ k ∈ s, if i ∈ X k ∧ j ∈ Y k then 1 else 0

def RectEven (d : Fin 5 → Fin 5 → ℤ) : Prop :=
  ∀ i j u v, (2 : ℤ) ∣ d i j + d u v - d i v - d u j

private theorem witnesses (A : Labels) (hl : 0 < A.card) (hu : A.card < 5) :
    ∃ i u : Fin 5, i ∈ A ∧ u ∉ A := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hl
  by_contra! h
  have heq : A = Finset.univ := Finset.eq_univ_of_forall (fun u => h i u hi)
  simp [heq] at hu

theorem single_cut (s : Finset ι) (X Y : ι → Labels)
    (hp : RectEven (depth s X Y)) (hs : s.card = 1) (k : ι) (hk : k ∈ s)
    (hl : 2 ≤ (X k).card + (Y k).card) (hu : (X k).card + (Y k).card ≤ 8) :
    255 ≤ 250 * edges (X k).card (Y k).card - denominator (X k).card (Y k).card := by
  have hx : (X k).card ≤ 5 := by simpa using Finset.card_le_univ (X k)
  have hy : (Y k).card ≤ 5 := by simpa using Finset.card_le_univ (Y k)
  rcases (cut_table _ _ hx hy hl hu).2 with h | ⟨a, b, c, d⟩
  · exact h
  obtain ⟨i, u, hi, hu'⟩ := witnesses (X k) a b
  obtain ⟨j, v, hj, hv⟩ := witnesses (Y k) c d
  obtain ⟨l, rfl⟩ := Finset.card_eq_one.mp hs
  have hkl : k = l := Finset.mem_singleton.mp hk
  subst l
  have bad := hp i j u v
  simp only [depth, Finset.sum_singleton] at bad
  norm_num [hi, hu', hj, hv] at bad

/-- At most one derivative uses the uniformizer. -/
def loss (s : Finset ι) : ℤ := if s.card = 0 then 0 else 1

theorem valuation_estimate (s : Finset ι) (X Y : ι → Labels)
    (hs : ∀ k ∈ s, 2 ≤ (X k).card + (Y k).card ∧ (X k).card + (Y k).card ≤ 8)
    (hp : RectEven (depth s X Y)) {w : ℤ}
    (hw : (∑ k ∈ s, edges (X k).card (Y k).card) - loss s ≤ w) :
    (if s.card = 1 then 5 else 21 * (s.card : ℤ)) ≤ 250 * w - ∑ k ∈ s, denominator (X k).card (Y k).card := by
  by_cases hz : s.card = 0
  · have hempty := Finset.card_eq_zero.mp hz
    simp [hempty, loss] at hw ⊢
    omega
  have hsums : ∑ k ∈ s, (250 * edges (X k).card (Y k).card -
      denominator (X k).card (Y k).card) ≥
      ∑ _k ∈ s, (if s.card = 1 then (255 : ℤ) else 146) := by
    apply Finset.sum_le_sum
    intro k hk
    obtain ⟨hl, hu⟩ := hs k hk
    split
    · exact single_cut s X Y hp ‹s.card = 1› k hk hl hu
    · have hx : (X k).card ≤ 5 := by simpa using Finset.card_le_univ (X k)
      have hy : (Y k).card ≤ 5 := by simpa using Finset.card_le_univ (Y k)
      exact (cut_table _ _ hx hy hl hu).1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsums
  rw [loss, ite_eq_right hz] at hw
  by_cases h : s.card = 1 <;> simp [h] at hsums ⊢ <;> omega

theorem valuation_bound (s : Finset ι) (X Y : ι → Labels)
    (hs : ∀ k ∈ s, 2 ≤ (X k).card + (Y k).card ∧ (X k).card + (Y k).card ≤ 8)
    (hp : RectEven (depth s X Y)) {w : ℤ}
    (hw : (∑ k ∈ s, edges (X k).card (Y k).card) - loss s ≤ w) :
    5 * (s.card : ℤ) ≤ 250 * w - ∑ k ∈ s, denominator (X k).card (Y k).card := by
  have h := valuation_estimate s X Y hs hp hw
  split at h <;> omega

theorem anchored (d : Fin 5 → Fin 5 → ℤ) (a b : Fin 5)
    (h : ∀ i j, i ≠ a → j ≠ b → (2 : ℤ) ∣ d i j + d a b - d i b - d a j) :
    RectEven d := by
  have hall : ∀ i j, (2 : ℤ) ∣ d i j + d a b - d i b - d a j := by
    intro i j
    by_cases hi : i = a
    · subst i
      omega
    by_cases hj : j = b
    · subst j
      omega
    exact h i j hi hj
  intro i j u v
  obtain ⟨x, hx⟩ := hall i j
  obtain ⟨y, hy⟩ := hall u v
  obtain ⟨z, hz⟩ := hall i v
  obtain ⟨w, hw⟩ := hall u j
  exact ⟨x + y - z - w, by omega⟩

theorem depth_bounds (s : Finset ι) (X Y : ι → Labels) (i j : Fin 5) :
    0 ≤ depth s X Y i j ∧ depth s X Y i j ≤ s.card := by
  unfold depth
  constructor
  · apply Finset.sum_nonneg
    intro k _
    split <;> omega
  · calc
      _ ≤ ∑ _k ∈ s, (1 : ℤ) := Finset.sum_le_sum (fun k _ => by split <;> omega)
      _ = _ := by simp

/-- Multiplying by a ratio of two differences costs at most one order per class. -/
theorem ratio_bound (s : Finset ι) (X Y A B C D : ι → Labels) (i j u v : Fin 5)
    (hs : ∀ k ∈ s, 2 ≤ (X k).card + (Y k).card ∧ (X k).card + (Y k).card ≤ 8)
    (hp : RectEven (depth s X Y)) {w : ℤ}
    (hw : (∑ k ∈ s, edges (X k).card (Y k).card) - loss s ≤ w) :
    4 * (s.card : ℤ) ≤ 250 * w - (∑ k ∈ s, denominator (X k).card (Y k).card)
      + depth s A B i j - depth s C D u v := by
  have h := valuation_bound s X Y hs hp hw
  have h₁ := (depth_bounds s A B i j).1
  have h₂ := (depth_bounds s C D u v).2
  omega

end GridCut

namespace GridCut

open Finset

abbrev Distances := Fin 10 → Fin 10 → ℕ
abbrev Cluster := ℕ × Fin 10

def X (i : Fin 5) : Fin 10 := Fin.castAdd 5 i
def Y (i : Fin 5) : Fin 10 := Fin.natAdd 5 i

def M (δ : Distances) (i : Fin 10) := (Iio i).sup (δ i)
def maxDepth (δ : Distances) := univ.sup (M δ)
def mixed (δ : Distances) := ∑ i : Fin 5, ∑ j : Fin 5, (δ (X i) (Y j) : ℤ)
def same (δ : Distances) := ∑ i : Fin 5, ∑ j ∈ Iio i,
  ((δ (X i) (X j) : ℤ) + δ (Y i) (Y j))

structure Ultrametric (δ : Distances) : Prop where
  symm : ∀ i j, δ i j = δ j i
  tri : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → min (δ i j) (δ j k) ≤ δ i k
  anchors : ∀ i j, i < 3 → j < 3 → i ≠ j → δ i j = 0

variable {δ : Distances}

def groupAt (δ : Distances) (t : ℕ) (i : Fin 10) : Finset (Fin 10) :=
  univ.filter (fun j => i = j ∨ t < δ i j)

@[simp] lemma mem_groupAt (δ : Distances) (t : ℕ) (i j : Fin 10) :
    j ∈ groupAt δ t i ↔ i = j ∨ t < δ i j := by simp [groupAt]

def root (δ : Distances) (t : ℕ) (i : Fin 10) : Fin 10 :=
  (groupAt δ t i).min' ⟨i, by simp⟩

lemma root_le (δ : Distances) (t : ℕ) (i : Fin 10) :
    root δ t i ≤ i := min'_le _ _ (by simp)

lemma root_mem (δ : Distances) (t : ℕ) (i : Fin 10) :
    root δ t i ∈ groupAt δ t i := min'_mem _ _

lemma Ultrametric.swap (h : Ultrametric δ) {i j : Fin 10} {t : ℕ}
    (hij : j ∈ groupAt δ t i) : i ∈ groupAt δ t j := by
  rw [mem_groupAt] at hij ⊢
  rw [eq_comm, h.symm j i]
  exact hij

lemma Ultrametric.chain (h : Ultrametric δ) {i j k : Fin 10} {t : ℕ}
    (hij : j ∈ groupAt δ t i) (hjk : k ∈ groupAt δ t j) : k ∈ groupAt δ t i := by
  by_cases a : i = j
  · exact a.symm ▸ hjk
  by_cases b : j = k
  · exact b ▸ hij
  by_cases c : i = k
  · exact (mem_groupAt _ _ _ _).mpr (.inl c)
  exact (mem_groupAt _ _ _ _).mpr (.inr (lt_of_lt_of_le (lt_min
    (((mem_groupAt _ _ _ _).mp hij).resolve_left a)
    (((mem_groupAt _ _ _ _).mp hjk).resolve_left b)) (h.tri i j k a b c)))

lemma Ultrametric.root_eq (h : Ultrametric δ) (t : ℕ) (i j : Fin 10) :
    root δ t i = root δ t j ↔ j ∈ groupAt δ t i := by
  constructor
  · intro he
    have hi := root_mem δ t i
    rw [he] at hi
    exact h.chain hi (h.swap (root_mem δ t j))
  · intro hij
    apply le_antisymm
    · exact min'_le _ _ (h.chain hij (root_mem δ t j))
    · exact min'_le _ _ (h.chain (h.swap hij) (root_mem δ t i))

def members (δ : Distances) (p : Cluster) : Finset (Fin 10) :=
  univ.filter (fun i => root δ p.1 i = p.2)

@[simp] lemma mem_members (δ : Distances) (p : Cluster) (i : Fin 10) :
    i ∈ members δ p ↔ root δ p.1 i = p.2 := by simp [members]

def active (δ : Distances) : Finset Cluster :=
  ((range (maxDepth δ)) ×ˢ (univ : Finset (Fin 10))).filter
    (fun p => ∃ i, root δ p.1 i = p.2 ∧ p.2 < i)

@[simp] lemma mem_active (δ : Distances) (p : Cluster) :
    p ∈ active δ ↔ p.1 < maxDepth δ ∧ ∃ i, root δ p.1 i = p.2 ∧ p.2 < i := by
  simp [active]

lemma Ultrametric.root_lt (h : Ultrametric δ) (t : ℕ) (i : Fin 10) :
    root δ t i < i ↔ t < M δ i := by
  rw [M, Finset.lt_sup_iff]
  constructor
  · intro hlt
    exact ⟨_, mem_Iio.mpr hlt, ((mem_groupAt _ _ _ _).mp (root_mem δ t i)).resolve_left
      (ne_of_gt hlt)⟩
  · rintro ⟨j, hj, hij⟩
    rw [(h.root_eq t i j).mpr ((mem_groupAt _ _ _ _).mpr (.inr hij))]
    exact lt_of_le_of_lt (root_le _ _ _) (mem_Iio.mp hj)

lemma M_le (δ : Distances) (i : Fin 10) : M δ i ≤ maxDepth δ :=
  Finset.le_sup (f := M δ) (mem_univ i)

lemma Ultrametric.depth_le (h : Ultrametric δ) {i j : Fin 10} (hne : i ≠ j) :
    δ i j ≤ maxDepth δ := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · rw [h.symm i j]
    exact le_trans (Finset.le_sup (f := δ j) (mem_Iio.mpr hij)) (M_le δ j)
  · exact le_trans (Finset.le_sup (f := δ i) (mem_Iio.mpr hji)) (M_le δ i)

private lemma count_classes (δ : Distances) (P : Cluster → Prop) [DecidablePred P]
    (i : Fin 10) (n : ℕ)
    (hc : ∀ t r, (t, r) ∈ active δ ∧ P (t, r) ↔ t < n ∧ root δ t i = r) :
    (n : ℤ) = ∑ p ∈ active δ, if P p then (1 : ℤ) else 0 := by
  rw [sum_boole]
  have he : (range n).card = ((active δ).filter P).card := by
    apply card_bij (fun t _ => (t, root δ t i))
    · intro t ht
      exact mem_filter.mpr ((hc _ _).mpr ⟨mem_range.mp ht, rfl⟩)
    · intro t _ u _ h
      exact congrArg Prod.fst h
    · rintro ⟨t, r⟩ hr
      obtain ⟨ht, hr⟩ := (hc t r).mp (mem_filter.mp hr)
      exact ⟨t, mem_range.mpr ht, Prod.ext rfl hr⟩
  rw [card_range] at he
  exact congrArg (fun x : ℕ => (x : ℤ)) he

lemma Ultrametric.M_sum (h : Ultrametric δ) (i : Fin 10) :
    (M δ i : ℤ) = ∑ p ∈ active δ, if i ∈ (members δ p).erase p.2 then (1 : ℤ) else 0 := by
  apply count_classes δ (fun p => i ∈ (members δ p).erase p.2) i
  intro t r
  simp only [mem_active, mem_erase, mem_members]
  constructor
  · rintro ⟨_, hne, he⟩
    exact ⟨(h.root_lt _ _).mp (lt_of_le_of_ne (root_le _ _ _) (by rw [he]; exact hne.symm)), he⟩
  · rintro ⟨hlt, he⟩
    have hr : r < i := he ▸ (h.root_lt t i).mpr hlt
    exact ⟨⟨lt_of_lt_of_le hlt (M_le δ i), i, he, hr⟩, ne_of_gt hr, he⟩

lemma Ultrametric.pair_sum (h : Ultrametric δ) {i j : Fin 10} (hne : i ≠ j) :
    (δ i j : ℤ) = ∑ p ∈ active δ, if i ∈ members δ p ∧ j ∈ members δ p then (1 : ℤ) else 0 := by
  apply count_classes δ (fun p => i ∈ members δ p ∧ j ∈ members δ p) i
  intro t r
  simp only [mem_active, mem_members]
  constructor
  · rintro ⟨_, hi, hj⟩
    exact ⟨((mem_groupAt _ _ _ _).mp ((h.root_eq t i j).mp (hi.trans hj.symm))).resolve_left hne, hi⟩
  · rintro ⟨ht, hi⟩
    have hj := ((h.root_eq t i j).mpr ((mem_groupAt _ _ _ _).mpr (.inr ht))).symm.trans hi
    have ha : ∃ k, root δ t k = r ∧ r < k := by
      have ri : r ≤ i := hi ▸ root_le δ t i
      have rj : r ≤ j := hj ▸ root_le δ t j
      by_cases e : r = i
      · exact ⟨j, hj, lt_of_le_of_ne rj (e ▸ hne)⟩
      · exact ⟨i, hi, lt_of_le_of_ne ri e⟩
    exact ⟨⟨lt_of_lt_of_le ht (h.depth_le hne), ha⟩, hi, hj⟩

end GridCut

namespace GridCut
open Finset

def part (δ : Distances) (f : Fin 5 → Fin 10) (p : Cluster) : Labels :=
  univ.filter (fun i => f i ∈ members δ p)

@[simp] lemma mem_part (δ : Distances) (f : Fin 5 → Fin 10) (p : Cluster) (i : Fin 5) :
    i ∈ part δ f p ↔ f i ∈ members δ p := by simp [part]

lemma part_card (δ : Distances) (p : Cluster) :
    (members δ p).card = (part δ X p).card + (part δ Y p).card := by
  have e := Fin.sum_univ_add (a := 5) (b := 5)
    (fun i => if i ∈ members δ p then (1 : ℕ) else 0)
  simp only [sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id] at e
  unfold part X Y
  exact e

variable {δ : Distances}

lemma Ultrametric.root_in (h : Ultrametric δ) {p : Cluster} (hp : p ∈ active δ) :
    p.2 ∈ members δ p := by
  obtain ⟨i, hi, _⟩ := ((mem_active _ _).mp hp).2
  rw [mem_members]
  exact ((h.root_eq p.1 p.2 i).mpr (h.swap (hi ▸ root_mem δ p.1 i))).trans hi

lemma Ultrametric.size_bounds (h : Ultrametric δ) (p : Cluster) (hp : p ∈ active δ) :
    2 ≤ (part δ X p).card + (part δ Y p).card ∧
    (part δ X p).card + (part δ Y p).card ≤ 8 := by
  rw [← part_card]
  constructor
  · obtain ⟨i, hi, hlt⟩ := ((mem_active _ _).mp hp).2
    exact one_lt_card.mpr ⟨p.2, h.root_in hp, i, (mem_members _ _ _).mpr hi, ne_of_lt hlt⟩
  · have he : ∀ i j : Fin 10, i < 3 → j < 3 → i ≠ j →
        i ∈ members δ p → j ∈ (members δ p)ᶜ := by
      intro i j hi hj hne hmem
      rw [mem_compl]
      intro hjmem
      have heq := ((mem_members _ _ _).mp hmem).trans ((mem_members _ _ _).mp hjmem).symm
      have hnear := ((mem_groupAt _ _ _ _).mp ((h.root_eq _ _ _).mp heq)).resolve_left hne
      rw [h.anchors i j hi hj hne] at hnear
      omega
    have ht : 1 < ((members δ p)ᶜ).card := by
      apply one_lt_card.mpr
      by_cases h0 : 0 ∈ members δ p
      · exact ⟨1, he 0 1 (by decide) (by decide) (by decide) h0,
          2, he 0 2 (by decide) (by decide) (by decide) h0, by decide⟩
      by_cases h1 : 1 ∈ members δ p
      · exact ⟨0, mem_compl.mpr h0, 2, he 1 2 (by decide) (by decide) (by decide) h1, by decide⟩
      exact ⟨0, mem_compl.mpr h0, 1, mem_compl.mpr h1, by decide⟩
    rw [card_compl, Fintype.card_fin] at ht
    omega

lemma Ultrametric.total_edges (h : Ultrametric δ) :
    (∑ i, (M δ i : ℤ)) = ∑ p ∈ active δ, edges (part δ X p).card (part δ Y p).card := by
  simp_rw [h.M_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  have he := card_erase_add_one (h.root_in hp)
  rw [part_card] at he
  simp only [edges, sum_boole, filter_mem_eq_inter, univ_inter]
  omega

lemma Ultrametric.active_bound (h : Ultrametric δ) :
    maxDepth δ ≤ (active δ).card := by
  apply Finset.sup_le
  intro i _
  have e := h.M_sum i
  rw [sum_boole] at e
  have b := card_filter_le (s := active δ) (fun p => i ∈ (members δ p).erase p.2)
  omega

lemma Ultrametric.mixed_eq (h : Ultrametric δ) (i j : Fin 5) :
    (δ (X i) (Y j) : ℤ) = depth (active δ) (part δ X) (part δ Y) i j := by
  have hlt : X i < Y j := by change i.val < 5 + j.val; omega
  have he := hlt.ne
  simpa only [depth, mem_part] using h.pair_sum he

lemma Ultrametric.total_mixed (h : Ultrametric δ) :
    mixed δ = ∑ p ∈ active δ, ((part δ X p).card : ℤ) * (part δ Y p).card := by
  unfold mixed
  simp_rw [h.mixed_eq, depth]
  rw [show (∑ i : Fin 5, ∑ j : Fin 5, ∑ p ∈ active δ,
        if i ∈ part δ X p ∧ j ∈ part δ Y p then (1 : ℤ) else 0) =
      ∑ p ∈ active δ, ∑ i : Fin 5, ∑ j : Fin 5,
        if i ∈ part δ X p ∧ j ∈ part δ Y p then (1 : ℤ) else 0 from by
    simp_rw [sum_comm (s := (univ : Finset (Fin 5))) (t := active δ)]]
  apply sum_congr rfl
  intro p _
  calc
    _ = ∑ i : Fin 5, if i ∈ part δ X p then ((part δ Y p).card : ℤ) else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ part δ X p <;> simp only [hi, true_and, false_and,
        ite_true, ite_false, sum_boole, filter_mem_eq_inter, univ_inter, sum_const_zero]
    _ = _ := by rw [← sum_filter]; simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]

private lemma lower_count (A : Labels) :
    ∑ i ∈ A, ((A.filter (fun j => j < i)).card : ℤ) = (A.card.choose 2 : ℤ) := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert a A h ih =>
    have ha : a ∉ A := fun ha => (lt_irrefl a) (h a ha)
    have he : (insert a A).filter (fun j => j < a) = A := by
      rw [filter_insert, ite_eq_right (lt_irrefl a), filter_true_of_mem h]
    rw [sum_insert ha, he, card_insert_of_notMem ha, Nat.choose_succ_succ' _ 1,
      Nat.choose_one_right, Nat.cast_add, ← ih]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [filter_insert, ite_eq_right (not_lt.mpr (h i hi).le)]

private lemma count_pairs (A : Labels) :
    (∑ i : Fin 5, ∑ j ∈ Iio i, if i ∈ A ∧ j ∈ A then (1 : ℤ) else 0) =
      (A.card.choose 2 : ℤ) := by
  rw [← lower_count]
  have hu : (univ.filter (fun i => i ∈ A)) = A := by ext; simp
  calc
    _ = ∑ i : Fin 5, if i ∈ A then ((A.filter (fun j => j < i)).card : ℤ) else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ A
      · have e : (Iio i).filter (fun j => j ∈ A) = A.filter (fun j => j < i) := by
          ext; simp [and_comm]
        rw [ite_eq_left hi]
        simp only [hi, true_and, sum_boole, e]
      · simp [hi]
    _ = _ := by rw [← sum_filter, hu]

lemma Ultrametric.monochrome (h : Ultrametric δ)
    (f : Fin 5 → Fin 10) (hf : Function.Injective f) :
    (∑ i : Fin 5, ∑ j ∈ Iio i, (δ (f i) (f j) : ℤ)) =
      ∑ p ∈ active δ, ((part δ f p).card.choose 2 : ℤ) := by
  calc
    _ = ∑ i : Fin 5, ∑ j ∈ Iio i, ∑ p ∈ active δ,
        if i ∈ part δ f p ∧ j ∈ part δ f p then (1 : ℤ) else 0 := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j hj
      simpa only [mem_part] using h.pair_sum (hf.ne (ne_of_gt (mem_Iio.mp hj)))
    _ = _ := by
      have flip (i : Fin 5) : (∑ j ∈ Iio i, ∑ p ∈ active δ,
          if i ∈ part δ f p ∧ j ∈ part δ f p then (1 : ℤ) else 0) =
          ∑ p ∈ active δ, ∑ j ∈ Iio i,
            if i ∈ part δ f p ∧ j ∈ part δ f p then (1 : ℤ) else 0 := sum_comm
      simp_rw [flip]
      rw [sum_comm]
      exact sum_congr rfl (fun p _ => count_pairs _)

lemma Ultrametric.total_same (h : Ultrametric δ) :
    same δ = ∑ p ∈ active δ,
      (((part δ X p).card.choose 2 : ℤ) + (part δ Y p).card.choose 2) := by
  have hx : Function.Injective X := by
    intro i j he
    exact Fin.ext (show i.val = j.val from congrArg (fun a : Fin 10 => a.val) he)
  have hy : Function.Injective Y := by
    intro i j he
    exact Fin.ext (Nat.add_left_cancel (show 5 + i.val = 5 + j.val from congrArg (fun a : Fin 10 => a.val) he))
  unfold same
  simp_rw [sum_add_distrib]
  rw [h.monochrome X hx, h.monochrome Y hy]

end GridCut

namespace GridCut
open Finset
variable {δ : Distances}

lemma Ultrametric.total_denominator (h : Ultrametric δ) :
    (∑ p ∈ active δ, denominator (part δ X p).card (part δ Y p).card) =
    104 * mixed δ - 5 * same δ := by
  rw [h.total_mixed, h.total_same, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  unfold denominator
  ring

theorem Ultrametric.gain (h : Ultrametric δ)
    (hp : RectEven (fun i j => (δ (X i) (Y j) : ℤ))) :
    5 * (maxDepth δ : ℤ) ≤
      250 * ((∑ i, (M δ i : ℤ)) - (if maxDepth δ = 0 then 0 else 1))
      - 104 * mixed δ + 5 * same δ := by
  have he : (fun i j => (δ (X i) (Y j) : ℤ)) =
      depth (active δ) (part δ X) (part δ Y) := funext fun i => funext fun j => h.mixed_eq i j
  rw [he] at hp
  have hval := valuation_bound (active δ) (part δ X) (part δ Y) h.size_bounds hp le_rfl
  rw [h.total_denominator, ← h.total_edges] at hval
  have hmax := h.active_bound
  unfold loss at hval
  split at hval <;> split <;> omega

theorem Ultrametric.gain_no_penalty (h : Ultrametric δ) :
    5 * (∑ i, (M δ i : ℤ)) ≤ 250 * (∑ i, (M δ i : ℤ)) - 104 * mixed δ + 5 * same δ := by
  have ident (a b c : ℤ) : a - b + c = a - (b - c) := by ring
  rw [h.total_edges, ident, ← h.total_denominator, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro p hp
  obtain ⟨hl, hu⟩ := h.size_bounds p hp
  have hx : (part δ X p).card ≤ 5 := by simpa using card_le_univ (part δ X p)
  have hy : (part δ Y p).card ≤ 5 := by simpa using card_le_univ (part δ Y p)
  have hlow := (cut_table _ _ hx hy hl hu).1
  unfold edges at *
  omega

theorem of_three (sym : ∀ i j, δ i j = δ j i)
    (tri : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → min (δ i k) (δ j k) ≤ δ i j)
    (anc : δ 0 1 = 0 ∧ δ 0 2 = 0 ∧ δ 1 2 = 0) : Ultrametric δ := by
  refine ⟨sym, ?_, ?_⟩
  · intro i j k hij hjk hik
    rw [sym j k]
    exact tri i k j hik hij hjk.symm
  · intro i j hi hj hne
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
      first | contradiction | exact anc.1 | exact anc.2.1 | exact anc.2.2 |
        (rw [sym]; first | exact anc.1 | exact anc.2.1 | exact anc.2.2)

end GridCut
