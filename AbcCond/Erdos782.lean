module

public import Mathlib

@[expose] public section

/-!
# Erdős Problem 782: both questions answered "no" under a uniform bound for shifted squares

`erdos_782_of_uniform` proves that `UniformShiftedSquares4` implies the negation of both
formal-conjectures statements `Erdos782.erdos_782.parts.i` and `Erdos782.erdos_782.parts.ii`
(copied verbatim as `FC_parts_i` and `FC_parts_ii`).

`UniformShiftedSquares4`: there is one `B` such that, for every four distinct integers
`s₀, …, s₃`, at most `B` integers `x` make every `x + s_j` a square. It is the integral-point
case of a uniform bound for the genus-5 curves `y_j ^ 2 = x + s_j`, which
`UniformMordellCount.Statement` gives with `B = G(6)`. That step is mathematics in the paper
(`erdos-782-uniform.tex`), not Lean: `UniformMordellCount.Statement` is stated for
`SmoothCurve` schemes with genus defined by Kähler differentials.

Part i (quasi-progressions): in one quasi-progression the gaps lie in `[d, d + C]`, so the
offsets `(x_{i+1} - x_i, x_{i+2} - x_i, x_{i+3} - x_i)` take at most `(C+1)(2C+1)(3C+1)` values.
More than `B` indices with one offset vector give more than `B` integers `x` with four square
shifts.

Part ii (Hilbert cubes, Cilleruelo–Granville): subset sums of `m` nonzero integers take
`m + 1` distinct values along a chain. Four sums of the first 3 generators and `B + 1` sums
of the other `B` generators give `B + 1` integers `x` with four square shifts.
-/

namespace AbcCond.Erdos782

open Finset

/-- formal-conjectures `Erdos782.ContainsQuasiProgression`, copied verbatim. -/
def ContainsQuasiProgression (S : Set ℕ) (C k : ℕ) : Prop :=
  ∃ (x : ℕ → ℕ) (d : ℕ), 0 < d ∧ (∀ i < k, x i ∈ S) ∧
    ∀ i, i + 1 < k → x i + d ≤ x (i + 1) ∧ x (i + 1) ≤ x i + d + C

/-- formal-conjectures `Erdos782.hilbertCube`, copied verbatim. -/
def hilbertCube {d : ℕ} (a₀ : ℤ) (b : Fin d → ℤ) : Set ℤ :=
  {x | ∃ ε : Finset (Fin d), x = a₀ + ∑ i ∈ ε, b i}

/-- formal-conjectures `Erdos782.erdos_782.parts.i`, copied verbatim. -/
def FC_parts_i : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, ContainsQuasiProgression {n : ℕ | IsSquare n} C k

/-- formal-conjectures `Erdos782.erdos_782.parts.ii`, copied verbatim. -/
def FC_parts_ii : Prop :=
  ∀ d : ℕ, ∃ (a : ℤ) (b : Fin d → ℤ),
    (∀ i, b i ≠ 0) ∧ hilbertCube a b ⊆ {n : ℤ | IsSquare n}

/-- Uniform bound: for four distinct integer shifts `s_j`, at most `B` integers `x` make every
`x + s_j` a square (integral points on the genus-5 curve `y_j ^ 2 = x + s_j`). -/
def UniformShiftedSquares4 : Prop :=
  ∃ B : ℕ, ∀ s : Fin 4 → ℤ, Function.Injective s →
    ∀ X : Finset ℤ, (∀ x ∈ X, ∀ j, IsSquare (x + s j)) → X.card ≤ B

/-! ## Part i -/

lemma strict_of_step {x : ℕ → ℕ} {d C k : ℕ} (hd : 0 < d)
    (hstep : ∀ i, i + 1 < k → x i + d ≤ x (i + 1) ∧ x (i + 1) ≤ x i + d + C) :
    ∀ j, j < k → ∀ i, i < j → x i < x j := by
  intro j
  induction j with
  | zero => intro _ i hi; omega
  | succ j ih =>
    intro hj i hi
    have h1 := (hstep j hj).1
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · have := ih (by omega) i h
      omega
    · subst h
      omega

lemma inj_of_step {x : ℕ → ℕ} {d C k : ℕ} (hd : 0 < d)
    (hstep : ∀ i, i + 1 < k → x i + d ≤ x (i + 1) ∧ x (i + 1) ≤ x i + d + C)
    {i j : ℕ} (hi : i < k) (hj : j < k) (h : x i = x j) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := strict_of_step hd hstep j hj i hlt
    omega
  · have := strict_of_step hd hstep i hi j hlt
    omega

/-- Under `UniformShiftedSquares4`, the squares contain no arbitrarily long quasi-progressions:
the answer to the first question of Erdős Problem 782 is no. -/
theorem not_parts_i (h : UniformShiftedSquares4) : ¬ FC_parts_i := by
  classical
  obtain ⟨B, hB⟩ := h
  rintro ⟨C, -, hC⟩
  set M : ℕ := (C + 1) * ((2 * C + 1) * (3 * C + 1)) with hM
  set N : ℕ := M * B + 1 with hN
  obtain ⟨x, d, hd, hsq, hstep⟩ := hC (N + 3)
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ × ℕ × ℕ, ∀ i,
      f i = (x (i + 1) - x i - d, x (i + 2) - x i - 2 * d, x (i + 3) - x i - 3 * d) :=
    ⟨_, fun _ => rfl⟩
  have steps : ∀ i, i < N →
      (x i + d ≤ x (i + 1) ∧ x (i + 1) ≤ x i + d + C) ∧
      (x (i + 1) + d ≤ x (i + 2) ∧ x (i + 2) ≤ x (i + 1) + d + C) ∧
      (x (i + 2) + d ≤ x (i + 3) ∧ x (i + 3) ≤ x (i + 2) + d + C) := by
    intro i hi
    exact ⟨hstep i (by omega), hstep (i + 1) (by omega), hstep (i + 2) (by omega)⟩
  set T : Finset (ℕ × ℕ × ℕ) := range (C + 1) ×ˢ (range (2 * C + 1) ×ˢ range (3 * C + 1))
    with hT
  have hTcard : T.card = M := by
    simp [hT, hM, card_product]
  have hmaps : ∀ i ∈ range N, f i ∈ T := by
    intro i hi
    rw [mem_range] at hi
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := steps i hi
    rw [hf, hT]
    simp only [mem_product, mem_range]
    omega
  have hn : T.card * B < (range N).card := by
    rw [hTcard, card_range, hN]
    omega
  obtain ⟨y, -, hy⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hn
  set F := (range N).filter (fun i => f i = y) with hF
  have hFB : B < F.card := hy
  have hFpos : 0 < F.card := by omega
  obtain ⟨i0, hi0⟩ := card_pos.mp hFpos
  have hi0' := mem_filter.mp hi0
  have hi0N : i0 < N := mem_range.mp hi0'.1
  -- the common shifts
  let s : Fin 4 → ℤ := fun j => (x (i0 + j.val) : ℤ) - x i0
  have hs : Function.Injective s := by
    intro j1 j2 hj
    have h12 : x (i0 + j1.val) = x (i0 + j2.val) := by
      have : (x (i0 + j1.val) : ℤ) = x (i0 + j2.val) := by
        have := hj
        simp only [s] at this
        omega
      exact_mod_cast this
    have hj1 := j1.isLt
    have hj2 := j2.isLt
    have := inj_of_step hd hstep (by omega) (by omega) h12
    exact Fin.ext (by omega)
  set X : Finset ℤ := F.image (fun i => (x i : ℤ)) with hX
  have hXcard : X.card = F.card := by
    rw [hX]
    apply card_image_of_injOn
    intro i hi j hj hij
    have hiN : i < N := mem_range.mp (mem_filter.mp hi).1
    have hjN : j < N := mem_range.mp (mem_filter.mp hj).1
    have hij' : (x i : ℤ) = x j := hij
    have : x i = x j := by exact_mod_cast hij'
    exact inj_of_step hd hstep (by omega) (by omega) this
  have hXsq : ∀ z ∈ X, ∀ j, IsSquare (z + s j) := by
    intro z hz j
    obtain ⟨i, hiF, rfl⟩ := mem_image.mp hz
    have hi' := mem_filter.mp hiF
    have hiN : i < N := mem_range.mp hi'.1
    have hfe : f i = f i0 := hi'.2.trans hi0'.2.symm
    rw [hf, hf, Prod.mk.injEq, Prod.mk.injEq] at hfe
    obtain ⟨e1, e2, e3⟩ := hfe
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := steps i hiN
    obtain ⟨⟨a1', a2'⟩, ⟨b1', b2'⟩, ⟨c1', c2'⟩⟩ := steps i0 hi0N
    obtain ⟨j, hj⟩ := j
    have key : (x i : ℤ) + ((x (i0 + j) : ℤ) - x i0) = x (i + j) := by
      interval_cases j <;> (try simp only [add_zero]) <;> omega
    have hsqj : IsSquare (x (i + j)) := hsq (i + j) (by omega)
    obtain ⟨r, hr⟩ := hsqj
    refine ⟨(r : ℤ), ?_⟩
    show (x i : ℤ) + ((x (i0 + j) : ℤ) - x i0) = (r : ℤ) * r
    rw [key]
    exact_mod_cast hr
  have := hB s hs X hXsq
  omega

/-! ## Part ii -/

/-- The chain of index sets: below `t` take the positive generators, from `t` on the negative
ones. -/
def chainSet {m : ℕ} (b : Fin m → ℤ) (t : ℕ) : Finset (Fin m) :=
  univ.filter (fun i => ((i : ℕ) < t ∧ 0 < b i) ∨ (t ≤ (i : ℕ) ∧ b i < 0))

lemma chain_step {m : ℕ} (b : Fin m → ℤ) (hb : ∀ i, b i ≠ 0) (t : ℕ) (ht : t < m) :
    ∑ i ∈ chainSet b t, b i < ∑ i ∈ chainSet b (t + 1), b i := by
  classical
  unfold chainSet
  rw [sum_filter, sum_filter, ← sub_pos, ← sum_sub_distrib,
    sum_eq_single (⟨t, ht⟩ : Fin m)]
  · have := hb ⟨t, ht⟩
    have hv : ((⟨t, ht⟩ : Fin m) : ℕ) = t := rfl
    split_ifs <;> omega
  · intro i _ hi
    have hne : (i : ℕ) ≠ t := fun h => hi (Fin.ext h)
    split_ifs <;> omega
  · intro h
    exact absurd (mem_univ _) h

lemma chain_lt {m : ℕ} (b : Fin m → ℤ) (hb : ∀ i, b i ≠ 0) :
    ∀ t₂, t₂ ≤ m → ∀ t₁, t₁ < t₂ →
      ∑ i ∈ chainSet b t₁, b i < ∑ i ∈ chainSet b t₂, b i := by
  intro t₂
  induction t₂ with
  | zero => intro _ t₁ h; omega
  | succ t ih =>
    intro ht t₁ h
    have hs := chain_step b hb t (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · exact (ih (by omega) t₁ h').trans hs
    · subst h'
      exact hs

lemma chain_inj {m : ℕ} (b : Fin m → ℤ) (hb : ∀ i, b i ≠ 0) {t₁ t₂ : ℕ}
    (h1 : t₁ ≤ m) (h2 : t₂ ≤ m)
    (h : ∑ i ∈ chainSet b t₁, b i = ∑ i ∈ chainSet b t₂, b i) : t₁ = t₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := chain_lt b hb t₂ h2 t₁ hlt
    omega
  · have := chain_lt b hb t₁ h1 t₂ hlt
    omega

/-- Under `UniformShiftedSquares4`, the squares contain no arbitrarily large Hilbert cubes:
the answer to the second question of Erdős Problem 782 is no (Cilleruelo–Granville). -/
theorem not_parts_ii (h : UniformShiftedSquares4) : ¬ FC_parts_ii := by
  classical
  obtain ⟨B, hB⟩ := h
  intro hFC
  obtain ⟨a, b, hb0, hcube⟩ := hFC (3 + B)
  let e1 : Fin 3 ↪ Fin (3 + B) := Fin.castAddEmb B
  let e2 : Fin B ↪ Fin (3 + B) := Fin.natAddEmb 3
  let b1 : Fin 3 → ℤ := fun i => b (e1 i)
  let b2 : Fin B → ℤ := fun i => b (e2 i)
  have hb1 : ∀ i, b1 i ≠ 0 := fun i => hb0 _
  have hb2 : ∀ i, b2 i ≠ 0 := fun i => hb0 _
  have hdisj : ∀ (A : Finset (Fin 3)) (D : Finset (Fin B)), Disjoint (A.map e1) (D.map e2) := by
    intro A D
    rw [disjoint_left]
    intro i hA hD
    obtain ⟨u, -, rfl⟩ := mem_map.mp hA
    obtain ⟨v, -, hv⟩ := mem_map.mp hD
    have hval := congrArg Fin.val hv
    have hu := u.isLt
    have h1 : ((e1 u : Fin (3 + B)) : ℕ) = (u : ℕ) := rfl
    have h2 : ((e2 v : Fin (3 + B)) : ℕ) = 3 + (v : ℕ) := rfl
    omega
  have hsum : ∀ (A : Finset (Fin 3)) (D : Finset (Fin B)),
      ∑ i ∈ A.map e1 ∪ D.map e2, b i = ∑ i ∈ A, b1 i + ∑ i ∈ D, b2 i := by
    intro A D
    rw [sum_union (hdisj A D), sum_map, sum_map]
  let s : Fin 4 → ℤ := fun j => ∑ i ∈ chainSet b1 j.val, b1 i
  have hs : Function.Injective s := by
    intro j1 j2 hj
    have hj1 := j1.isLt
    have hj2 := j2.isLt
    exact Fin.ext (chain_inj b1 hb1 (by omega) (by omega) hj)
  set X : Finset ℤ := (range (B + 1)).image (fun t => a + ∑ i ∈ chainSet b2 t, b2 i) with hX
  have hXcard : X.card = B + 1 := by
    rw [hX, card_image_of_injOn, card_range]
    intro t1 ht1 t2 ht2 h12
    have h1 : t1 < B + 1 := mem_range.mp ht1
    have h2 : t2 < B + 1 := mem_range.mp ht2
    have : ∑ i ∈ chainSet b2 t1, b2 i = ∑ i ∈ chainSet b2 t2, b2 i := by
      simpa using h12
    exact chain_inj b2 hb2 (by omega) (by omega) this
  have hXsq : ∀ z ∈ X, ∀ j, IsSquare (z + s j) := by
    intro z hz j
    obtain ⟨t, -, rfl⟩ := mem_image.mp hz
    have hmem : a + ∑ i ∈ (chainSet b1 j.val).map e1 ∪ (chainSet b2 t).map e2, b i ∈
        hilbertCube a b := ⟨_, rfl⟩
    have := hcube hmem
    rw [hsum] at this
    have heq : a + ∑ i ∈ chainSet b2 t, b2 i + s j =
        a + (∑ i ∈ chainSet b1 j.val, b1 i + ∑ i ∈ chainSet b2 t, b2 i) := by
      simp only [s]
      ring
    rw [heq]
    exact this
  have := hB s hs X hXsq
  omega

/-- Erdős Problem 782 under `UniformShiftedSquares4`: both questions have answer no. -/
theorem erdos_782_of_uniform (h : UniformShiftedSquares4) : ¬ FC_parts_i ∧ ¬ FC_parts_ii :=
  ⟨not_parts_i h, not_parts_ii h⟩

end AbcCond.Erdos782
