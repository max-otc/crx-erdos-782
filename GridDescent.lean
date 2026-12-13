module

public import GridChart

@[expose] public section

/-!
# Square grids and their normalization

`Erdos885.GridObstruction`: one nonzero rational polynomial in ten variables vanishes on every
5 by 5 grid of rationals whose mixed differences are squares. `GridDescent` reduces it to seven free
coordinates and specializes along an ultrafilter that avoids every nonzero polynomial
(`Proof.md`, Normalization).
-/

namespace Erdos885

abbrev Label := Fin 5 ⊕ Fin 5

/-- A single fixed variety suffices. Repeated entries are allowed by including the diagonals. -/
def GridObstruction : Prop := ∃ P : MvPolynomial Label ℚ, P ≠ 0 ∧
  ∀ x : Label → ℚ, (∀ i j, IsSquare (x (.inr j) - x (.inl i))) → MvPolynomial.eval x P = 0

end Erdos885


/-! The affine chart fixing the first three row labels at 0, 1, 2.
Clearing the normalization denominators preserves nonvanishing by restriction to this chart. -/

noncomputable section
namespace GridDescent

open MvPolynomial

abbrev Label := Fin 5 ⊕ Fin 5
abbrev Tuple := Label → ℚ
abbrev Poly := MvPolynomial Label ℚ

def free : Fin 7 → Label :=
  ![.inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]

def chart (u : Fin 7 → ℚ) : Tuple :=
  Sum.elim ![0, 1, 2, u 0, u 1] ![u 2, u 3, u 4, u 5, u 6]

def squareGrid (z : Tuple) : Prop :=
  ∀ i j : Fin 5, IsSquare (z (.inl i) - z (.inr j))

def rectangle (z : Tuple) (i j : Fin 5) : ℚ :=
  ((z (.inl i) - z (.inr j)) * (z (.inl 0) - z (.inr 0))) /
  ((z (.inl i) - z (.inr 0)) * (z (.inl 0) - z (.inr j)))

def onCover (u : Fin 7 → ℚ) : Prop :=
  Function.Injective (chart u) ∧
  ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → IsSquare (rectangle (chart u) i j)

def numerator {R : Type} [CommRing R] (z : Label → R) (i : Label) : R :=
  2 * (z i - z (.inl 0)) * (z (.inl 1) - z (.inl 2))

def denom {R : Type} [CommRing R] (z : Label → R) (i : Label) : R :=
  (z i - z (.inl 0)) * (z (.inl 1) - z (.inl 2)) +
  (z i - z (.inl 2)) * (z (.inl 1) - z (.inl 0))

def normalized (z : Tuple) (i : Label) : ℚ := numerator z i / denom z i

def determinant (z : Tuple) : ℚ :=
  2 * (z (.inl 1) - z (.inl 2)) * (z (.inl 1) - z (.inl 0)) *
  (z (.inl 0) - z (.inl 2))

lemma det_ne_zero {z : Tuple} (hz : Function.Injective z) : determinant z ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (sub_ne_zero.mpr (hz.ne (by decide)))) (sub_ne_zero.mpr (hz.ne (by decide))))
    (sub_ne_zero.mpr (hz.ne (by decide)))

lemma normalized_diff {z : Tuple} (hd : ∀ i, denom z i ≠ 0) (i j : Label) :
    normalized z i - normalized z j =
      determinant z * (z i - z j) / (denom z i * denom z j) := by
  unfold normalized
  rw [div_sub_div _ _ (hd i) (hd j)]
  congr 1
  unfold numerator denom determinant
  ring

lemma normalized_injective {z : Tuple} (hz : Function.Injective z)
    (hd : ∀ i, denom z i ≠ 0) : Function.Injective (normalized z) := by
  intro i j h
  by_contra hne
  rw [← sub_eq_zero, normalized_diff hd] at h
  exact div_ne_zero (mul_ne_zero (det_ne_zero hz) (sub_ne_zero.mpr (hz.ne hne)))
    (mul_ne_zero (hd i) (hd j)) h

lemma normalized_rectangle {z : Tuple} (hz : Function.Injective z)
    (hd : ∀ i, denom z i ≠ 0) (i j : Fin 5) :
    rectangle (normalized z) i j = rectangle z i j := by
  unfold rectangle
  simp only [normalized_diff hd]
  have hdet := det_ne_zero hz
  have hd₀ := hd (.inl 0)
  have hd₁ := hd (.inr 0)
  have hd₂ := hd (.inl i)
  have hd₃ := hd (.inr j)
  have h₁ : z (.inl i) - z (.inr 0) ≠ 0 := sub_ne_zero.mpr (hz.ne (by simp))
  have h₂ : z (.inl 0) - z (.inr j) ≠ 0 := sub_ne_zero.mpr (hz.ne (by simp))
  field_simp

lemma chart_normalized {z : Tuple} (hd : ∀ i, denom z i ≠ 0) :
    chart (normalized z ∘ free) = normalized z := by
  have h₀ : normalized z (.inl 0) = 0 := by simp [normalized, numerator]
  have h₁ : normalized z (.inl 1) = 1 := by
    unfold normalized
    apply (div_eq_iff (hd (.inl 1))).mpr
    unfold numerator denom
    ring
  have h₂ : normalized z (.inl 2) = 2 := by
    unfold normalized
    apply (div_eq_iff (hd (.inl 2))).mpr
    unfold numerator denom
    ring
  funext i
  rcases i with i | i
  · fin_cases i
    · exact h₀.symm
    · exact h₁.symm
    · exact h₂.symm
    · rfl
    · rfl
  · fin_cases i <;> rfl

lemma normalized_onCover {z : Tuple} (hz : Function.Injective z)
    (hd : ∀ i, denom z i ≠ 0) (hs : squareGrid z) : onCover (normalized z ∘ free) := by
  unfold onCover
  rw [chart_normalized hd]
  refine ⟨normalized_injective hz hd, fun i j _ _ => ?_⟩
  rw [normalized_rectangle hz hd]
  exact ((hs i j).mul (hs 0 0)).div ((hs i 0).mul (hs 0 j))

lemma denom_chart (u : Fin 7 → ℚ) (i : Label) : denom (chart u) i = -2 := by
  change (chart u i - 0) * (1 - 2) + (chart u i - 2) * (1 - 0) = -2
  ring

lemma normalized_chart (u : Fin 7 → ℚ) : normalized (chart u) ∘ free = u := by
  have h : ∀ i, normalized (chart u) i = chart u i := by
    intro i
    unfold normalized
    rw [denom_chart]
    change 2 * (chart u i - 0) * (1 - 2) / -2 = chart u i
    ring
  funext i
  rw [Function.comp_apply, h]
  fin_cases i <;> rfl

lemma eval_denom (z : Tuple) (i : Label) :
    eval z (denom X i) = denom z i := by simp [denom]

lemma eval_numerator (z : Tuple) (i : Label) :
    eval z (numerator X i) = numerator z i := by simp [numerator]

/-- Clear denominators of a polynomial in rational functions on their common domain. -/
lemma clear_fraction {ι σ : Type} (f : (ι → ℚ) → σ → ℚ) (good : (ι → ℚ) → Prop)
    (n d : σ → MvPolynomial ι ℚ)
    (hf : ∀ z, good z → ∀ i, eval z (d i) ≠ 0 ∧ f z i = eval z (n i) / eval z (d i))
    (p : MvPolynomial σ ℚ) :
    ∃ q b : MvPolynomial ι ℚ, ∀ z, good z →
      eval z b ≠ 0 ∧ eval z q = eval z b * eval (f z) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 1, by simp⟩
  | add p r hp hr =>
    obtain ⟨a, b, hab⟩ := hp
    obtain ⟨c, e, hce⟩ := hr
    refine ⟨a * e + c * b, b * e, fun z hz => ?_⟩
    obtain ⟨hb, ha⟩ := hab z hz
    obtain ⟨he, hc⟩ := hce z hz
    simp only [map_add, map_mul, ha, hc]
    exact ⟨mul_ne_zero hb he, by ring⟩
  | mul_X p i hp =>
    obtain ⟨a, b, hab⟩ := hp
    refine ⟨a * n i, b * d i, fun z hz => ?_⟩
    obtain ⟨hb, ha⟩ := hab z hz
    obtain ⟨hd, hi⟩ := hf z hz i
    rw [map_mul, map_mul, map_mul, eval_X, hi, ha]
    exact ⟨mul_ne_zero hb hd, by field_simp⟩

lemma clear_chart (p : MvPolynomial (Fin 7) ℚ) :
    ∃ q d : Poly, ∀ z : Tuple, (∀ i, denom z i ≠ 0) →
      eval z d ≠ 0 ∧ eval z q = eval z d * eval (normalized z ∘ free) p := by
  refine clear_fraction (fun z => normalized z ∘ free) (fun z => ∀ i, denom z i ≠ 0)
    (fun i => numerator X (free i)) (fun i => denom X (free i)) ?_ p
  intro z hz i
  rw [eval_denom, eval_numerator]
  exact ⟨hz _, rfl⟩

/-- The two factors account for the poles and all label collisions. -/
def poles : Poly := ∏ i : Label, denom X i

def collisions : Poly :=
  ∏ i : Label, ∏ j : Label, if i = j then 1 else X i - X j

lemma poles_ne_zero : poles ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _ hi
  have e := congrArg (eval (chart 0)) hi
  rw [eval_denom, denom_chart, map_zero] at e
  norm_num at e

lemma collisions_ne_zero : collisions ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  split
  · exact one_ne_zero
  · exact sub_ne_zero.mpr (X_injective.ne ‹i ≠ j›)

lemma denom_ne_of_poles {z : Tuple} (h : eval z poles ≠ 0) : ∀ i, denom z i ≠ 0 := by
  simp only [poles, map_prod, eval_denom, Finset.prod_ne_zero_iff, Finset.mem_univ,
    forall_const] at h
  exact h

lemma injective_of_collisions {z : Tuple} (h : eval z collisions ≠ 0) :
    Function.Injective z := by
  simp only [collisions, map_prod, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const] at h
  intro i j heq
  by_contra hne
  apply h i j
  simp [hne, heq]

theorem descent
    (h : ∃ p : MvPolynomial (Fin 7) ℚ, p ≠ 0 ∧ ∀ u, onCover u → eval u p = 0) :
    ∃ q : Poly, q ≠ 0 ∧ ∀ z, squareGrid z → eval z q = 0 := by
  obtain ⟨p, hp, hvan⟩ := h
  obtain ⟨q, d, hqd⟩ := clear_chart p
  have hq : q ≠ 0 := by
    intro hz
    apply hp
    apply MvPolynomial.funext
    intro u
    obtain ⟨hd, he⟩ := hqd (chart u) (by simp [denom_chart])
    rw [normalized_chart, hz, map_zero] at he
    rw [map_zero]
    exact (mul_eq_zero.mp he.symm).resolve_left hd
  refine ⟨q * poles * collisions, mul_ne_zero (mul_ne_zero hq poles_ne_zero)
    collisions_ne_zero, fun z hs => ?_⟩
  rw [map_mul, map_mul]
  by_cases hpole : eval z poles = 0
  · simp [hpole]
  by_cases hcoll : eval z collisions = 0
  · simp [hcoll]
  have hd := denom_ne_of_poles hpole
  have hc := normalized_onCover (injective_of_collisions hcoll) hd hs
  rw [(hqd z hd).2, hvan _ hc, mul_zero, zero_mul, zero_mul]



/-! ## The chart at infinity

The value stored at row 2 is unused. All injectivity tests and all evaluations omit it. -/

def infinityRectangle (u : Fin 7 → ℚ) (i j : Fin 5) : ℚ :=
  if i = 2 then
    (chart u (.inl 0) - chart u (.inr 0)) / (chart u (.inl 0) - chart u (.inr j))
  else rectangle (chart u) i j

def onInfinityCover (u : Fin 7 → ℚ) : Prop :=
  Set.InjOn (chart u) {i | i ≠ .inl 2} ∧
  ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → IsSquare (infinityRectangle u i j)

def mobius (t : ℚ) : ℚ := t / (2 - t)

lemma mobius_diff {s t : ℚ} (hs : 2 - s ≠ 0) (ht : 2 - t ≠ 0) :
    mobius s - mobius t = 2 * (s - t) / ((2 - s) * (2 - t)) := by
  unfold mobius
  rw [div_sub_div _ _ hs ht]
  congr 1
  ring

lemma chart_mobius (u : Fin 7 → ℚ) {i : Label} (hi : i ≠ .inl 2) :
    chart (mobius ∘ u) i = mobius (chart u i) := by
  rcases i with i | i
  · fin_cases i
    · change (0 : ℚ) = mobius 0
      norm_num [mobius]
    · change (1 : ℚ) = mobius 1
      norm_num [mobius]
    · exact (hi rfl).elim
    · rfl
    · rfl
  · fin_cases i <;> rfl

lemma chart_avoid_two {u : Fin 7 → ℚ} (hu : Function.Injective (chart u))
    {i : Label} (hi : i ≠ .inl 2) : 2 - chart u i ≠ 0 :=
  sub_ne_zero.mpr (hu.ne hi.symm)

lemma infinityRectangle_eq {u : Fin 7 → ℚ} (hu : Function.Injective (chart u))
    (i j : Fin 5) : infinityRectangle (mobius ∘ u) i j = rectangle (chart u) i j := by
  have hx : (.inl 0 : Label) ≠ .inl 2 := by decide
  have hy : (.inr 0 : Label) ≠ .inl 2 := by decide
  have hj : (.inr j : Label) ≠ .inl 2 := by simp
  have h₀ := chart_avoid_two hu hx
  have h₁ := chart_avoid_two hu hy
  have h₂ := chart_avoid_two hu hj
  have hxy := sub_ne_zero.mpr (hu.ne (show (.inl 0 : Label) ≠ .inr j by simp))
  unfold infinityRectangle rectangle
  rw [chart_mobius u hx, chart_mobius u hy, chart_mobius u hj,
      mobius_diff h₀ h₁, mobius_diff h₀ h₂]
  split
  · subst i
    have htwo : chart u (.inl 2) = 2 := rfl
    rw [htwo]
    field_simp
  · have hi : (.inl i : Label) ≠ .inl 2 := by simpa using ‹i ≠ 2›
    have h₃ := chart_avoid_two hu hi
    have hi0 := sub_ne_zero.mpr (hu.ne (show (.inl i : Label) ≠ .inr 0 by simp))
    rw [chart_mobius u hi, mobius_diff h₃ h₂, mobius_diff h₃ h₁]
    field_simp

lemma onInfinityCover_of_onCover {u : Fin 7 → ℚ} (hu : onCover u) :
    onInfinityCover (mobius ∘ u) := by
  constructor
  · intro i hi j hj h
    have h₁ := chart_avoid_two hu.1 hi
    have h₂ := chart_avoid_two hu.1 hj
    rw [chart_mobius u hi, chart_mobius u hj, ← sub_eq_zero, mobius_diff h₁ h₂] at h
    by_contra hne
    exact div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (hu.1.ne hne)))
      (mul_ne_zero h₁ h₂) h
  · intro i j hi hj
    rw [infinityRectangle_eq hu.1]
    exact hu.2 i j hi hj

lemma free_avoid_two {u : Fin 7 → ℚ} (hu : onCover u) (i : Fin 7) :
    2 - u i ≠ 0 := by
  have hfree : chart u (free i) = u i := by fin_cases i <;> rfl
  rw [← hfree]
  exact chart_avoid_two hu.1 (by fin_cases i <;> decide)

theorem infinity_to_finite
    (h : ∃ p : MvPolynomial (Fin 7) ℚ, p ≠ 0 ∧ ∀ u, onInfinityCover u → eval u p = 0) :
    ∃ q : MvPolynomial (Fin 7) ℚ, q ≠ 0 ∧ ∀ u, onCover u → eval u q = 0 := by
  obtain ⟨p, hp, hv⟩ := h
  obtain ⟨q, b, hqb⟩ := clear_fraction (fun u : Fin 7 → ℚ => mobius ∘ u)
    (fun u => ∀ i, 2 - u i ≠ 0) X (fun i => 2 - X i)
    (by intro u hu i; simp [hu, mobius]) p
  refine ⟨q, ?_, fun u hu => ?_⟩
  · intro hq
    apply hp
    apply MvPolynomial.funext_set (fun _ => ({-1} : Set ℚ)ᶜ)
      (fun _ => (Set.finite_singleton _).infinite_compl)
    intro v hv'
    let u := fun i => (2 * v i) / (1 + v i)
    have hden (i) : 1 + v i ≠ 0 := by
      have hi : v i ≠ -1 := hv' i (Set.mem_univ _)
      rwa [add_comm, ← sub_neg_eq_add, sub_ne_zero]
    have hdiff (i) : 2 - u i = 2 / (1 + v i) := by
      unfold u
      rw [sub_div' (hden i)]
      congr 1
      ring
    have hu (i) : 2 - u i ≠ 0 := by
      rw [hdiff]
      exact div_ne_zero (by norm_num) (hden i)
    have hi : mobius ∘ u = v := by
      funext i
      rw [Function.comp_apply, mobius, div_eq_iff (hu i), hdiff]
      unfold u
      ring
    obtain ⟨hb, he⟩ := hqb u hu
    rw [hq, map_zero, hi] at he
    rw [map_zero]
    exact (mul_eq_zero.mp he.symm).resolve_left hb
  · rw [(hqb u (free_avoid_two hu)).2, hv _ (onInfinityCover_of_onCover hu), mul_zero]

theorem descent_infinity
    (h : ∃ p : MvPolynomial (Fin 7) ℚ, p ≠ 0 ∧ ∀ u, onInfinityCover u → eval u p = 0) :
    ∃ q : Poly, q ≠ 0 ∧ ∀ z, squareGrid z → eval z q = 0 :=
  descent (infinity_to_finite h)

end GridDescent


namespace GridDescent
open MvPolynomial

/-- The Cartesian reductions list the negative labels first. -/
theorem grid_obstruction
    (h : ∃ q : Poly, q ≠ 0 ∧ ∀ z, squareGrid z → eval z q = 0) :
    Erdos885.GridObstruction := by
  obtain ⟨q, hq, hv⟩ := h
  have hi : Function.Injective (Sum.swap : Label → Label) :=
    Sum.swap_leftInverse.injective
  refine ⟨rename Sum.swap q, ?_, fun z hz => ?_⟩
  · exact mt (rename_eq_zero_iff_of_injective q hi).mp hq
  · rw [eval_rename]
    exact hv _ (fun i j => hz j i)

theorem grid_obstruction_infinity
    (h : ∃ p : MvPolynomial (Fin 7) ℚ, p ≠ 0 ∧ ∀ u, onInfinityCover u → eval u p = 0) :
    Erdos885.GridObstruction :=
  grid_obstruction (descent_infinity h)

end GridDescent


noncomputable section
namespace GridDescent
open MvPolynomial Filter

abbrev Sample := {u : Fin 7 → ℚ // onInfinityCover u}
abbrev BasePoly := MvPolynomial (Fin 7) ℚ

def coord (i : Fin 7) (s : Sample) : ℚ := s.val i

def heightSum (s : Sample) : ℝ := ∑ i, Height.logHeight₁ (coord i s)

def Generic (l : Filter Sample) : Prop :=
  ∀ p : BasePoly, p ≠ 0 → ∀ᶠ s in l, eval s.val p ≠ 0

/-- Direct the specializations by finite sets of nonzero polynomials to avoid. -/
theorem generic_ultrafilter
    (h : ¬ ∃ p : BasePoly, p ≠ 0 ∧ ∀ u, onInfinityCover u → eval u p = 0) :
    ∃ U : Ultrafilter Sample, Generic U := by
  classical
  let I := {p : BasePoly // p ≠ 0}
  have pick (t : Finset I) : ∃ s : Sample, ∀ p ∈ t, eval s.val p.val ≠ 0 := by
    by_contra hf
    apply h
    refine ⟨∏ p ∈ t, p.val, Finset.prod_ne_zero_iff.mpr (fun p _ => p.property), ?_⟩
    intro u hu
    by_contra he
    rw [map_prod] at he
    change (∏ p ∈ t, eval u p.val) ≠ 0 at he
    exact hf ⟨⟨u, hu⟩, Finset.prod_ne_zero_iff.mp he⟩
  choose f hf using pick
  let l := Filter.map f atTop
  refine ⟨Ultrafilter.of l, fun p hp => ?_⟩
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le l)
  change ∀ᶠ t in (atTop : Filter (Finset I)), eval (f t).val p ≠ 0
  exact (eventually_ge_atTop ({⟨p, hp⟩} : Finset I)).mono fun t ht =>
    hf t ⟨p, hp⟩ (ht (Finset.mem_singleton_self _))

theorem Generic.height_tendsto {l : Filter Sample} (hg : Generic l) :
    Tendsto heightSum l atTop := by
  apply tendsto_atTop.2
  intro b
  have hfin : {c : ℚ | Height.logHeight₁ c ≤ b}.Finite := Northcott.finite_le b
  have havoid : ∀ᶠ s in l, ∀ c ∈ {c : ℚ | Height.logHeight₁ c ≤ b}, coord 0 s ≠ c := by
    apply (eventually_all_finite hfin).mpr
    intro c _
    have hp : (X 0 - C c : BasePoly) ≠ 0 := by
      intro he
      have := congrArg (eval (fun _ => c + 1)) he
      simp at this
    exact (hg _ hp).mono fun s hs => by
      simpa only [coord, map_sub, eval_X, eval_C, sub_ne_zero] using hs
  apply havoid.mono
  intro s hs
  have hb : b < Height.logHeight₁ (coord 0 s) :=
    lt_of_not_ge fun h => hs _ h rfl
  exact hb.le.trans (Finset.single_le_sum (f := fun i => Height.logHeight₁ (coord i s))
    (fun _ _ => Height.zero_le_logHeight₁ _) (Finset.mem_univ 0))

set_option maxHeartbeats 600000 in
/-- The only dependence on the ultraproduct presentation is the zero test for its quotient map. -/
theorem Generic.independent {l : Filter Sample} (hg : Generic l)
    {K : Type} [Field K] [CharZero K] (q : (Sample → ℚ) →+* K)
    (hq : ∀ {x : Sample → ℚ}, q x ≠ 0 ↔ ∀ᶠ s in l, x s ≠ 0) :
    AlgebraicIndependent ℚ (fun i => q (coord i)) := by
  let e : BasePoly →+* (Sample → ℚ) :=
    RingHom.pi (f := fun _ : Sample => ℚ) (fun s => eval s.val)
  let a : BasePoly →+* K := (aeval (R := ℚ) (fun i => q (coord i))).toRingHom
  have heval : a = q.comp e := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have hc : a.comp C = (q.comp e).comp C := Subsingleton.elim _ _
      exact DFunLike.congr_fun hc c
    · intro i
      have hx : e (X i) = coord i := by
        funext s
        change eval s.val (X i) = s.val i
        exact eval_X i
      change aeval (R := ℚ) (fun j => q (coord j)) (X i) = q (e (X i))
      rw [aeval_X, hx]
  apply algebraicIndependent_iff.mpr
  intro p hp
  change a p = 0 at hp
  rw [heval, RingHom.comp_apply] at hp
  by_contra hn
  exact ((hq (x := e p)).mpr (hg p hn)) hp

/-- Determinant of the row and column in homogeneous coordinates. -/
def mixed (u : Fin 7 → ℚ) (i j : Fin 5) : ℚ :=
  if i = 2 then 1 else chart u (.inl i) - chart u (.inr j)

lemma mixed_ne {u : Fin 7 → ℚ} (hu : onInfinityCover u) (i j : Fin 5) :
    mixed u i j ≠ 0 := by
  unfold mixed
  split
  · exact one_ne_zero
  · apply sub_ne_zero.mpr
    intro h
    have h' := hu.1 (x₁ := .inl i) (x₂ := .inr j)
      (by simpa using ‹i ≠ 2›) (by simp) h
    cases h'

lemma anchored_square {u : Fin 7 → ℚ} (hu : onInfinityCover u) (i j : Fin 5) :
    IsSquare (mixed u i j * mixed u 0 0 / (mixed u i 0 * mixed u 0 j)) := by
  by_cases hi : i = 0
  · subst i
    rw [mul_comm (mixed u 0 j), div_self (mul_ne_zero (mixed_ne hu _ _) (mixed_ne hu _ _))]
    exact IsSquare.one
  by_cases hj : j = 0
  · subst j
    rw [div_self (mul_ne_zero (mixed_ne hu _ _) (mixed_ne hu _ _))]
    exact IsSquare.one
  have hs := hu.2 i j hi hj
  by_cases h : i = 2 <;> simpa [mixed, infinityRectangle, rectangle, h] using hs

lemma any_rectangle_square {u : Fin 7 → ℚ} (hu : onInfinityCover u) (i j k l : Fin 5) :
    IsSquare (mixed u i j * mixed u k l / (mixed u i l * mixed u k j)) := by
  have hs := ((anchored_square hu i j).mul (anchored_square hu k l)).div
    ((anchored_square hu i l).mul (anchored_square hu k j))
  convert hs using 1
  have h₀ := mixed_ne hu 0 0
  have h₁ := mixed_ne hu i 0
  have h₂ := mixed_ne hu 0 j
  have h₃ := mixed_ne hu k 0
  have h₄ := mixed_ne hu 0 l
  have h₅ := mixed_ne hu i l
  have h₆ := mixed_ne hu k j
  field_simp

end GridDescent


namespace GridDescent

lemma good {u : Fin 7 → ℚ} (hu : onInfinityCover u) : GridChart.Good u := by
  have he (i) : chart u (free i) = u i := by fin_cases i <;> rfl
  have hf (i) : free i ∈ {x : Label | x ≠ .inl 2} := by
    change free i ≠ .inl 2
    fin_cases i <;> decide
  constructor
  · intro i h
    have e : free i = .inl 0 := hu.1 (hf i) (by change (.inl 0 : Label) ≠ .inl 2; decide) ((he i).trans h)
    exact (show ∀ i, free i ≠ .inl 0 by decide) i e
  · intro i h
    have e : free i = .inl 1 := hu.1 (hf i) (by change (.inl 1 : Label) ≠ .inl 2; decide) ((he i).trans h)
    exact (show ∀ i, free i ≠ .inl 1 by decide) i e
  · intro i j e
    have h : free i = free j := hu.1 (hf i) (hf j) (by rw [he, he, e])
    exact (show ∀ i j, free i = free j → i = j by decide) i j h

open GridChart in
lemma det_mixed (u : Fin 7 → ℚ) (i j : Fin 5) :
    GridArch.det (p u (GridArch.x i)) (p u (GridArch.y j)) = mixed u i j := by
  have row : p u (GridArch.x i) = if i = 2 then (1, 0) else (chart u (.inl i), 1) := by
    fin_cases i <;> rfl
  have col : p u (GridArch.y j) = (chart u (.inr j), 1) := by
    fin_cases j <;> rfl
  rw [row, col, mixed]
  split <;> simp [GridArch.det]

open GridChart in
lemma det_rectangle_square {u : Fin 7 → ℚ} (hu : onInfinityCover u) (i j k l : Fin 5) :
    IsSquare ((GridArch.det (p u (GridArch.x i)) (p u (GridArch.y j)) *
      GridArch.det (p u (GridArch.x k)) (p u (GridArch.y l))) /
      (GridArch.det (p u (GridArch.x i)) (p u (GridArch.y l)) *
      GridArch.det (p u (GridArch.x k)) (p u (GridArch.y j)))) := by
  simp only [det_mixed]
  exact any_rectangle_square hu i j k l

end GridDescent
