module

public import GridArch
public import GridCut

@[expose] public section

/-!
# Triangular charts

Rational charts on seven free labels with 0, 1 and infinity fixed, their triangular Jacobians, and
the choice of a chart at each place (`Proof.md`, Local charts). `GridChart.depths` gives the integral
distances at a finite place.
-/

/-! Triangular rational charts on seven free labels, with 0, 1 and infinity fixed. -/
noncomputable section
namespace GridChart
abbrev I := Fin 7
abbrev Anchor (i : I) := Option { k : I // k < i }
abbrev Choice (i : I) := Option (Anchor i × Bool)
abbrev Chart := (i : I) → Choice i
def base : Chart := fun _ => none

instance : Nontrivial Chart := by
  refine ⟨base, fun _ => some (none, true), ?_⟩
  intro h
  have := congrFun h 0
  contradiction

variable {K : Type} [Field K]
def anchor (x : I → K) {i : I} : Anchor i → K
  | none => 1
  | some k => x k.val

def coord (x : I → K) (i : I) : Choice i → K
  | none => x i
  | some (k, false) => x i - anchor x k
  | some (k, true) => (x i - anchor x k) / x i

def factor (x : I → K) (i : I) : Choice i → K
  | none => (x i)⁻¹
  | some (k, false) => (x i - anchor x k)⁻¹
  | some (k, true) => anchor x k / (x i * (x i - anchor x k))

def jacobian (x : I → K) (a : Chart) := ∏ i, factor x i (a i)

structure Good (x : I → K) : Prop where
  nz : ∀ i, x i ≠ 0
  one : ∀ i, x i ≠ 1
  inj : Function.Injective x

variable {x : I → K}
lemma Good.anchor_ne (h : Good x) {i : I} (k : Anchor i) :
    anchor x k ≠ 0 ∧ x i - anchor x k ≠ 0 := by
  cases k with
  | none => exact ⟨one_ne_zero, sub_ne_zero.mpr (h.one i)⟩
  | some j => exact ⟨h.nz _, sub_ne_zero.mpr (h.inj.ne (ne_of_gt j.property))⟩

lemma Good.coord_ne (h : Good x) (i : I) (c : Choice i) : coord x i c ≠ 0 := by
  rcases c with _ | ⟨k, b⟩
  · exact h.nz _
  cases b
  · exact (h.anchor_ne k).2
  · exact div_ne_zero (h.anchor_ne k).2 (h.nz _)

lemma Good.jac_ne (h : Good x) (a : Chart) : jacobian x a ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rcases a i with _ | ⟨k, b⟩
  · exact inv_ne_zero (h.nz i)
  cases b
  · exact inv_ne_zero (h.anchor_ne k).2
  · exact div_ne_zero (h.anchor_ne k).1 (mul_ne_zero (h.nz i) (h.anchor_ne k).2)

variable [Algebra ℚ K] (D : I → Derivation ℚ K K)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)

include hD in
lemma anchor_const {i j : I} (hij : j ≤ i) (k : Anchor j) :
    D i (anchor x k) = 0 := by
  cases k with
  | none => exact (D i).map_one_eq_zero
  | some k => exact (hD i k.val).trans (ite_eq_right (ne_of_gt (lt_of_lt_of_le k.property hij)))

include hD in
lemma triangular (a : Chart) :
    (Matrix.of fun i j => D i (coord x j (a j)) / coord x j (a j)).IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  rw [Matrix.of_apply]
  have e := (hD i j).trans (ite_eq_right (ne_of_gt hij))
  rcases a j with _ | ⟨k, b⟩
  · simp [coord, e]
  have ek := anchor_const D hD hij.le k
  cases b <;> simp [coord, Derivation.leibniz_div, e, ek]

include hD in
lemma diagonal (h : Good x) (i : I) (c : Choice i) :
    D i (coord x i c) / coord x i c = factor x i c := by
  have e : D i (x i) = 1 := (hD i i).trans (ite_eq_left rfl)
  rcases c with _ | ⟨k, b⟩
  · simp [coord, factor, e]
  have ek := anchor_const D hD le_rfl k
  cases b
  · simp [coord, factor, e, ek]
  · have ht := h.nz i
    have ha := (h.anchor_ne k).2
    simp only [coord, factor, Derivation.leibniz_div, map_sub, e, ek, smul_eq_mul]
    field_simp
    ring

include hD in
theorem det_eq (h : Good x) (a : Chart) :
    (Matrix.of fun i j => D i (coord x j (a j)) / coord x j (a j)).det = jacobian x a := by
  rw [Matrix.det_of_isUpperTriangular (triangular D hD a)]
  exact Finset.prod_congr rfl fun i _ => diagonal D hD h i (a i)

end GridChart


noncomputable section
namespace GridChart
open GridArch Real

abbrev V := AbsoluteValue ℚ ℝ
abbrev L := Fin 10
abbrev f (i : I) : L := Fin.natAdd 3 i
def p (u : I → ℚ) : L → Point :=
  Fin.append ![(0,1), (1,1), (1,0)] (fun i => (u i, 1))

def d (v : V) (u : I → ℚ) (i j : L) := delta v (p u i) (p u j)
def h (v : V) (z : ℚ) := max (log (v z)) 0

variable (v : V) {u : I → ℚ}

@[simp] lemma pf (u : I → ℚ) (i : I) : p u (f i) = (u i, 1) := Fin.append_right _ _ _
@[simp] lemma p0 (u : I → ℚ) : p u 0 = (0,1) := rfl
@[simp] lemma p1 (u : I → ℚ) : p u 1 = (1,1) := rfl
@[simp] lemma p2 (u : I → ℚ) : p u 2 = (1,0) := rfl

lemma log_size (t : ℚ) : log (size v (t,1)) = h v t := by
  simp only [size, map_one, h]
  rcases le_total (v t) 1 with ht|ht
  · rw [max_eq_right ht, log_one, max_eq_right (Real.log_nonpos (v.nonneg _) ht)]
  · rw [max_eq_left ht, max_eq_left (Real.log_nonneg ht)]

lemma dist_aff (s t : ℚ) :
    delta v (s,1) (t,1) = h v s + h v t - log (v (s - t)) := by
  rw [delta, log_size, log_size]
  simp [det]

lemma dist_zero (u : I → ℚ) (i : I) : d v u (f i) 0 = h v (u i) - log (v (u i)) := by
  rw [d, pf, p0, dist_aff]
  simp [h]

lemma dist_pole (u : I → ℚ) (i : I) : d v u (f i) 2 = h v (u i) := by
  rw [d, pf, p2, delta, log_size]
  simp [size, det]

lemma fixed (u : I → ℚ) :
    d v u 0 1 = 0 ∧ d v u 0 2 = 0 ∧ d v u 1 2 = 0 := by
  simp [d, delta, size, det]

lemma pt_pos (u : I → ℚ) (i : L) : 0 < size v (p u i) := by
  refine Fin.addCases (m := 3) (n := 7) ?_ ?_ i
  · intro k
    rw [p, Fin.append_left]
    fin_cases k <;> norm_num [size]
  · intro k
    rw [show p u (Fin.natAdd 3 k) = (u k, 1) from pf u k]
    exact lt_of_lt_of_le (by simp) (le_max_right _ _)

lemma det_ne (hu : Good u) (i j : L) (hij : i ≠ j) : det (p u i) (p u j) ≠ 0 := by
  revert hij
  refine Fin.addCases (m := 3) (n := 7) (motive := fun i => i ≠ j → det (p u i) (p u j) ≠ 0) ?_ ?_ i
  · intro k
    refine Fin.addCases (m := 3) (n := 7) (motive := fun j =>
      k.castAdd 7 ≠ j → det (p u (k.castAdd 7)) (p u j) ≠ 0) ?_ ?_ j
    · intro l
      rw [p, Fin.append_left, Fin.append_left]
      fin_cases k <;> fin_cases l <;> norm_num [det]
    · intro l _
      rw [p, Fin.append_left, Fin.append_right]
      fin_cases k <;> simp [det, hu.nz l, sub_ne_zero, Ne.symm (hu.one l)]
  · intro k
    refine Fin.addCases (m := 3) (n := 7) (motive := fun j =>
      f k ≠ j → det (p u (f k)) (p u j) ≠ 0) ?_ ?_ j
    · intro l _
      rw [pf, p, Fin.append_left]
      fin_cases l <;> simp [det, hu.nz k, sub_ne_zero, hu.one k]
    · intro l hkl
      have hne : k ≠ l := fun e => hkl (congrArg f e)
      simpa [p, det] using (sub_ne_zero.mpr (hu.inj.ne hne))

lemma base_gain (u : I → ℚ) (i : I) :
    log (v (factor u i none)) + 2 * h v (u i) =
      d v u (f i) 0 + d v u (f i) 2 := by
  rw [dist_zero, dist_pole, factor, map_inv₀, log_inv]
  ring

lemma pair_gain (hu : Good u) (i : I) (k : Anchor i) :
    ∃ c : Choice i, delta v (u i, 1) (anchor u k, 1) ≤
      log (v (factor u i c)) + 2 * h v (u i) := by
  rw [dist_aff]
  by_cases hk : log (v (anchor u k)) ≤ 0
  · refine ⟨some (k, false), ?_⟩
    rw [factor, map_inv₀, log_inv, show h v (anchor u k) = 0 from max_eq_right hk]
    linarith [show 0 ≤ h v (u i) from le_max_right _ _]
  · refine ⟨some (k, true), ?_⟩
    obtain ⟨ha, he⟩ := hu.anchor_ne k
    rw [factor, map_div₀, map_mul, log_div (v.pos ha).ne'
      (mul_pos (v.pos (hu.nz i)) (v.pos he)).ne',
      log_mul (v.pos (hu.nz i)).ne' (v.pos he).ne',
      show h v (anchor u k) = log (v (anchor u k)) from max_eq_left (le_of_not_ge hk)]
    linarith [show log (v (u i)) ≤ h v (u i) from le_max_left _ _]

lemma nearest (hu : Good u) (i : I) (j : L) (hj : j < f i) :
    ∃ c : Choice i, d v u (f i) j ≤ log (v (factor u i c)) + 2 * h v (u i) := by
  by_cases h0 : j = 0
  · subst j
    refine ⟨none, ?_⟩
    rw [base_gain, dist_pole]
    exact le_add_of_nonneg_right (le_max_right _ _)
  by_cases h1 : j = 1
  · subst j
    rw [d, pf, p1]
    exact pair_gain v hu i none
  by_cases h2 : j = 2
  · subst j
    refine ⟨none, ?_⟩
    rw [base_gain, dist_zero]
    exact le_add_of_nonneg_left (sub_nonneg.mpr (le_max_left _ _))
  have hj3 : 3 ≤ j.val := (show ∀ j : Fin 10, j ≠ 0 → j ≠ 1 → j ≠ 2 → 3 ≤ j.val by decide) j h0 h1 h2
  have hji : j.val < 3 + i.val := hj
  let k : I := ⟨j.val - 3, by omega⟩
  have hk : k < i := by change j.val - 3 < i.val; omega
  have e : j = f k := Fin.ext (show j.val = 3 + (j.val - 3) by omega)
  rw [e, d, pf, pf]
  exact pair_gain v hu i (some ⟨k, hk⟩)

lemma select (hu : Good u) :
    ∃ a : Chart, ∀ i j, j < f i →
      d v u (f i) j ≤ log (v (factor u i (a i))) + 2 * h v (u i) := by
  classical
  have aux (i : I) : ∃ c : Choice i, ∀ j, j < f i →
      d v u (f i) j ≤ log (v (factor u i c)) + 2 * h v (u i) := by
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.Iio (f i))
      (d v u (f i)) ⟨0, Finset.mem_Iio.mpr (by change 0 < 3 + i.val; omega)⟩
    obtain ⟨c, hc⟩ := nearest v hu i j (Finset.mem_Iio.mp hj)
    exact ⟨c, fun k hk => (hmax k (Finset.mem_Iio.mpr hk)).trans hc⟩
  choose a ha using aux
  exact ⟨a, ha⟩

end GridChart

namespace GridChart
open GridArch Real
variable (v : V) {u : I → ℚ}

lemma log_jac (hu : Good u) (a : Chart) :
    log (v (jacobian u a)) = ∑ i, log (v (factor u i (a i))) := by
  rw [jacobian, map_prod]
  exact Real.log_prod fun i hi => (v.pos (Finset.prod_ne_zero_iff.mp (hu.jac_ne a) i hi)).ne'

lemma sum_size (u : I → ℚ) :
    ∑ i, log (size v (p u i)) = ∑ i, h v (u i) := by
  rw [Fin.sum_univ_add (a := 3) (b := 7), Fin.sum_univ_three]
  simp only [p, Fin.append_left, Fin.append_right, log_size]
  simp [size]

end GridChart


noncomputable section
namespace GridChart
open Real

def growth (v : V) (u : I → ℚ) (a : Chart) : L → ℝ :=
  Fin.append (fun _ : Fin 3 => 0) (fun i : I => log (v (factor u i (a i))) + 2 * h v (u i))

lemma growth_free (v : V) (u : I → ℚ) (a : Chart) (i : I) :
    growth v u a (f i) = log (v (factor u i (a i))) + 2 * h v (u i) :=
  Fin.append_right _ _ _

lemma growth_sum (v : V) {u : I → ℚ} (hu : Good u) (a : Chart) :
    (∑ i, growth v u a i) = log (v (jacobian u a)) + 2 * ∑ i, h v (u i) := by
  rw [Fin.sum_univ_add (a := 3) (b := 7) (growth v u a), log_jac v hu a]
  simp only [growth, Fin.append_left, Fin.append_right, Finset.sum_const_zero, zero_add,
    Finset.sum_add_distrib, Finset.mul_sum]

theorem arch_choice (v : V) {u : I → ℚ} (hu : Good u) :
    ∃ a : Chart, 5 * (∑ i, h v (u i)) - 1800 * log 2 ≤
      250 * log (v (jacobian u a)) +
        104 * GridArch.mixed (fun i j => log (v (GridArch.det (p u i) (p u j)))) -
        5 * GridArch.same (fun i j => log (v (GridArch.det (p u i) (p u j)))) := by
  obtain ⟨a, ha⟩ := select v hu
  refine ⟨a, ?_⟩
  have pole (i : I) : h v (u i) ≤ growth v u a (f i) := by
    rw [growth_free]
    exact (dist_pole v u i).symm.trans_le (ha i 2 (by change 2 < 3 + i.val; omega))
  have nn (i : L) : 0 ≤ growth v u a i := by
    refine Fin.addCases (m := 3) (n := 7) (motive := fun j => 0 ≤ growth v u a j) ?_ ?_ i
    · intro j
      simp [growth]
    · intro j
      exact le_trans (le_max_right _ _) (pole j)
  have up (i k : L) (hk : k < i) : d v u i k ≤ growth v u a i := by
    revert hk
    refine Fin.addCases (m := 3) (n := 7)
      (motive := fun j => k < j → d v u j k ≤ growth v u a j) ?_ ?_ i
    · intro j hkj
      have cases_fixed : ∀ (j : Fin 3) (k : Fin 10), k < j.castAdd 7 →
          (j.castAdd 7 = 1 ∧ k = 0) ∨ (j.castAdd 7 = 2 ∧ k = 0) ∨
          (j.castAdd 7 = 2 ∧ k = 1) := by decide
      have hz := cases_fixed j k hkj
      apply le_trans _ (nn _)
      rw [d, GridArch.delta_symm]
      change d v u k (j.castAdd 7) ≤ 0
      rcases hz with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
      · rw [e, (fixed v u).1]
      · rw [e, (fixed v u).2.1]
      · rw [e, (fixed v u).2.2]
    · intro j hkj
      change d v u (f j) k ≤ growth v u a (f j)
      rw [growth_free]
      exact ha j k hkj
  have hlo (i j : L) (hne : i ≠ j) : -log 2 ≤ d v u i j :=
    GridArch.delta_lower v (b := 2) (by norm_num) (GridArch.arch_sub v) (pt_pos v u i)
      (pt_pos v u j) (det_ne hu i j hne)
  have tri (i j k : L) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      min (d v u i k) (d v u j k) ≤ d v u i j + log 2 :=
    GridArch.delta_tri v (b := 2) (by norm_num) (GridArch.arch_sub v)
      (pt_pos v u i) (pt_pos v u j) (pt_pos v u k)
      (det_ne hu i j hij) (det_ne hu i k hik) (det_ne hu j k hjk)
  have g := GridArch.gain (d v u) (growth v u a) (log 2) (log_nonneg (by norm_num))
    hlo (fun i j => GridArch.delta_symm v _ _) tri (fixed v u) nn up
  have w := GridArch.weighted (fun i => log (GridArch.size v (p u i)))
    (fun i j => log (v (GridArch.det (p u i) (p u j))))
  change 104 * GridArch.mixed (d v u) - 5 * GridArch.same (d v u) =
    500 * (∑ i, log (GridArch.size v (p u i))) -
      104 * GridArch.mixed (fun i j => log (v (GridArch.det (p u i) (p u j)))) +
      5 * GridArch.same (fun i j => log (v (GridArch.det (p u i) (p u j)))) at w
  rw [sum_size] at w
  have ht : (∑ i, h v (u i)) ≤ ∑ i, growth v u a i := by
    rw [Fin.sum_univ_add (a := 3) (b := 7) (growth v u a)]
    exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => nn _)
      (Finset.sum_le_sum fun i _ => pole i)
  linarith only [w, g, ht, growth_sum v hu a]

end GridChart


noncomputable section
namespace GridChart
open GridCut Real Finset

def minors (v : V) (u : I → ℚ) (i j : L) := log (v (GridArch.det (p u i) (p u j)))

lemma weighted (v : V) (u : I → ℚ) :
    104 * GridArch.mixed (d v u) - 5 * GridArch.same (d v u) =
      500 * (∑ i, h v (u i)) - 104 * GridArch.mixed (minors v u) +
        5 * GridArch.same (minors v u) := by
  rw [← sum_size v u]
  exact GridArch.weighted _ (minors v u)

variable {δ : Distances} {r : ℝ} {v : V} {u : I → ℚ}
    (hr : 0 < r) (hu : Good u) (huδ : Ultrametric δ)
    (e : ∀ i j, d v u i j = (δ i j : ℝ) * r)

include hr e in
lemma h_le (i : I) : h v (u i) ≤ maxDepth δ * r := by
  rw [← dist_pole, e]
  apply mul_le_mul_of_nonneg_right _ hr.le
  norm_cast
  exact (le_sup (f := δ (f i)) (mem_Iio.mpr
    (show (2 : L) < f i from (show 2 < 3 + i.val by omega)))).trans (M_le _ _)

include hr e in
lemma unit_of_no_depth (hz : maxDepth δ = 0) (hu : Good u) (i : I) : v (u i) = 1 := by
  have hl := h_le hr e i
  rw [hz, Nat.cast_zero, zero_mul] at hl
  have he : h v (u i) = 0 := le_antisymm hl (le_max_right _ _)
  have hx : δ (f i) 0 ≤ maxDepth δ := by
    exact (le_sup (f := δ (f i)) (mem_Iio.mpr (show (0 : L) < f i from
      (show 0 < 3 + i.val by omega)))).trans (M_le _ _)
  have heq := e (f i) 0
  rw [dist_zero, he, show δ (f i) 0 = 0 by omega] at heq
  have hz' : log (v (u i)) = 0 := by simpa using heq
  exact (Real.exp_log (v.pos (hu.nz i))).symm.trans ((congrArg Real.exp hz').trans Real.exp_zero)

include hr hu huδ e in
lemma finite_select :
    ∃ a : Chart,
      (maxDepth δ = 0 → ∀ i, v (coord u i (a i)) = 1) ∧
      (∑ i : L, (M δ i : ℝ)) * r ≤ log (v (jacobian u a)) + 2 * ∑ i, h v (u i) := by
  have eroot (j : L) (hj : j < 3) : M δ j = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine Finset.sup_le fun k hk => ?_
    exact (huδ.anchors j k hj (lt_trans (mem_Iio.mp hk) hj) (mem_Iio.mp hk).ne').le
  have esum : ∑ i : L, (M δ i : ℝ) = ∑ i : I, (M δ (f i) : ℝ) := by
    rw [Fin.sum_univ_add (a := 3) (b := 7), Fin.sum_univ_three]
    change ((M δ 0 : ℝ) + M δ 1 + M δ 2) + _ = _
    rw [eroot 0 (by decide), eroot 1 (by decide), eroot 2 (by decide)]
    simp [f]
  by_cases hz : maxDepth δ = 0
  · refine ⟨base, fun _ i => unit_of_no_depth hr e hz hu i, ?_⟩
    have heq (j : L) : M δ j = 0 := Nat.eq_zero_of_le_zero ((M_le _ _).trans hz.le)
    have hunit := unit_of_no_depth hr e hz hu
    rw [log_jac v hu]
    simp [heq, base, factor, h, hunit]
  obtain ⟨a, ha⟩ := select v hu
  refine ⟨a, fun h0 => (hz h0).elim, ?_⟩
  rw [esum, log_jac v hu, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨j,hj,hj'⟩ := Finset.exists_mem_eq_sup (Finset.Iio (f i))
    (show (Finset.Iio (f i)).Nonempty from ⟨0, mem_Iio.mpr
      (show 0 < 3 + i.val by omega)⟩) (δ (f i))
  have ht := ha i j (mem_Iio.mp hj)
  rw [e] at ht
  rw [M, hj']
  exact ht

include hr hu huδ e in
theorem finite_choice (hp : RectEven (fun i j => (δ (X i) (Y j) : ℤ))) :
    ∃ a : Chart, ∀ c : ℝ, c ≤ r → ((∀ i, v (coord u i (a i)) = 1) → c = 0) →
      (5 / 7 : ℝ) * (∑ i, h v (u i)) ≤
      250 * (log (v (jacobian u a)) - c) +
        104 * GridArch.mixed (minors v u) - 5 * GridArch.same (minors v u) := by
  obtain ⟨a, ha, hl⟩ := finite_select hr hu huδ e
  refine ⟨a, fun c hc hc0 => ?_⟩
  have htot : (∑ i, h v (u i)) ≤ 7 * ((maxDepth δ : ℝ) * r) := by
    simpa [I] using Finset.sum_le_sum (s := univ) (fun i _ => h_le hr e i)
  have hmx : GridArch.mixed (d v u) = (mixed δ : ℝ) * r := by
    unfold GridArch.mixed mixed
    simp only [e, Int.cast_sum, Int.cast_natCast, Finset.sum_mul]
    rfl
  have hsm : GridArch.same (d v u) = (same δ : ℝ) * r := by
    unfold GridArch.same same
    simp only [e, Int.cast_sum, Int.cast_add, Int.cast_natCast, Finset.sum_mul, add_mul]
    rfl
  have hw := weighted v u
  rw [hmx, hsm] at hw
  have bound := huδ.gain hp
  have hb : 5 * (maxDepth δ : ℝ) ≤
      250 * ((∑ i, (M δ i : ℝ)) - (if maxDepth δ = 0 then 0 else 1)) -
        104 * (mixed δ : ℝ) + 5 * (same δ : ℝ) := by
    split at bound <;> split <;> first | contradiction | exact_mod_cast bound
  have hcost : c ≤ (if maxDepth δ = 0 then (0 : ℝ) else 1) * r := by
    split
    next h0 => simp [hc0 (ha h0)]
    next => simpa using hc
  linarith only [htot, hl, hw, hcost, mul_le_mul_of_nonneg_right hb hr.le]

end GridChart


noncomputable section
namespace GridChart

open GridArch Real
open GridCut (Distances X Y RectEven)

private lemma log_scaled (v : V) {r : ℝ} (hr : 0 < r)
    (hv : ∀ s t, v (s - t) ≤ 1 * max (v s) (v t))
    (disc : ∀ z, ∃ n : ℤ, Real.log (v z) = n * r)
    {u : I → ℚ} (hu : Good u) (i j : L) :
    ∃ n : ℕ, d v u i j = (n : ℝ) * r := by
  have hsize (P : Point) : ∃ a : ℤ, log (size v P) = a * r := by
    unfold size
    rcases le_total (v P.1) (v P.2) with h | h
    · rw [max_eq_right h]
      exact disc P.2
    · rw [max_eq_left h]
      exact disc P.1
  have h0 : 0 ≤ d v u i j := by
    by_cases hij : i = j
    · subst j
      have h1 : 1 ≤ size v (p u i) := by
        refine Fin.addCases (m := 3) (n := 7) (motive := fun k => 1 ≤ size v (p u k)) ?_ ?_ i
        · intro k
          fin_cases k
          · change 1 ≤ size v (p u 0)
            simp [size]
          · change 1 ≤ size v (p u 1)
            simp [size]
          · change 1 ≤ size v (p u 2)
            simp [size]
        · intro k
          rw [show p u (Fin.natAdd 3 k) = (u k, 1) from pf u k]
          exact le_trans (map_one v).symm.le (le_max_right _ _)
      simpa [d, delta, det] using add_nonneg (Real.log_nonneg h1) (Real.log_nonneg h1)
    · simpa only [d, Real.log_one, neg_zero] using
        delta_lower v zero_lt_one hv (pt_pos v u i) (pt_pos v u j) (det_ne hu i j hij)
  obtain ⟨a, ha⟩ := hsize (p u i)
  obtain ⟨b, hb⟩ := hsize (p u j)
  obtain ⟨c, hc⟩ := disc (det (p u i) (p u j))
  have he : d v u i j = ((a + b - c : ℤ) : ℝ) * r := by
    rw [d, delta, ha, hb, hc, Int.cast_sub, Int.cast_add, sub_mul, add_mul]
  rw [he] at h0
  have hn : 0 ≤ a + b - c := by
    have hx := nonneg_of_mul_nonneg_left h0 hr
    exact_mod_cast hx
  exact ⟨(a+b-c).toNat, by rw [he, ← Int.cast_natCast, Int.toNat_of_nonneg hn]⟩

private lemma square_log (v : V) {r : ℝ} (disc : ∀ z, ∃ n : ℤ, Real.log (v z) = n * r)
    {a b c d : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hs : IsSquare (a * b / (c * d))) :
    ∃ n : ℤ, log (v a) + log (v b) - (log (v c) + log (v d)) = 2 * n * r := by
  obtain ⟨z, hz⟩ := hs
  obtain ⟨n, hn⟩ := disc z
  refine ⟨n, ?_⟩
  have he := congrArg (fun q : ℚ => log (v q)) hz
  change log (v (a * b / (c * d))) = log (v (z * z)) at he
  rw [← sq z, map_div₀, map_mul, map_mul, Real.log_div (mul_pos (v.pos ha) (v.pos hb)).ne'
    (mul_pos (v.pos hc) (v.pos hd)).ne', Real.log_mul (v.pos ha).ne' (v.pos hb).ne',
    Real.log_mul (v.pos hc).ne' (v.pos hd).ne', map_pow, Real.log_pow, hn] at he
  rw [he, Nat.cast_ofNat, mul_assoc]

theorem depths (v : V) {r : ℝ} (hr : 0 < r)
    (hv : ∀ s t, v (s - t) ≤ 1 * max (v s) (v t))
    (disc : ∀ z, ∃ n : ℤ, Real.log (v z) = n * r)
    {u : I → ℚ} (hu : Good u)
    (hsq : ∀ i j k l : Fin 5, IsSquare
      ((det (p u (X i)) (p u (Y j)) * det (p u (X k)) (p u (Y l))) /
       (det (p u (X i)) (p u (Y l)) * det (p u (X k)) (p u (Y j))))) :
    ∃ δ : Distances, GridCut.Ultrametric δ ∧ RectEven (fun i j => (δ (X i) (Y j) : ℤ)) ∧
      ∀ i j, d v u i j = (δ i j : ℝ) * r := by
  choose δ hd using log_scaled v hr hv disc hu
  refine ⟨δ, GridCut.of_three ?_ ?_ ?_, ?_, hd⟩
  · intro i j
    have hs : d v u i j = d v u j i := delta_symm v _ _
    rw [hd, hd] at hs
    exact_mod_cast mul_right_cancel₀ hr.ne' hs
  · intro i j k hij hik hjk
    have ht : min (d v u i k) (d v u j k) ≤ d v u i j := by
      simpa only [d, Real.log_one, add_zero] using delta_tri v zero_lt_one hv
        (pt_pos v u i) (pt_pos v u j) (pt_pos v u k)
        (det_ne hu i j hij) (det_ne hu i k hik) (det_ne hu j k hjk)
    rw [hd, hd, hd, ← min_mul_of_nonneg _ _ hr.le, ← Nat.cast_min] at ht
    exact_mod_cast (mul_le_mul_iff_left₀ hr).mp ht
  · have ha (i j : L) (e : d v u i j = 0) : δ i j = 0 := by
      rw [hd] at e
      exact_mod_cast (mul_eq_zero.mp e).resolve_right hr.ne'
    obtain ⟨a, b, c⟩ := fixed v u
    exact ⟨ha _ _ a, ha _ _ b, ha _ _ c⟩
  · intro i j k l
    have hn (a b : Fin 5) : det (p u (X a)) (p u (Y b)) ≠ 0 :=
      det_ne hu _ _ (ne_of_lt (show X a < Y b from (show a.val < 5 + b.val by omega)))
    obtain ⟨n, he⟩ := square_log v disc (hn i j) (hn k l) (hn i l) (hn k j) (hsq i j k l)
    refine ⟨-n, ?_⟩
    have hf : (δ (X i) (Y j) : ℝ) + δ (X k) (Y l) - δ (X i) (Y l) - δ (X k) (Y j)
        = 2 * -(n : ℝ) := by
      apply mul_right_cancel₀ hr.ne'
      rw [sub_mul, sub_mul, add_mul, ← hd, ← hd, ← hd, ← hd]
      unfold d delta
      linarith only [he]
    apply Int.cast_injective (α := ℝ)
    simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat,
      Int.cast_neg]
    exact hf

end GridChart
