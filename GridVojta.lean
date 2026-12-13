module

public import GridDescent
public import Access
public import OAI.NumberTheory.Vojta.Geometry.Boundary.ChartBounds
public import OAI.NumberTheory.Transcendence.Shared.FieldDerivation
public import OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerBound

@[expose] public section

/-!
# The chart bound of openai/math applied to square grids

`grid_bound_charge` (`Access.lean`) is `Menu.bound_charge` applied to `Jacobian.integerJacobianBound`,
from openai/math (https://github.com/openai/math, commit `0a7d702`). `GridChart.obstruction` proves
`Erdos885.GridObstruction` from it (`Proof.md`, Summing the bounds).
-/

/-! Specialize OpenAI's Vojta chart bound to the rational square grid. -/
noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.Boundary
open Filter
namespace GridChart
open GridDescent (Sample heightSum Generic)

def out (a : Chart) (i : I) (s : Sample) := coord s.val i (a i)
def jacVal (a : Chart) (s : Sample) := jacobian s.val a

lemma ratHeight (z : ℚ) : height z = Height.logHeight₁ z := by
  simp [height_eq]

lemma height_le (i : I) (s : Sample) : height (s.val i) ≤ heightSum s := by
  rw [ratHeight]
  exact Finset.single_le_sum (f := fun j => Height.logHeight₁ (GridDescent.coord j s))
    (fun _ _ => Height.zero_le_logHeight₁ _) (Finset.mem_univ i)

lemma bound_coord (s : Sample) (hs : Real.log 2 ≤ heightSum s) (i : I) (c : Choice i) :
    height (coord s.val i c) ≤ 4 * heightSum s := by
  have hx := height_le i s
  have hn := height_nonneg (s.val i)
  rcases c with _ | ⟨k,b⟩
  · rw [coord]; linarith
  have ha : height (anchor s.val k) ≤ heightSum s := by
    cases k with
    | none => simp only [anchor, height_one]; exact hn.trans hx
    | some j => exact height_le j.val s
  have hsub := height_sub_le (s.val i) (anchor s.val k)
  cases b
  · rw [coord]; linarith
  · rw [coord]
    exact (height_div_le _ _).trans (by linarith)

variable (μ : Scale Sample)

def genericPoint (i : I) : μ.K := μ.q (GridDescent.coord i)

lemma q_anchor {i : I} (k : Anchor i) :
    μ.q (fun s => anchor s.val k) = anchor (genericPoint μ) k := by
  cases k with
  | none => exact map_one μ.q
  | some j => rfl

lemma q_coord (i : I) (c : Choice i) :
    μ.q (fun s => coord s.val i c) = coord (genericPoint μ) i c := by
  have e (k : Anchor i) :
      μ.q (fun s => s.val i - anchor s.val k) =
      genericPoint μ i - anchor (genericPoint μ) k := by
    rw [← q_anchor]
    exact map_sub μ.q (GridDescent.coord i) _
  rcases c with _ | ⟨k,b⟩
  · rfl
  cases b
  · exact e k
  · exact congrArg (fun t => t / genericPoint μ i) (e k)

lemma q_factor (i : I) (c : Choice i) :
    μ.q (fun s => factor s.val i c) = factor (genericPoint μ) i c := by
  rcases c with _ | ⟨k,b⟩
  · rfl
  have e := q_coord μ i (some (k, false))
  cases b
  · exact congrArg Inv.inv e
  · exact congrArg₂ (fun a b => a / (genericPoint μ i * b)) (q_anchor μ k) e

lemma q_jacobian (a : Chart) :
    μ.q (jacVal a) = jacobian (genericPoint μ) a := by
  have eq : jacVal a = ∏ i, (fun s : Sample => factor s.val i (a i)) := by
    funext s
    rw [Finset.prod_apply]
    rfl
  rw [eq, map_prod]
  exact Finset.prod_congr rfl fun i _ => q_factor μ i (a i)

lemma generic_good : Good (genericPoint μ) := by
  constructor
  · intro i
    exact Scale.q_ne_zero.mpr (Eventually.of_forall fun s => (GridDescent.good s.property).nz i)
  · intro i
    apply sub_ne_zero.mp
    rw [genericPoint, ← map_one μ.q, ← map_sub]
    exact Scale.q_ne_zero.mpr (Eventually.of_forall fun s =>
      sub_ne_zero.mpr ((GridDescent.good s.property).one i))
  · intro i j hij
    by_contra hn
    have e : μ.q (GridDescent.coord i - GridDescent.coord j) ≠ 0 :=
      Scale.q_ne_zero.mpr (Eventually.of_forall fun s =>
        sub_ne_zero.mpr ((GridDescent.good s.property).inj.ne hn))
    exact e ((map_sub _ _ _).trans (sub_eq_zero.mpr hij))

lemma generated (i : I) (c : Choice i) :
    coord (genericPoint μ) i c ∈ IntermediateField.adjoin ℚ (Set.range (genericPoint μ)) := by
  let E := IntermediateField.adjoin ℚ (Set.range (genericPoint μ))
  have hx (j) : genericPoint μ j ∈ E := IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  rcases c with _ | ⟨k,b⟩
  · exact hx i
  have hk : anchor (genericPoint μ) k ∈ E := by
    cases k with
    | none => exact E.one_mem
    | some j => exact hx j
  cases b
  · exact E.sub_mem (hx i) hk
  · exact E.div_mem (E.sub_mem (hx i) hk) (hx i)

theorem exists_menu (hg : Generic μ.l) (hH : μ.H = heightSum) :
    ∃ M : Menu μ I Chart, M.y = out ∧ M.j = jacVal := by
  have hi : AlgebraicIndependent ℚ (genericPoint μ) :=
    hg.independent μ.q (fun {_} => Scale.q_ne_zero)
  choose D hD using fun i : I =>
    OAI.NumberTheory.Transcendence.FieldDerivation.derivation_of_independent hi
      (fun j => if i = j then 1 else 0)
  refine ⟨{ D := D, y := out, j := jacVal, base := base
            jacobian := ?_, j_ne := ?_, moderate := ?_, generates := ?_ }, rfl, rfl⟩
  · intro a
    rw [q_jacobian]
    have e : (fun i => μ.q (out a i)) = fun i => coord (genericPoint μ) i (a i) :=
      funext fun i => q_coord μ i (a i)
    rw [e]
    exact (det_eq D hD (generic_good μ) a).symm
  · intro a
    rw [q_jacobian]
    exact (generic_good μ).jac_ne a
  · intro a i
    apply Scale.moderate_of_bound
    refine ⟨4, ?_⟩
    filter_upwards [μ.tends.eventually (eventually_ge_atTop (Real.log 2))] with s hs
    rw [hH] at hs ⊢
    exact bound_coord s hs i (a i)
  · intro a i
    change μ.q (fun s => coord s.val i (a i)) ∈
      IntermediateField.adjoin ℚ (Set.range (genericPoint μ))
    rw [q_coord]
    exact generated μ i (a i)
end GridChart


/-! Square differences via OpenAI's Vojta proof, family 383 at 0a7d702. -/
noncomputable section
namespace GridChart
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Boundary
open GridDescent (Sample Generic heightSum)
open Filter

def fee (s : Sample) (a : Chart) (w : Place ℚ) :=
  logv w (jacVal a s) - charge w (fun i => out a i s)

def corr (s : Sample) (w : Place ℚ) :=
  104 * GridArch.mixed (minors w.abv s.val) - 5 * GridArch.same (minors w.abv s.val)

lemma place_choice (s : Sample) (w : Place ℚ) : ∃ a : Chart,
    (5 / 7 : ℝ) * (∑ i, h w.abv (s.val i)) - arch w (1800 * Real.log 2) ≤
      250 * fee s a w + corr s w := by
  classical
  have hu := GridDescent.good s.property
  cases w with
  | inf w =>
    obtain ⟨a, ha⟩ := arch_choice w.val hu
    refine ⟨a, ?_⟩
    have hn : 0 ≤ ∑ i, h w.val (s.val i) :=
      Finset.sum_nonneg fun _ _ => le_max_right _ _
    simp only [fee, corr, charge, arch, isArch_place, Place.isInf_inf, ite_true, sub_zero,
      logv, Place.abv_inf, jacVal]
    change 5 * (∑ i, h w.val (s.val i)) - 1800 * Real.log 2 ≤
      250 * Real.log (w.val (jacobian s.val a)) + 104 * GridArch.mixed (minors w.val s.val) -
        5 * GridArch.same (minors w.val s.val) at ha
    linarith only [ha, hn]
  | fin w =>
    have hp := step_pos w
    have hv (x y : ℚ) : w.abv (x - y) ≤ 1 * max (w.abv x) (w.abv y) := by
      simpa [sub_eq_add_neg] using w.isNonarchimedean x (-y)
    have disc (z : ℚ) : ∃ n : ℤ, Real.log (w.abv z) = n * step w := by
      refine ⟨-ord w z, ?_⟩
      rw [Int.cast_neg, neg_mul]
      exact logv_fin w z
    obtain ⟨δ, hδ, hpδ, he⟩ := depths w.abv hp hv disc hu
      (GridDescent.det_rectangle_square s.property)
    obtain ⟨a, ha⟩ := finite_choice hp hu hδ he hpδ
    refine ⟨a, ?_⟩
    have hcost : charge (.fin w) (fun i => out a i s) ≤ step w := by
      rw [charge]
      split
      · exact hp.le
      · exact le_rfl
    specialize ha _ hcost (fun heq => ite_eq_left heq)
    simp only [fee, corr, arch, isArch_place, Place.not_isInf_fin, ite_false, sub_zero,
      logv, Place.abv_fin, jacVal]
    linarith only [ha]

lemma mean_zero_sum {ι : Type} (t : Finset ι) {F : ι → Place ℚ → ℝ}
    (hf : ∀ i, HasMean (F i) 0) : HasMean (fun w => ∑ i ∈ t, F i w) 0 := by
  simpa using hasMean_sum (s := t) (f := F) (m := fun _ => 0) (fun i _ => hf i)

lemma corr_mean (s : Sample) : HasMean (corr s) 0 := by
  have z (i j : L) : HasMean (fun w : Place ℚ => minors w.abv s.val i j) 0 :=
    hasMean_logv _
  have hm : HasMean (fun w : Place ℚ => GridArch.mixed (minors w.abv s.val)) 0 :=
    mean_zero_sum _ fun i => mean_zero_sum _ fun j => z (GridArch.x i) (GridArch.y j)
  have hs : HasMean (fun w : Place ℚ => GridArch.same (minors w.abv s.val)) 0 := by
    unfold GridArch.same
    refine mean_zero_sum _ fun i => mean_zero_sum _ fun j => ?_
    simpa only [zero_add] using
      (z (GridArch.x i) (GridArch.x j)).add (z (GridArch.y i) (GridArch.y j))
  unfold corr
  simpa only [mul_zero, sub_zero] using (hm.const_mul 104).sub (hs.const_mul 5)

theorem lower (s : Sample) : ∃ c : Place ℚ → Chart,
    5 / 7 * heightSum s - 1800 * Real.log 2 ≤ 250 * mean (fun w => fee s (c w) w) := by
  choose c hc using place_choice s
  have light : Light (fun w => fee s (c w) w) := by
    exact light_choice c fun a => (hasMean_logv (jacVal a s)).light.sub
      (light_charge (y := fun i => out a i s) fun i => (GridDescent.good s.property).coord_ne i (a i))
  have hh : HasMean (fun w : Place ℚ => ∑ i, h w.abv (s.val i)) (heightSum s) := by
    refine hasMean_sum (s := Finset.univ) (m := fun i => Height.logHeight₁ (s.val i))
      (f := fun i (w : Place ℚ) => h w.abv (s.val i)) ?_
    intro i _
    rw [← ratHeight]
    exact hasMean_pos_logv _
  refine ⟨c, ?_⟩
  have r := ((hh.const_mul (5/7)).sub (hasMean_arch (1800 * Real.log 2))).le
    ((light.hasMean.const_mul 250).add (corr_mean s)) hc
  simpa only [add_zero] using r

theorem obstruction : Erdos885.GridObstruction := by
  apply GridDescent.grid_obstruction_infinity
  by_contra hn
  obtain ⟨U, hg⟩ := GridDescent.generic_ultrafilter hn
  let μ : Scale Sample := ⟨U, heightSum, hg.height_tendsto⟩
  obtain ⟨M, hy, hj⟩ := exists_menu μ hg rfl
  choose c hc using lower
  have bound := grid_bound_charge M c
    (show 0 < (1 / 1000 : ℝ) by norm_num)
  obtain ⟨s, hs, hbig⟩ := (bound.and
    (μ.tends.eventually (eventually_ge_atTop (5000 * Real.log 2)))).exists
  have heq : M.gain charge s (c s) = fun w => fee s (c s w) w := by
    funext w
    change logv w (M.j (c s w) s) - charge w (fun i => M.y (c s w) i s) =
      logv w (jacVal (c s w) s) - charge w (fun i => out (c s w) i s)
    rw [hy, hj]
  rw [heq] at hs
  change 5000 * Real.log 2 ≤ heightSum s at hbig
  change _ ≤ 1 / 1000 * heightSum s at hs
  linarith only [hc s, hs, hbig, Real.log_pos (show (1 : ℝ) < 2 by norm_num)]

end GridChart
