module

public import Mathlib
public import Alpoge.UniformBombieriLang

@[expose] public section

/-!
# Four square conditions: a uniform count from the uniform Bombieri–Lang statement

`card_le_of_uniformBombieriLang` proves, from the `Count` part of `UniformBombieriLang.Statement`
(stated by L. Alpöge), that for four distinct rationals `s₀, …, s₃` at most `ack 23 6` rationals
`x` make every `x + s_j` a rational square.

The set `X = {(x, y₀, …, y₃) : y_j ^ 2 = x + s_j}` in `ℂ⁵` is cut out by four quadrics. A point
`ξ` of `X` over a field `L ⊇ ℂ` generates a field `ℂ(ξ)` of general type in the sense of
`BirationalTypes.GeneralType`:

* if `ξ₀` is algebraic over `ℂ`, then `ℂ(ξ)` is algebraic and the empty transcendence basis works;
* if `ξ₀` is transcendental, then `z = y₀` is a transcendence basis, `d/dy₀` extends from
  `ℂ(y₀)` to the finite extension `ℂ(ξ)`, and the forms `g = 1 / (y₁ y₂ y₃)` and `g * y₀` are
  regular at every valuation ring that contains `ℂ`.

The rational points `(x, √(x + s_j))` of `X` then number at most `ack 23 (5 + 1)`.
-/

namespace AbcCond.FourSquaresUBL

open Polynomial

/-! ## The derivation `d/dX` on rational functions -/

section RatFuncDeriv

/-- `RatFunc K` with its field structure only. This keeps one `ℤ`-algebra structure. -/
def RF (K : Type) [Field K] : Type := RatFunc K

noncomputable instance (K : Type) [Field K] : Field (RF K) := inferInstanceAs (Field (RatFunc K))

instance (K : Type) [Field K] [CharZero K] : CharZero (RF K) :=
  inferInstanceAs (CharZero (RatFunc K))

/-- `p ↦ (p, p')` into the trivial square-zero extension. -/
noncomputable def polyTsze (K : Type) [Field K] :
    K[X] →+* TrivSqZeroExt (RatFunc K) (RatFunc K) where
  toFun p := TrivSqZeroExt.inl (algebraMap K[X] (RatFunc K) p) +
    TrivSqZeroExt.inr (algebraMap K[X] (RatFunc K) (derivative p))
  map_one' := by
    refine TrivSqZeroExt.ext ?_ ?_ <;>
      simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_one,
        TrivSqZeroExt.snd_one, map_one, derivative_one, map_zero, add_zero]
  map_mul' p q := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        TrivSqZeroExt.fst_mul, map_mul, add_zero]
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
        derivative_mul, map_add, map_mul, smul_eq_mul, op_smul_eq_mul, add_zero, zero_add]
      ring
  map_zero' := by
    refine TrivSqZeroExt.ext ?_ ?_ <;>
      simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_zero,
        TrivSqZeroExt.snd_zero, map_zero, add_zero]
  map_add' p q := by
    refine TrivSqZeroExt.ext ?_ ?_ <;>
      simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, map_add,
        add_zero, zero_add]

lemma polyTsze_fst (K : Type) [Field K] (p : K[X]) :
    (polyTsze K p).fst = algebraMap K[X] (RatFunc K) p := by
  simp only [polyTsze, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, TrivSqZeroExt.fst_add,
    TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]

lemma polyTsze_snd (K : Type) [Field K] (p : K[X]) :
    (polyTsze K p).snd = algebraMap K[X] (RatFunc K) (derivative p) := by
  simp only [polyTsze, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, TrivSqZeroExt.snd_add,
    TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

/-- `f ↦ (f, f')` on `RatFunc K`, by the universal property of the fraction field. -/
noncomputable def ratTsze (K : Type) [Field K] :
    RatFunc K →+* TrivSqZeroExt (RatFunc K) (RatFunc K) :=
  IsLocalization.lift (M := nonZeroDivisors K[X]) (g := polyTsze K) (fun y => by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, polyTsze_fst]
    exact isUnit_iff_ne_zero.2 (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.2))

lemma ratTsze_algebraMap (K : Type) [Field K] (p : K[X]) :
    ratTsze K (algebraMap K[X] (RatFunc K) p) = polyTsze K p :=
  IsLocalization.lift_eq _ p

lemma ratTsze_fst (K : Type) [Field K] (f : RatFunc K) : (ratTsze K f).fst = f := by
  have : (TrivSqZeroExt.fstHom K (RatFunc K) (RatFunc K)).toRingHom.comp (ratTsze K) =
      RingHom.id _ := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors K[X])
    refine RingHom.ext fun p => ?_
    simp only [RingHom.comp_apply, ratTsze_algebraMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      TrivSqZeroExt.fstHom_apply, polyTsze_fst, RingHom.id_apply]
  exact congrArg (fun φ => φ f) this

lemma ratTsze_snd_mul (K : Type) [Field K] (f g : RatFunc K) :
    (ratTsze K (f * g)).snd = f * (ratTsze K g).snd + g * (ratTsze K f).snd := by
  rw [map_mul, TrivSqZeroExt.snd_mul, ratTsze_fst, ratTsze_fst, smul_eq_mul, op_smul_eq_mul]
  ring

noncomputable instance (K : Type) [Field K] : Differential (RF K) where
  deriv :=
    { toFun := fun f => ((ratTsze K f).snd : RatFunc K)
      map_add' := fun f g =>
        (congrArg TrivSqZeroExt.snd (map_add (ratTsze K) f g)).trans (TrivSqZeroExt.snd_add _ _)
      map_smul' := fun n f =>
        (congrArg TrivSqZeroExt.snd (map_zsmul (ratTsze K) n f)).trans
          (TrivSqZeroExt.snd_smul _ _)
      map_one_eq_zero' :=
        (congrArg TrivSqZeroExt.snd (map_one (ratTsze K))).trans TrivSqZeroExt.snd_one
      leibniz' := fun f g => ratTsze_snd_mul K f g }

lemma deriv_algebraMap (K : Type) [Field K] (p : K[X]) :
    Differential.deriv (show RF K from algebraMap K[X] (RatFunc K) p) =
      (show RF K from algebraMap K[X] (RatFunc K) (derivative p)) := by
  change (ratTsze K (algebraMap K[X] (RatFunc K) p)).snd = _
  rw [ratTsze_algebraMap, polyTsze_snd]

end RatFuncDeriv

/-! ## Function fields of the four-square curves -/

section GeneralType

open UniformBombieriLang.BirationalTypes

variable {K : Type} [Field K] [Algebra ℂ K]

/-- Under `y_j ^ 2 = y₀ ^ 2 + c_j` with `y₀` transcendental, `d/dy₀` exists on `K`. -/
theorem exists_derivation (y : Fin 4 → K) (s : Fin 4 → ℂ)
    (hy : ∀ j, y j ^ 2 = y 0 ^ 2 + algebraMap ℂ K (s j - s 0))
    (htop : IntermediateField.adjoin ℂ (Set.range y) = ⊤) (htr : Transcendental ℂ (y 0)) :
    ∃ D : Derivation ℂ K K, D (y 0) = 1 := by
  classical
  let φ : ℂ[X] →ₐ[ℂ] K := aeval (y 0)
  have hφ : nonZeroDivisors ℂ[X] ≤ (nonZeroDivisors K).comap φ := fun p hp =>
    mem_nonZeroDivisors_of_ne_zero fun h =>
      nonZeroDivisors.ne_zero hp ((transcendental_iff.1 htr) p h)
  let σ : RatFunc ℂ →ₐ[ℂ] K := RatFunc.liftAlgHom φ hφ
  have hσ : ∀ p : ℂ[X], σ (algebraMap ℂ[X] (RatFunc ℂ) p) = aeval (y 0) p := by
    intro p
    have h := RatFunc.liftAlgHom_apply_div φ hφ p 1
    simpa [σ, φ] using h
  let τ : RF ℂ →+* K := show RF ℂ →+* K from σ.toRingHom
  have hτ : ∀ p : ℂ[X], τ (show RF ℂ from algebraMap ℂ[X] (RatFunc ℂ) p) = aeval (y 0) p := hσ
  let _ : Algebra (RF ℂ) K := τ.toAlgebra
  have halg : ∀ f : RF ℂ, algebraMap (RF ℂ) K f = τ f := fun _ => rfl
  -- `y j` is integral over `ℂ(y₀)`
  have hint : ∀ x ∈ Set.range y, IsIntegral (RF ℂ) x := by
    rintro _ ⟨j, rfl⟩
    let r : RF ℂ := show RF ℂ from
      algebraMap ℂ[X] (RatFunc ℂ) (X ^ 2 + Polynomial.C (s j - s 0))
    refine ⟨X ^ 2 - Polynomial.C r, monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, halg, hτ, hy j]
    simp
  let M := IntermediateField.adjoin (RF ℂ) (Set.range y)
  have hMfin : FiniteDimensional (RF ℂ) M := IntermediateField.finiteDimensional_adjoin hint
  have hM : M = ⊤ := by
    let S : IntermediateField ℂ K := Subfield.toIntermediateField M.toSubfield (fun c => by
      have : algebraMap ℂ K c = algebraMap (RF ℂ) K
          (show RF ℂ from algebraMap ℂ (RatFunc ℂ) c) := by
        rw [halg]; exact (σ.commutes c).symm
      rw [this]
      exact M.algebraMap_mem _)
    have hle : IntermediateField.adjoin ℂ (Set.range y) ≤ S :=
      IntermediateField.adjoin_le_iff.2 fun x hx =>
        (IntermediateField.subset_adjoin (RF ℂ) (Set.range y) hx : x ∈ M)
    rw [htop] at hle
    exact eq_top_iff.2 fun x _ => (hle (IntermediateField.mem_top : x ∈ ⊤) : x ∈ M)
  have hfin : FiniteDimensional (RF ℂ) K := by
    rw [hM] at hMfin
    exact LinearEquiv.finiteDimensional IntermediateField.topEquiv.toLinearEquiv
  let _ : Differential K := Differential.differentialFiniteDimensional (RF ℂ) K
  have hDA : DifferentialAlgebra (RF ℂ) K := Differential.differentialAlgebraFiniteDimensional
  have key : ∀ f : RF ℂ, Differential.deriv (τ f) = τ (Differential.deriv f) :=
    fun f => hDA.deriv_algebraMap f
  have hconst : ∀ c : ℂ, Differential.deriv (algebraMap ℂ K c) = 0 := by
    intro c
    have h1 : algebraMap ℂ K c =
        τ (show RF ℂ from algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C c)) := by
      rw [hτ, aeval_C]
    rw [h1, key, deriv_algebraMap, derivative_C]
    change σ (algebraMap ℂ[X] (RatFunc ℂ) 0) = 0
    simp
  refine ⟨
    { toFun := fun w => Differential.deriv w
      map_add' := fun a b => map_add _ a b
      map_smul' := fun c w => by
        simp only [RingHom.id_apply, Algebra.smul_def]
        rw [Derivation.leibniz, hconst, smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := Derivation.map_one_eq_zero _
      leibniz' := fun a b => Derivation.leibniz _ a b }, ?_⟩
  change Differential.deriv (y 0) = 1
  have h0 : y 0 = τ (show RF ℂ from algebraMap ℂ[X] (RatFunc ℂ) X) := by rw [hτ, aeval_X]
  rw [h0, key, deriv_algebraMap, derivative_X]
  change σ (algebraMap ℂ[X] (RatFunc ℂ) 1) = 1
  simp

lemma le_one_of_sq_le_one {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀] {x : Γ₀}
    (h : x ^ 2 ≤ 1) : x ≤ 1 := by
  by_contra hx
  exact absurd h (not_le.2 (one_lt_pow₀ (lt_of_not_ge hx) two_ne_zero))

lemma eq_one_of_sq_eq_one {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀] {x : Γ₀}
    (h : x ^ 2 = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with hx | hx | hx
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le hx two_ne_zero))
  · exact hx
  · exact absurd h (ne_of_gt (one_lt_pow₀ hx two_ne_zero))

/-- The forms `y₀ ^ (e + 1) / (y₀ y₁ y₂ y₃)`, `e ≤ 1`, are regular at every valuation that is at
most `1` on `ℂ` and equal to `1` on the differences `c_i - c_j`. -/
theorem regular_aux {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (D : Derivation ℂ K K) (y : Fin 4 → K) (c : Fin 4 → ℂ) (hD : D (y 0) = 1)
    (hy : ∀ j, y j ^ 2 = y 0 ^ 2 + algebraMap ℂ K (c j)) (hy0 : ∀ j, y j ≠ 0)
    (hcO : ∀ z : ℂ, v (algebraMap ℂ K z) ≤ 1)
    (hc : ∀ i j, i ≠ j → v (algebraMap ℂ K (c i - c j)) = 1)
    (e : ℕ) (he : e ≤ 1) :
    ∃ a u : K, v a ≤ 1 ∧ v u ≤ 1 ∧ y 0 ^ (e + 1) * (∏ i, y i)⁻¹ = a * D u := by
  classical
  have hDy : ∀ j, y j * D (y j) = y 0 := by
    intro j
    have h := congrArg D (hy j)
    rw [Derivation.leibniz_pow, map_add, Derivation.leibniz_pow, Derivation.map_algebraMap,
      add_zero, hD] at h
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, pow_one, mul_one,
      Nat.add_one_sub_one] at h
    apply mul_left_cancel₀ h2
    linear_combination h
  have hP : (∏ i, y i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hy0 i
  have hvP : v (∏ i, y i) = ∏ i, v (y i) := map_prod v _ _
  by_cases hA : v (y 0) ≤ 1
  · -- every `y j` is integral; at most one is a non-unit
    have hle : ∀ j, v (y j) ≤ 1 := by
      intro j
      apply le_one_of_sq_le_one
      rw [← map_pow, hy j]
      exact v.map_add_le (by rw [map_pow]; exact pow_le_one₀ zero_le hA) (hcO _)
    obtain ⟨j, hj, hothers⟩ : ∃ j, v (y j) ≤ 1 ∧ ∀ i, i ≠ j → v (y i) = 1 := by
      by_cases hex : ∃ j, v (y j) < 1
      · obtain ⟨j, hj⟩ := hex
        refine ⟨j, hj.le, fun i hij => ?_⟩
        apply eq_one_of_sq_eq_one
        have : y i ^ 2 = y j ^ 2 + algebraMap ℂ K (c i - c j) := by
          rw [hy i, hy j, map_sub]; ring
        rw [← map_pow, this, Valuation.map_add_eq_of_lt_right, hc i j hij]
        rw [hc i j hij, map_pow]
        exact pow_lt_one₀ zero_le hj two_ne_zero
      · push Not at hex
        exact ⟨0, hle 0, fun i _ => le_antisymm (hle i) (hex i)⟩
    have hvPj : v (∏ i, y i) = v (y j) := by
      rw [hvP, Finset.prod_eq_single j (fun i _ hij => hothers i hij) (by simp)]
    refine ⟨y j * y 0 ^ e * (∏ i, y i)⁻¹, y j, ?_, hj, ?_⟩
    · rw [map_mul, map_mul, map_inv₀, hvPj, map_pow, mul_comm (v (y j)), mul_assoc,
        mul_inv_cancel₀ ((Valuation.ne_zero_iff v).2 (hy0 j)), mul_one]
      exact pow_le_one₀ zero_le hA
    · linear_combination (-(y 0 ^ e * (∏ i, y i)⁻¹)) * hDy j
  · -- the points over `y₀ = ∞`
    push Not at hA
    have ht0 : v (y 0) ≠ 0 := (Valuation.ne_zero_iff v).2 (hy0 0)
    have hveq : ∀ j, v (y j) = v (y 0) := by
      intro j
      have hsq : v (y j) ^ 2 = v (y 0) ^ 2 := by
        rw [← map_pow, hy j, Valuation.map_add_eq_of_lt_left, map_pow]
        exact lt_of_le_of_lt (hcO _) (by rw [map_pow]; exact one_lt_pow₀ hA two_ne_zero)
      have h1 : (v (y j) * (v (y 0))⁻¹) ^ 2 = 1 := by
        rw [mul_pow, hsq, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ ht0)]
      have h2 := eq_one_of_sq_eq_one h1
      calc v (y j) = v (y j) * (v (y 0))⁻¹ * v (y 0) := by
            rw [mul_assoc, inv_mul_cancel₀ ht0, mul_one]
        _ = v (y 0) := by rw [h2, one_mul]
    have hvP4 : v (∏ i, y i) = v (y 0) ^ 4 := by
      rw [hvP, Finset.prod_congr rfl (fun i _ => hveq i), Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hinv : y 0 * D (y 0)⁻¹ = -(y 0)⁻¹ := by
      have h := congrArg D (mul_inv_cancel₀ (hy0 0))
      rw [Derivation.leibniz, Derivation.map_one_eq_zero, hD, smul_eq_mul, smul_eq_mul,
        mul_one] at h
      linear_combination h
    refine ⟨-(y 0 ^ (e + 3) * (∏ i, y i)⁻¹), (y 0)⁻¹, ?_, ?_, ?_⟩
    · rw [Valuation.map_neg, map_mul, map_inv₀, hvP4, map_pow]
      interval_cases e
      · rw [pow_succ (v (y 0)) 3, mul_inv, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ ht0), one_mul]
        exact inv_le_one_of_one_le₀ hA.le
      · rw [mul_inv_cancel₀ (pow_ne_zero _ ht0)]
    · rw [map_inv₀]
      exact inv_le_one_of_one_le₀ hA.le
    · have hy0inv : y 0 * (y 0)⁻¹ = 1 := mul_inv_cancel₀ (hy0 0)
      linear_combination (y 0 ^ (e + 2) * (∏ i, y i)⁻¹) * hinv -
        (y 0 ^ (e + 1) * (∏ i, y i)⁻¹) * hy0inv

/-- A field algebraic over `ℂ` is of general type, with the empty transcendence basis. -/
theorem generalType_of_isAlgebraic [Algebra.IsAlgebraic ℂ K]
    (hfg : (⊤ : IntermediateField ℂ K).FG) : GeneralType ℂ K := by
  refine ⟨hfg, 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, 1, 1, ?_, ?_, one_pos, one_ne_zero,
    ?_, fun i => Fin.elim0 i⟩
  · rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨algebraicIndependent_empty_type, ?_⟩
    exact Algebra.IsAlgebraic.extendScalars (R := ℂ) (algebraMap ℂ _).injective
  · ext i
    exact Fin.elim0 i
  · intro O _ _
    refine ⟨1, fun i => Fin.elim0 i, ?_⟩
    rw [Matrix.det_isEmpty]
    simp

/-- `Regular` for `n = 1`, `m = 1`: a factorisation `g = a * D u` with `a, u ∈ O`. -/
lemma regular_of {D : Derivation ℂ K K} {g : K}
    (h : ∀ O : ValuationSubring K, (∀ c : ℂ, algebraMap ℂ K c ∈ O) →
      ∃ a u : K, a ∈ O ∧ u ∈ O ∧ g = a * D u) :
    Regular (fun _ : Fin 1 => D) 1 g := by
  intro O _ hO
  obtain ⟨a, u, ha, hu, hg⟩ := h O hO
  refine ⟨⟨a, ha⟩, fun _ => ⟨u, hu⟩, ?_⟩
  rw [Matrix.det_fin_one, pow_one]
  exact hg

/-- The function field `ℂ(y₀, y₁, y₂, y₃)` with `y_j ^ 2 = y₀ ^ 2 + (s_j - s₀)`, `y₀`
transcendental and the `s_j` distinct, is of general type. -/
theorem generalType_of_squares (y : Fin 4 → K) (s : Fin 4 → ℂ) (hs : Function.Injective s)
    (hy : ∀ j, y j ^ 2 = y 0 ^ 2 + algebraMap ℂ K (s j - s 0))
    (htop : IntermediateField.adjoin ℂ (Set.range y) = ⊤) (htr : Transcendental ℂ (y 0)) :
    GeneralType ℂ K := by
  classical
  obtain ⟨D, hD⟩ := exists_derivation y s hy htop htr
  have hy0 : ∀ j, y j ≠ 0 := by
    intro j hj
    apply htr
    refine ⟨X ^ 2 + Polynomial.C (s j - s 0), X_pow_add_C_ne_zero two_pos _, ?_⟩
    have h := hy j
    rw [hj] at h
    simp only [map_add, map_pow, aeval_X, aeval_C]
    linear_combination -h
  have hFG : (⊤ : IntermediateField ℂ K).FG :=
    htop ▸ IntermediateField.fg_def.2 ⟨_, Set.finite_range y, rfl⟩
  have hprod : ∏ i, y i = y 0 * (y 1 * y 2 * y 3) := by
    rw [Fin.prod_univ_four]; ring
  have h123 : y 1 * y 2 * y 3 ≠ 0 := mul_ne_zero (mul_ne_zero (hy0 1) (hy0 2)) (hy0 3)
  have hreg : ∀ e : ℕ, e ≤ 1 → Regular (fun _ : Fin 1 => D) 1 (y 0 ^ (e + 1) * (∏ i, y i)⁻¹) := by
    intro e he
    apply regular_of
    intro O hO
    let v := O.valuation
    have hcO : ∀ z : ℂ, v (algebraMap ℂ K z) ≤ 1 := fun z => (O.valuation_le_one_iff _).2 (hO z)
    have hc : ∀ i j, i ≠ j → v (algebraMap ℂ K ((s i - s 0) - (s j - s 0))) = 1 := by
      intro i j hij
      set z : ℂ := (s i - s 0) - (s j - s 0)
      have hz : z ≠ 0 := by
        simp only [z, sub_sub_sub_cancel_right]
        exact sub_ne_zero.2 (fun h => hij (hs h))
      have hne : v (algebraMap ℂ K z) ≠ 0 :=
        (Valuation.ne_zero_iff v).2 ((_root_.map_ne_zero _).2 hz)
      refine le_antisymm (hcO z) ?_
      have h1 := hcO z⁻¹
      rw [map_inv₀, map_inv₀] at h1
      exact (inv_le_one₀ (pos_iff_ne_zero.2 hne)).1 h1
    obtain ⟨a, u, ha, hu, hg⟩ := regular_aux v D y (fun j => s j - s 0) hD hy hy0 hcO hc e he
    exact ⟨a, u, (O.valuation_le_one_iff a).1 ha, (O.valuation_le_one_iff u).1 hu, hg⟩
  refine ⟨hFG, 1, fun _ => y 0, fun _ => D, 1, y 0 ^ (0 + 1) * (∏ i, y i)⁻¹, ?_, ?_, one_pos,
    ?_, hreg 0 zero_le_one, fun _ => ?_⟩
  · rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨(algebraicIndependent_singleton_iff 0).2 htr, ?_⟩
    set R := Algebra.adjoin ℂ (Set.range fun _ : Fin 1 => y 0)
    have hsub : Algebra.adjoin ℂ (Set.range y) ≤
        (Subalgebra.algebraicClosure R K).restrictScalars ℂ := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      show IsAlgebraic R (y j)
      apply IsAlgebraic.of_pow two_pos
      have hmem : y 0 ^ 2 + algebraMap ℂ K (s j - s 0) ∈ R :=
        R.add_mem (R.pow_mem (Algebra.subset_adjoin ⟨0, rfl⟩) 2) (R.algebraMap_mem _)
      rw [hy j]
      exact isAlgebraic_algebraMap (⟨_, hmem⟩ : R)
    refine ⟨fun w => ?_⟩
    have hw : w ∈ IntermediateField.adjoin ℂ (Set.range y) := htop ▸ IntermediateField.mem_top
    obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hw
    have hr' : IsAlgebraic R r := hsub hr
    have ht' : IsAlgebraic R t := hsub ht
    rw [div_eq_mul_inv]
    exact hr'.mul ht'.inv
  · ext i j
    fin_cases i
    fin_cases j
    simp [hD]
  · rw [zero_add, pow_one, hprod, mul_inv, ← mul_assoc, mul_inv_cancel₀ (hy0 0), one_mul]
    exact inv_ne_zero h123
  · have h := hreg 1 le_rfl
    convert h using 1
    ring

/-- A point `ξ` of `{y_j ^ 2 = x + s_j}` over any field `L ⊇ ℂ` generates a field of general
type. -/
theorem generalType_of_point {L : Type} [Field L] [Algebra ℂ L] (s : Fin 4 → ℂ)
    (hs : Function.Injective s) (ξ : Fin 5 → L)
    (hξ : ∀ j : Fin 4, ξ j.succ ^ 2 = ξ 0 + algebraMap ℂ L (s j)) :
    GeneralType ℂ (IntermediateField.adjoin ℂ (Set.range ξ)) := by
  classical
  set E := IntermediateField.adjoin ℂ (Set.range ξ)
  let e : Fin 5 → E := fun i => ⟨ξ i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  let y : Fin 4 → E := fun j => e j.succ
  have hy' : ∀ j, y j ^ 2 = e 0 + algebraMap ℂ E (s j) := fun j => Subtype.ext (by
    simpa [y, e] using hξ j)
  have hy : ∀ j, y j ^ 2 = y 0 ^ 2 + algebraMap ℂ E (s j - s 0) := by
    intro j
    rw [hy' j, hy' 0, map_sub]
    ring
  have htopE : IntermediateField.adjoin ℂ (Set.range e) = ⊤ := by
    have hmap : (IntermediateField.adjoin ℂ (Set.range e)).map E.val = E := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    refine eq_top_iff.2 fun w _ => ?_
    have hw : (w : L) ∈ (IntermediateField.adjoin ℂ (Set.range e)).map E.val := by
      rw [hmap]; exact w.2
    obtain ⟨a, ha, haw⟩ := (IntermediateField.mem_map _).1 hw
    have : a = w := Subtype.ext haw
    exact this ▸ ha
  have htop : IntermediateField.adjoin ℂ (Set.range y) = ⊤ := by
    rw [eq_top_iff, ← htopE, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · have h0 : e 0 = y 0 ^ 2 - algebraMap ℂ E (s 0) := by rw [hy' 0]; ring
      rw [h0]
      exact sub_mem (pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_range_self 0)) 2)
        (IntermediateField.algebraMap_mem _ _)
    · exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self j)
  have hfg : (⊤ : IntermediateField ℂ E).FG :=
    htop ▸ IntermediateField.fg_def.2 ⟨_, Set.finite_range y, rfl⟩
  by_cases htr : Transcendental ℂ (y 0)
  · exact generalType_of_squares y s hs hy htop htr
  · have h0 : IsAlgebraic ℂ (y 0) := not_not.1 htr
    have hint : ∀ x ∈ Set.range y, IsIntegral ℂ x := by
      rintro _ ⟨j, rfl⟩
      refine (IsAlgebraic.of_pow two_pos ?_).isIntegral
      rw [hy j]
      exact (h0.pow 2).add (isAlgebraic_algebraMap _)
    have halg := IntermediateField.isAlgebraic_adjoin hint
    have : Algebra.IsAlgebraic ℂ E := ⟨fun w => by
      have hw : w ∈ IntermediateField.adjoin ℂ (Set.range y) := htop ▸ IntermediateField.mem_top
      exact IntermediateField.isAlgebraic_iff.1 (halg.isAlgebraic ⟨w, hw⟩)⟩
    exact generalType_of_isAlgebraic hfg

end GeneralType

/-! ## The count -/

open UniformBombieriLang.UniformPoints.PointBounds UniformBombieriLang.UniformBounds.GeneralPosition

/-- From the `Count` part of the uniform Bombieri–Lang statement: for four distinct rationals
`s_j`, at most `ack 23 6` rationals `x` make every `x + s_j` a rational square. -/
theorem card_le_of_uniformBombieriLang (h : UniformBombieriLang.Statement) (s : Fin 4 → ℚ)
    (hs : Function.Injective s) (X : Finset ℚ) (hX : ∀ x ∈ X, ∀ j, IsSquare (x + s j)) :
    X.card ≤ ack 23 6 := by
  classical
  let sC : Fin 4 → ℂ := fun j => (s j : ℂ)
  have hsC : Function.Injective sC := Rat.cast_injective.comp hs
  let P : Fin 4 → MvPolynomial (Fin 5) ℂ := fun j =>
    MvPolynomial.X j.succ ^ 2 - MvPolynomial.X 0 - MvPolynomial.C (sC j)
  let Xs : Set (Fin 5 → ℂ) := {x | ∀ A ∈ Set.range P, MvPolynomial.eval x A = 0}
  have hcut : CutOutInWeight 5 Xs := by
    refine ⟨Set.range P, ?_, rfl⟩
    rintro _ ⟨j, rfl⟩
    have h1 := MvPolynomial.totalDegree_sub
      (MvPolynomial.X j.succ ^ 2 - MvPolynomial.X 0 : MvPolynomial (Fin 5) ℂ)
      (MvPolynomial.C (sC j))
    have h2 := MvPolynomial.totalDegree_sub
      (MvPolynomial.X j.succ ^ 2 : MvPolynomial (Fin 5) ℂ) (MvPolynomial.X 0)
    rw [MvPolynomial.totalDegree_C] at h1
    rw [MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X] at h2
    exact h1.trans (max_le (h2.trans (max_le (by norm_num) (by norm_num))) (by norm_num))
  have hind : AlgebraicIndepOn ℚ id (∅ : Set ℂ) := algebraicIndependent_empty_type
  have hrank : Module.rank (IntermediateField.adjoin ℚ (∅ : Set ℂ))
      (⊥ : IntermediateField (IntermediateField.adjoin ℚ (∅ : Set ℂ)) ℂ) ≤ ((5 : ℕ) : Cardinal) := by
    rw [IntermediateField.rank_bot]
    norm_num
  have key := h.2.2 ℂ 5 5 le_rfl ∅ hind ⊥ hrank Xs hcut
  have hgen : ∀ (L : Type) [Field L] [Algebra ℂ L] (ξ : Fin 5 → L),
      (∀ Q : MvPolynomial (Fin 5) ℂ, (∀ x ∈ Xs, MvPolynomial.eval x Q = 0) →
        MvPolynomial.aeval ξ Q = 0) →
      UniformBombieriLang.BirationalTypes.GeneralType ℂ
        (IntermediateField.adjoin ℂ (Set.range ξ)) := by
    intro L _ _ ξ hξ
    apply generalType_of_point sC hsC ξ
    intro j
    have h0 := hξ (P j) (fun x hx => hx _ ⟨j, rfl⟩)
    simp only [P, map_sub, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at h0
    linear_combination h0
  have hpts := key hgen
  -- the rational points
  let r : ℚ → Fin 4 → ℚ := fun x j =>
    if hx : IsSquare (x + s j) then hx.choose else 0
  have hr : ∀ x ∈ X, ∀ j, x + s j = r x j * r x j := by
    intro x hx j
    have := hX x hx j
    simp only [r]
    split_ifs
    exact this.choose_spec
  let f : ℚ → (Fin 5 → ℂ) := fun x => Fin.cons (x : ℂ) (fun j => ((r x j : ℚ) : ℂ))
  have hinj : Set.InjOn f X := by
    intro x _ x' _ hxx
    have := congrFun hxx 0
    simpa [f] using this
  have hsub : f '' (X : Set ℚ) ⊆ points ((⊥ : IntermediateField
      (IntermediateField.adjoin ℚ (∅ : Set ℂ)) ℂ) : Set ℂ) Xs := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, fun i => ?_⟩
    · rintro _ ⟨j, rfl⟩
      have hxj := hr x hx j
      simp only [P, f, map_sub, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Fin.cons_succ, Fin.cons_zero]
      have hc : ((x : ℂ) + (s j : ℂ)) = (r x j : ℂ) * (r x j : ℂ) := by exact_mod_cast hxj
      simp only [sC]
      linear_combination -hc
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact SubfieldClass.ratCast_mem _ x
      · exact SubfieldClass.ratCast_mem _ (r x j)
  have h1 : ((X.card : ℕ) : ℕ∞) ≤ ((ack 23 6 : ℕ) : ℕ∞) := by
    rw [← Set.encard_coe_eq_coe_finsetCard, ← hinj.encard_image]
    exact (Set.encard_le_encard hsub).trans hpts
  exact_mod_cast h1

end AbcCond.FourSquaresUBL
