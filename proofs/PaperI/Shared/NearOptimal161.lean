import Final6
noncomputable section
open Matrix Finset MeasureTheory Real
open scoped Matrix RealInnerProductSpace
namespace Ia6
variable {Ω D : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype D] [DecidableEq D] {ν : Measure (Bool × D → ℝ)} [IsProbabilityMeasure ν]
  {X Y : Ω → Bool × D → ℝ} {T : Matrix (Bool × D) (Bool × D) ℝ} {a b c s : ℝ}


/-- A budget for one installed affine predictor bounds both sources of
departure from the optimal subspace, at the unnormalised population scale. -/
theorem installed_budget (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν)
    (h : Ia5.standard ν) (hg : Ia5.centeredGaussian μ X Y)
    (hm : ∀ i j, (∫ ω, X ω i * Y ω j ∂μ) = T i j)
    (hT : Ia5.block T a b c) (ha : 0<a) (hc : 0 < c) (hb : c < b)
    (hs : 0 ≤ s) (hs1 : s < 1)
    (hbound : ∀ x, (T *ᵥ x) ⬝ᵥ (T *ᵥ x) ≤ s^2 * (x ⬝ᵥ x))
    (hk : 2*((b+c)/2)^2 < a*√(a^2+(b-c)^2))
    (f : D → Lp ℝ 2 ν) (h0 : ∀ i, (∫ x, f i x ∂ν) = 0) (h1 : cov f f = 1)
    (hsq : 2*s^4 < ((a+√(a^2+(b-c)^2))/2)^2)
    (one : Lp ℝ 2 μ) (hone : ⇑one =ᵐ[μ] fun _ => (1:ℝ))
    (W : Matrix D D ℝ) (offset : D → ℝ) (e : ℝ)
    (hcost : FitA.risk one (Ia5.pull hx ∘ f) (Ia5.pull hy ∘ f) W offset ≤
       Fintype.card D * (1-((a+√(a^2+(b-c)^2))/2)^2) + e) :
    let t := √(a^2+(b-c)^2)
    let θ := arctan ((b-c)/a)/2
    (∑ i, ‖f i - lin h (f i)‖^2) +
      (∑ i, minusE h (cos θ) (sin θ) (lin h (f i))) ≤
       e / min (((a+t)/2)^2-2*s^4) (a*t-2*((b+c)/2)^2) := by
  intro t θ
  obtain ⟨one', hone', hmin⟩ := FitA.actual hx hy h f h0 h1
  have heq : one' = one := Lp.ext (hone'.trans hone.symm)
  subst one'
  have hbudget : (Fintype.card D : ℝ) - strength μ X Y f ≤ _ := (hmin.2 (Set.mem_range_self (f := fun wb : Matrix D D ℝ × (D → ℝ) =>
     FitA.risk one (Ia5.pull hx ∘ f) (Ia5.pull hy ∘ f) wb.1 wb.2) (W,offset))).trans hcost
  let A := ((a+t)/2)^2-2*s^4
  let B := a*t-2*((b+c)/2)^2
  have pos : 0 < min A B := lt_min (sub_pos.mpr hsq) (sub_pos.mpr hk)
  apply (le_div_iff₀ pos).2
  rw [mul_comm, mul_add]
  have hg' := gap hx hy h hg hm hT ha hc hb hs hs1 hbound hk f h0 h1
  apply le_trans (add_le_add
    (mul_le_mul_of_nonneg_right (min_le_left A B) (sum_nonneg fun _ _ => sq_nonneg _))
    (mul_le_mul_of_nonneg_right (min_le_right A B)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)))
  apply le_trans hg'
  dsimp [t]
  linarith only [hbudget]

end Ia6
#print axioms Ia6.installed_budget
