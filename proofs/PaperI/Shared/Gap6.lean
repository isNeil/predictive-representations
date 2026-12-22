import Spectral6
noncomputable section
open Matrix Finset MeasureTheory Real
open scoped Matrix RealInnerProductSpace
namespace Ia6
variable {Ω D : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype D] [DecidableEq D] {ν : Measure (Bool × D → ℝ)} [IsProbabilityMeasure ν]
  {X Y : Ω → Bool × D → ℝ} {T : Matrix (Bool × D) (Bool × D) ℝ} {a b c s : ℝ}

def lin (h : Ia5.standard ν) (f : Lp ℝ 2 ν) := synth h (coeff h f)

def strength (μ : Measure Ω) (X Y : Ω → Bool × D → ℝ) (f : D → Lp ℝ 2 ν) :=
  ∑ i, ∑ j, (∫ ω, f i (X ω) * f j (Y ω) ∂μ)^2

theorem gap (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν)
    (h : Ia5.standard ν) (hg : Ia5.centeredGaussian μ X Y)
    (hm : ∀ i j, (∫ ω, X ω i * Y ω j ∂μ) = T i j)
    (hT : Ia5.block T a b c) (ha : 0<a) (hc : 0 < c) (hb : c < b)
    (hs : 0 ≤ s) (hs1 : s < 1)
    (hbound : ∀ x, (T *ᵥ x) ⬝ᵥ (T *ᵥ x) ≤ s^2 * (x ⬝ᵥ x))
    (hk : 2*((b+c)/2)^2 < a*√(a^2+(b-c)^2))
    (f : D → Lp ℝ 2 ν) (h0 : ∀ i, (∫ x, f i x ∂ν) = 0) (h1 : cov f f = 1) :
    let t := √(a^2+(b-c)^2)
    let θ := arctan ((b-c)/a)/2
    (((a+t)/2)^2-2*s^4) * (∑ i, ‖f i - lin h (f i)‖^2) +
    (a*t-2*((b+c)/2)^2)*(∑ i, minusE h (cos θ) (sin θ) (lin h (f i))) ≤
      Fintype.card D * ((a+t)/2)^2 - strength μ X Y f := by
  intro t θ
  let x := lin h ∘ f
  let y := f-x
  have he : x+y=f := add_sub_cancel _ _
  have hu (i : D) : pure h (x i) := by simp [pure,x,lin,coeff_synth]
  have hv (i : D) : Ia5.tail (y i) := proj_tail h _ (h0 i)
  have hxy : cov x y = 0 := by
    ext i j
    exact pure_orth h (hu i) (hv j)
  have ht : a ≤ t := (JNext.angles a b c ha).1
  have hgap := assembled hx hy h hg hm hT hc hb hs hs1 hbound (l := (a+t)/2)
    (by ring) (ha.trans_le ht) (by linarith only [ht]) hk x y (by rw [he,h1]) hxy hv
    (fun i _ v => pure_orth h (hu i) v) (minusE h (cos θ) (sin θ)) (negmix h _ _ x)
    (fun O _ ho r hr => spectral hx hy h hm hT ha _ (fun i => pure_combine h hu (O.col i)) ho _
      (fun _ hi => hr.trans_lt (mem_filter.mp hi).2))
  rw [he] at hgap
  exact hgap

theorem main_bound (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν)
    (h : Ia5.standard ν) (hg : Ia5.centeredGaussian μ X Y)
    (hm : ∀ i j, (∫ ω, X ω i * Y ω j ∂μ) = T i j)
    (hT : Ia5.block T a b c) (ha : 0<a) (hc : 0 < c) (hb : c < b)
    (hs : 0 ≤ s) (hs1 : s < 1)
    (hbound : ∀ x, (T *ᵥ x) ⬝ᵥ (T *ᵥ x) ≤ s^2 * (x ⬝ᵥ x))
    (hk : 2*((b+c)/2)^2 < a*√(a^2+(b-c)^2))
    (f : D → Lp ℝ 2 ν) (h0 : ∀ i, (∫ x, f i x ∂ν) = 0) (h1 : cov f f = 1) :
    let l := (a+√(a^2+(b-c)^2))/2
    (l^2-2*s^4) * (∑ i, ‖f i - lin h (f i)‖^2) ≤ Fintype.card D * l^2 - strength μ X Y f := by
  intro l
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hk.le)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))).trans
      (gap hx hy h hg hm hT ha hc hb hs hs1 hbound hk f h0 h1)
end Ia6
#print axioms Ia6.lin
#print axioms Ia6.strength
#print axioms Ia6.gap
#print axioms Ia6.main_bound
