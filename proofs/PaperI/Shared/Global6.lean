import Orbit6
noncomputable section
open Matrix Finset MeasureTheory Real
open scoped Matrix RealInnerProductSpace
namespace Ia6
variable {Ω D : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype D] [DecidableEq D] {ν : Measure (Bool × D → ℝ)} [IsProbabilityMeasure ν]
  {X Y : Ω → Bool × D → ℝ} {T : Matrix (Bool × D) (Bool × D) ℝ} {a b c s : ℝ}

theorem optimal (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν)
    (h : Ia5.standard ν) (hg : Ia5.centeredGaussian μ X Y)
    (hm : ∀ i j, (∫ ω, X ω i * Y ω j ∂μ) = T i j)
    (hT : Ia5.block T a b c) (ha : 0<a) (hc : 0 < c) (hb : c < b)
    (hs : 0 ≤ s) (hs1 : s < 1)
    (hbound : ∀ x, (T *ᵥ x) ⬝ᵥ (T *ᵥ x) ≤ s^2 * (x ⬝ᵥ x))
    (hk : 2*((b+c)/2)^2 < a*√(a^2+(b-c)^2))
    (hsq : 2*s^4 < ((a+√(a^2+(b-c)^2))/2)^2)
    (f : D → Lp ℝ 2 ν) (h0 : ∀ i, (∫ x, f i x ∂ν) = 0) (h1 : cov f f = 1) :
    let l := (a+√(a^2+(b-c)^2))/2
    let d := (Fintype.card D:ℝ)
    let θ := arctan ((b-c)/a)/2
    d * (1-l^2) ≤ d - strength μ X Y f ∧
    (d - strength μ X Y f = d * (1-l^2) ↔ orbit h θ f) := by
  intro l d θ
  have gap' := main_bound hx hy h hg hm hT ha hc hb hs hs1 hbound hk f h0 h1
  have hpos : 0 < l^2-2*s^4 := sub_pos.mpr hsq
  have hnn := sum_nonneg (s := univ) fun i _ => sq_nonneg ‖f i - lin h (f i)‖
  have hu : d*(1-l^2) ≤ d-strength μ X Y f := by
    change (l^2-2*s^4) * _ ≤ d*l^2 - _ at gap'
    linarith only [gap',mul_nonneg hpos.le hnn]
  refine ⟨hu,?_,?_⟩
  · intro he
    have hz : (∑ i, ‖f i - lin h (f i)‖^2) = 0 := by
      by_contra hne
      change (l^2-2*s^4) * _ ≤ d*l^2 - _ at gap'
      linarith only [he,gap',mul_pos hpos (lt_of_le_of_ne hnn (Ne.symm hne))]
    have hp (i : D) : pure h (f i) := by
      have he' := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖f j - lin h (f j)‖)).mp
        hz i (mem_univ i)
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he'))).symm
    apply (pure_equal hx hy h hm hT ha hk f hp h1).mp
    change d*l^2 ≤ _
    linarith only [he]
  · intro hrot
    have hp (i : D) : pure h (f i) := by
      obtain ⟨Z,_,eq⟩ := hrot
      rw [eq]
      simp [pure,rotated,coeff_synth]
    have hh := (pure_equal hx hy h hm hT ha hk f hp h1).mpr hrot
    change d*l^2 ≤ _ at hh
    linarith only [hu,hh]

theorem subclass (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν)
    (h : Ia5.standard ν) (hg : Ia5.centeredGaussian μ X Y)
    (hm : ∀ i j, (∫ ω, X ω i * Y ω j ∂μ) = T i j)
    (hT : Ia5.block T a b c) (ha : 0<a) (hc : 0 < c) (hb : c < b)
    (hs : 0 ≤ s) (hs1 : s < 1)
    (hbound : ∀ x, (T *ᵥ x) ⬝ᵥ (T *ᵥ x) ≤ s^2 * (x ⬝ᵥ x))
    (hk : 2*((b+c)/2)^2 < a*√(a^2+(b-c)^2))
    (hsq : 2*s^4 < ((a+√(a^2+(b-c)^2))/2)^2)
    (C : Set (D → Lp ℝ 2 ν))
    (hc' : ∀ f ∈ C, (∀ i, (∫ x, f i x ∂ν) = 0) ∧ cov f f = 1)
    (hex : ∃ f ∈ C, orbit h (arctan ((b-c)/a)/2) f) :
    let l := (a+√(a^2+(b-c)^2))/2
    let d := (Fintype.card D:ℝ)
    let r := fun f : D → Lp ℝ 2 ν => d - strength μ X Y f
    IsLeast (r '' C) (d*(1-l^2)) ∧
      {f ∈ C | r f = d*(1-l^2)} = C ∩ {f | orbit h (arctan ((b-c)/a)/2) f} := by
  intro l d r
  have hh := fun f hf => optimal hx hy h hg hm hT ha hc hb hs hs1 hbound hk hsq f
    (hc' f hf).1 (hc' f hf).2
  obtain ⟨f,hf,hf'⟩ := hex
  refine ⟨⟨⟨f,hf,(hh f hf).2.mpr hf'⟩,?_⟩,?_⟩
  · rintro _ ⟨g,hg',rfl⟩
    exact (hh g hg').1
  · ext g
    exact and_congr_right fun he => (hh g he).2
end Ia6
#print axioms Ia6.optimal
#print axioms Ia6.subclass
