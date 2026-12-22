import Global6
import Fit6
noncomputable section
open Matrix Finset MeasureTheory Real
open scoped Matrix RealInnerProductSpace
namespace Ia6
variable {Ω D : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype D] [DecidableEq D] {ν : Measure (Bool × D → ℝ)} [IsProbabilityMeasure ν]
  {X Y : Ω → Bool × D → ℝ} {T : Matrix (Bool × D) (Bool × D) ℝ} {a b c s : ℝ}

lemma orbit_iff (h : Ia5.standard ν) (θ : ℝ) (f : D → Lp ℝ 2 ν) :
    orbit h θ f ↔ ∃ O : Matrix D D ℝ, Oᵀ*O=1 ∧
      ∀ᵐ x ∂ν, ∀ j, f j x = (O *ᵥ fun i => cos θ*x (false,i)+sin θ*x (true,i)) j := by
  constructor
  · rintro ⟨Z,hz,rfl⟩
    exact ⟨Zᵀ,by rw [transpose_transpose,Matrix.mul_eq_one_comm.mp hz],rotated_ae h θ Z⟩
  · rintro ⟨O,ho,he⟩
    refine ⟨Oᵀ,by rw [transpose_transpose,Matrix.mul_eq_one_comm.mp ho],?_⟩
    funext j
    apply Lp.ext
    filter_upwards [he,rotated_ae h θ Oᵀ] with x hx hy
    rw [hx,hy,transpose_transpose]

theorem full (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν)
    (h : Ia5.standard ν) (hg : Ia5.centeredGaussian μ X Y)
    (hm : ∀ i j, (∫ ω, X ω i * Y ω j ∂μ) = T i j)
    (hT : Ia5.block T a b c) (ha : 0<a) (hc : 0 < c) (hb : c < b)
    (hs : 0 ≤ s) (hs1 : s < 1)
    (hbound : ∀ x, (T *ᵥ x) ⬝ᵥ (T *ᵥ x) ≤ s^2 * (x ⬝ᵥ x))
    (hk : 2*((b+c)/2)^2 < a*√(a^2+(b-c)^2))
    (hsq : 2*s^4 < ((a+√(a^2+(b-c)^2))/2)^2) :
    let C := {f : D → Lp ℝ 2 ν | (∀ i, (∫ x, f i x ∂ν) = 0) ∧ cov f f = 1}
    let d := (Fintype.card D:ℝ)
    let risk := fun f : D → Lp ℝ 2 ν => d - strength μ X Y f
    let l := (a+√(a^2+(b-c)^2))/2
    let θ := arctan ((b-c)/a)/2
    IsLeast (risk '' C) (d*(1-l^2)) ∧
      ∀ f ∈ C, (risk f = d*(1-l^2) ↔ ∃ O : Matrix D D ℝ, Oᵀ*O=1 ∧
        ∀ᵐ x ∂ν, ∀ j, f j x = (O *ᵥ fun i => cos θ*x (false,i)+sin θ*x (true,i)) j) := by
  intro C d risk l θ
  have ne : ∃ f ∈ C, orbit h θ f :=
    ⟨rotated h θ 1,white h θ 1 (by simp),1,by simp,rfl⟩
  refine ⟨(subclass hx hy h hg hm hT ha hc hb hs hs1 hbound hk hsq C (fun _ hf => hf) ne).1,?_⟩
  intro f hf
  exact (optimal hx hy h hg hm hT ha hc hb hs hs1 hbound hk hsq f hf.1 hf.2).2.trans (orbit_iff h θ f)
end Ia6
#print axioms Ia6.orbit_iff
#print axioms Ia6.full
