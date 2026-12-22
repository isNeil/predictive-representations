import High
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace

namespace Ia5
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} {ν : Measure E} {X Y : Ω → E}

def pull (hx : MeasurePreserving X μ ν) : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℝ) ℝ X hx).toContinuousLinearMap

def kernel (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν) :
    Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν := (pull hx).adjoint.comp (pull hy)

lemma test (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν)
    (f g : Lp ℝ 2 ν) :
    ⟪f,kernel hx hy g⟫ = ∫ ω, f (X ω) * g (Y ω) ∂μ := by
  rw [kernel, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    L2.inner_def]
  refine integral_congr_ae ?_
  have h1 : ⇑(pull hx f) =ᵐ[μ] ⇑f ∘ X := Lp.coeFn_compMeasurePreserving f hx
  have h2 : ⇑(pull hy g) =ᵐ[μ] ⇑g ∘ Y := Lp.coeFn_compMeasurePreserving g hy
  filter_upwards [h1,h2] with ω he hf
  simp [he, hf, mul_comm]

lemma reverse (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν) :
    (kernel hx hy).adjoint = kernel hy hx := by
  rw [kernel, kernel, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

lemma cond [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν) (g : Lp ℝ 2 ν) :
    (⇑(kernel hx hy g) ∘ X) =ᵐ[μ] μ[⇑g ∘ Y | MeasurableSpace.comap X ‹_›] := by
  have hi (Z : Ω → E) (hz : MeasurePreserving Z μ ν) (v : Lp ℝ 2 ν) :
      Integrable (⇑v ∘ Z) μ := (hz.integrable_comp (Lp.memLp v).1).mpr
        ((Lp.memLp v).integrable (by norm_num))
  let k := kernel hx hy g
  refine ae_eq_condExp_of_forall_setIntegral_eq hx.measurable.comap_le (hi Y hy g)
    (fun _ _ _ => (hi X hx k).integrableOn) ?_ ?_
  · rintro _ ⟨s,hs,rfl⟩ _
    have hmem : MemLp (s.indicator (fun _ => (1:ℝ))) 2 ν :=
      (memLp_const _).indicator hs
    let f := hmem.toLp _
    have hfi : ⇑f ∘ X =ᵐ[μ] s.indicator (fun _ => (1:ℝ)) ∘ X :=
      hx.quasiMeasurePreserving.ae_eq_comp hmem.coeFn_toLp
    have aux (w : Ω → ℝ) :
        (∫ ω, f (X ω) * w ω ∂μ) = ∫ ω in X ⁻¹' s, w ω ∂μ := by
      rw [← integral_indicator (hx.measurable hs)]
      refine integral_congr_ae ?_
      filter_upwards [hfi] with ω hω
      simp only [Function.comp_apply] at hω
      by_cases hm : X ω ∈ s <;> simp [hω, Set.indicator, hm]
    have heq : ⟪f,k⟫ = ∫ ω, f (X ω) * k (X ω) ∂μ := by
      have ha := integral_map (f := fun x => ⟪f x,k x⟫) hx.measurable.aemeasurable
        (by rw [hx.map_eq]; exact (L2.integrable_inner (𝕜 := ℝ) f k).1)
      rw [hx.map_eq] at ha
      rw [L2.inner_def, ha]
      simp [mul_comm]
    exact (aux (⇑k ∘ X)).symm.trans (heq.symm.trans ((test hx hy f g).trans (aux (⇑g ∘ Y))))
  · have hm : Measurable[MeasurableSpace.comap X ‹_›] X := Measurable.of_comap_le le_rfl
    exact ((Lp.stronglyMeasurable k).comp_measurable hm).aestronglyMeasurable
end Ia5

#print axioms Ia5.pull
#print axioms Ia5.kernel
#print axioms Ia5.test
#print axioms Ia5.reverse
#print axioms Ia5.cond
