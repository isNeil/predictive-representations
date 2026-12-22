import Basis

noncomputable section
open MeasureTheory Matrix Finset ProbabilityTheory
open scoped RealInnerProductSpace Matrix NNReal
namespace Ia5
variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [Fintype I] {ν : Measure (I → ℝ)} {X Y : Ω → I → ℝ} {T : Matrix I I ℝ}


lemma second {Z : Ω → ℝ} {v : ℝ} (h : projLaw μ Z v) :
    MemLp Z 2 μ ∧ (∫ ω, Z ω ^ 2 ∂μ) = v := by
  obtain ⟨q,rfl,hq⟩ := h
  have hm : AEMeasurable Z μ := aemeasurable_of_map_neZero (by rw [hq]; infer_instance)
  constructor
  · have hi : MemLp id 2 (μ.map Z) := by rw [hq]; exact memLp_id_gaussianReal' _ (by simp)
    exact (memLp_map_measure_iff (g := id) (by fun_prop) hm).mp hi
  · have e := variance_fun_id_gaussianReal (μ := 0) (v := q)
    rw [variance_eq_integral measurable_id'.aemeasurable] at e
    simp only [integral_id_gaussianReal, sub_zero] at e
    rw [← hq, integral_map hm (by fun_prop)] at e
    exact e

lemma marginal (hν : standard ν) (hx : MeasurePreserving X μ ν) (u : I → ℝ) :
    projLaw μ (fun ω => u ⬝ᵥ X ω) (u ⬝ᵥ u) := by
  obtain ⟨q,hq,he⟩ := hν u
  refine ⟨q,hq,?_⟩
  change μ.map ((fun x => u ⬝ᵥ x) ∘ X) = _
  rw [← Measure.map_map (by unfold dotProduct; fun_prop) hx.measurable, hx.map_eq, he]

lemma expand (hx : ∀ i, MemLp (fun ω => X ω i) 2 μ) (u : I → ℝ)
    {g : Ω → ℝ} (hg : MemLp g 2 μ) :
    (∫ ω, (u ⬝ᵥ X ω) * g ω ∂μ) = u ⬝ᵥ fun i => ∫ ω, X ω i * g ω ∂μ := by
  have hi (i : I) : Integrable (fun ω => u i * (X ω i * g ω)) μ :=
    ((hx i).integrable_mul hg).const_mul _
  simp only [dotProduct, sum_mul, mul_assoc]
  rw [integral_finset_sum _ (fun i _ => hi i)]
  simp only [integral_const_mul]

def centeredGaussian (μ : Measure Ω) (X Y : Ω → I → ℝ) :=
  ∀ u v : I → ℝ, ∃ q : ℝ≥0, μ.map (fun ω => u ⬝ᵥ X ω + v ⬝ᵥ Y ω) = gaussianReal 0 q

theorem from_moments (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν)
    (hν : standard ν) (hg : centeredGaussian μ X Y)
    (ht : ∀ i j, (∫ ω, X ω i * Y ω j ∂μ) = T i j) : joint μ X Y T := by
  classical
  have coord {Z : Ω → I → ℝ} (hz : MeasurePreserving Z μ ν) (i : I) :
      MemLp (fun ω => Z ω i) 2 μ := by
    simpa [dotProduct, Pi.single_apply, ite_mul] using
      (second (marginal hν hz (Pi.single i 1))).1
  intro u v
  obtain ⟨q,hq⟩ := hg u v
  obtain ⟨hu,hu'⟩ := second (marginal hν hx u)
  obtain ⟨hv,hv'⟩ := second (marginal hν hy v)
  have he := (second (μ := μ) (Z := fun ω => u ⬝ᵥ X ω + v ⬝ᵥ Y ω)
    (v := q) ⟨q,rfl,hq⟩).2
  have hex (i : I) : (∫ ω, X ω i * (v ⬝ᵥ Y ω) ∂μ) = (T *ᵥ v) i := by
    simp_rw [mul_comm (X _ i)]
    rw [expand (coord hy) v (coord hx i)]
    simp_rw [mul_comm (Y _ _) (X _ i), ht]
    exact dotProduct_comm _ _
  have hcross : (∫ ω, (u ⬝ᵥ X ω) * (v ⬝ᵥ Y ω) ∂μ) = u ⬝ᵥ T *ᵥ v := by
    rw [expand (coord hx) u hv]
    simp_rw [hex]
  have hu2 := (memLp_two_iff_integrable_sq hu.1).mp hu
  have hv2 := (memLp_two_iff_integrable_sq hv.1).mp hv
  have hi : Integrable (fun ω => 2 * ((u ⬝ᵥ X ω) * (v ⬝ᵥ Y ω))) μ :=
    (hu.integrable_mul hv).const_mul _
  refine ⟨q,he.symm.trans ?_,hq⟩
  simp_rw [add_sq, mul_assoc (2:ℝ)]
  have hfirst : Integrable (fun ω => (u ⬝ᵥ X ω)^2 + 2 * ((u ⬝ᵥ X ω) * (v ⬝ᵥ Y ω))) μ :=
    hu2.add hi
  rw [integral_add hfirst hv2, integral_add hu2 hi, integral_const_mul, hu', hv', hcross]
end Ia5

#print axioms Ia5.second
#print axioms Ia5.marginal
#print axioms Ia5.expand
#print axioms Ia5.centeredGaussian
#print axioms Ia5.from_moments
