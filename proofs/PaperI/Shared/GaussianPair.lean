import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open MeasureTheory ProbabilityTheory Real Matrix
open scoped RealInnerProductSpace Matrix NNReal

namespace Ia5
variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Scalar projection of a centered Gaussian, variance recorded exactly. -/
def projLaw (μ : Measure Ω) (Z : Ω → ℝ) (v : ℝ) : Prop :=
  ∃ q : ℝ≥0, (q : ℝ) = v ∧ μ.map Z = gaussianReal 0 q

lemma proj_mgf {Z : Ω → ℝ} {v : ℝ} (h : projLaw μ Z v) :
    (∫ ω, exp (Z ω) ∂μ) = exp (v / 2) := by
  obtain ⟨q,rfl,hq⟩ := h
  simpa [mgf] using mgf_gaussianReal hq 1

lemma proj_char {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Z : Ω → E} (hz : Measurable Z) (u : E)
    {v : ℝ} (h : projLaw μ (fun ω => ⟪Z ω,u⟫) v) :
    charFun (μ.map Z) u = Complex.exp (↑(-v / 2 : ℝ) : ℂ) := by
  obtain ⟨q,rfl,hq⟩ := h
  have e := charFun_gaussianReal (μ := 0) (v := q) 1
  rw [← hq, charFun_apply_real, integral_map (by fun_prop) (by fun_prop)] at e
  rw [charFun_apply, integral_map hz.aemeasurable (by fun_prop)]
  simpa [neg_div] using e

variable [Fintype I] {X Y : Ω → I → ℝ} {T L R : Matrix I I ℝ} {σ : I → ℝ}

/-- Definition by all scalar projections. Input covariance blocks are Id, T, Tᵀ, Id. -/
def joint (μ : Measure Ω) (X Y : Ω → I → ℝ) (T : Matrix I I ℝ) : Prop :=
  ∀ u v : I → ℝ, projLaw μ (fun ω => u ⬝ᵥ X ω + v ⬝ᵥ Y ω)
    (u ⬝ᵥ u + 2 * (u ⬝ᵥ T *ᵥ v) + v ⬝ᵥ v)

def rot (L : Matrix I I ℝ) (X : Ω → I → ℝ) (ω : Ω) := Lᵀ *ᵥ X ω

lemma rot_meas (hx : Measurable X) (L : Matrix I I ℝ) : Measurable (rot L X) := by
  unfold rot mulVec dotProduct
  fun_prop

lemma rot_dot (L : Matrix I I ℝ) (x y : I → ℝ) :
    (L *ᵥ x) ⬝ᵥ y = x ⬝ᵥ Lᵀ *ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]

variable [DecidableEq I]
lemma rotate (h : joint μ X Y T) (hl : Lᵀ * L = 1) (hr : Rᵀ * R = 1)
    (ht : T = L * diagonal σ * Rᵀ) :
    joint μ (rot L X) (rot R Y) (diagonal σ) := by
  intro u v
  have hh := h (L *ᵥ u) (R *ᵥ v)
  simp only [rot_dot L u, rot_dot R v, mulVec_mulVec u Lᵀ L, hl, one_mulVec,
    mulVec_mulVec v Rᵀ R, hr] at hh
  have eq : Lᵀ *ᵥ T *ᵥ R *ᵥ v = diagonal σ *ᵥ v := by
    rw [ht, ← mulVec_mulVec _ (L * diagonal σ) Rᵀ, mulVec_mulVec v Rᵀ R,
      hr, one_mulVec, ← mulVec_mulVec _ L (diagonal σ), mulVec_mulVec _ Lᵀ L, hl, one_mulVec]
  rw [eq] at hh
  exact hh

def q2 (r x y : ℝ) := x^2 + 2 * (x * (r * y)) + y^2

lemma diag_proj (h : joint μ X Y (diagonal σ)) (u v : I → ℝ) :
    projLaw μ (fun ω => ∑ i, (u i * X ω i + v i * Y ω i))
      (∑ i, q2 (σ i) (u i) (v i)) := by
  have e (i : I) : (diagonal σ *ᵥ v) i = σ i * v i := by
    simp [mulVec, dotProduct, diagonal_apply]
  simpa [dotProduct, e, Finset.sum_add_distrib, q2, sq, Finset.mul_sum] using h u v

lemma one_proj (h : joint μ X Y (diagonal σ)) (i : I) (x y : ℝ) :
    projLaw μ (fun ω => x * X ω i + y * Y ω i) (q2 (σ i) x y) := by
  have hh := diag_proj h (Pi.single i x) (Pi.single i y)
  have eq : (fun ω => ∑ j, ((Pi.single i x : I → ℝ) j * X ω j + (Pi.single i y : I → ℝ) j * Y ω j)) =
      fun ω => x * X ω i + y * Y ω i := by
    funext ω
    simp [Pi.single_apply, ite_mul, Finset.sum_add_distrib]
  rw [eq, Finset.sum_eq_single i] at hh
  · simpa using hh
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji, q2]
  · simp

def duo (X Y : Ω → I → ℝ) (i : I) (ω : Ω) : EuclideanSpace ℝ (Fin 2) :=
  !₂[X ω i, Y ω i]

omit [Fintype I] [DecidableEq I] in
lemma duo_meas (hx : Measurable X) (hy : Measurable Y) (i : I) :
    Measurable (duo X Y i) := by
  change Measurable (fun ω => WithLp.toLp 2 (![X ω i, Y ω i] : Fin 2 → ℝ))
  have hm : Measurable (fun ω => (![X ω i, Y ω i] : Fin 2 → ℝ)) := by
    apply measurable_pi_lambda
    intro j
    fin_cases j <;> simp <;> fun_prop
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.measurable.comp hm

omit [MeasurableSpace Ω] [Fintype I] [DecidableEq I] in
lemma duo_inner (i : I) (ω : Ω) (t : EuclideanSpace ℝ (Fin 2)) :
    ⟪duo X Y i ω,t⟫ = t 0 * X ω i + t 1 * Y ω i := by
  simp [duo, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma pair_indep [IsProbabilityMeasure μ] (hx : Measurable X) (hy : Measurable Y)
    (h : joint μ X Y (diagonal σ)) : iIndepFun (duo X Y) μ := by
  have hm := duo_meas hx hy
  apply (iIndepFun_iff_charFun_pi (fun i => (hm i).aemeasurable (μ := μ))).2
  intro t
  let z := fun ω => WithLp.toLp 2 (fun i => duo X Y i ω)
  have hz : Measurable z :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => EuclideanSpace ℝ (Fin 2))).symm.continuous.measurable.comp
      (measurable_pi_lambda _ hm)
  let q := fun i => q2 (σ i) (t i 0) (t i 1)
  have hj : projLaw μ (fun ω => ⟪z ω,t⟫) (∑ i, q i) := by
    simp only [PiLp.inner_apply (𝕜 := ℝ) (z _) t, z, PiLp.toLp_apply, duo_inner]
    exact diag_proj h (fun i => t i 0) (fun i => t i 1)
  rw [proj_char hz t hj, ← Finset.sum_neg_distrib, Finset.sum_div,
      Complex.ofReal_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => Eq.symm (proj_char (hm i) (t i) ?_)
  simp only [duo_inner]
  exact one_proj h i _ _
end Ia5

#print axioms Ia5.projLaw
#print axioms Ia5.proj_mgf
#print axioms Ia5.proj_char
#print axioms Ia5.joint
#print axioms Ia5.rot
#print axioms Ia5.rot_meas
#print axioms Ia5.rot_dot
#print axioms Ia5.rotate
#print axioms Ia5.q2
#print axioms Ia5.diag_proj
#print axioms Ia5.one_proj
#print axioms Ia5.duo
#print axioms Ia5.duo_meas
#print axioms Ia5.duo_inner
#print axioms Ia5.pair_indep
