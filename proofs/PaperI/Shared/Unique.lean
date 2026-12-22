import Tensor
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory ProbabilityTheory Real Matrix Finset
open scoped RealInnerProductSpace Matrix ENNReal NNReal

noncomputable section
namespace Ia5
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  {ν : Measure E}

omit [SecondCountableTopology E] [CompleteSpace E] in
lemma zero_char (f : E → ℝ) (hf : Integrable f ν) (u : StrongDual ℝ E)
    (he : Integrable (fun x => |f x| * exp |u x|) ν)
    (hm : ∀ n : ℕ, (∫ x, f x * u x ^ n ∂ν) = 0) :
    (∫ x, (f x : ℂ) * Complex.exp ((u x : ℂ) * Complex.I) ∂ν) = 0 := by
  let F := fun (n : ℕ) (x : E) =>
    (f x : ℂ) * (((u x : ℂ) * Complex.I)^n / n.factorial)
  let b := fun (n : ℕ) (x : E) => |f x| * (|u x|^n / n.factorial)
  have hb (x : E) : HasSum (fun n => b n x) (|f x| * exp |u x|) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ℝ |u x|).mul_left _
  have hF (x : E) : HasSum (fun n => F n x)
      ((f x : ℂ) * Complex.exp ((u x : ℂ) * Complex.I)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp ℂ _).mul_left _
  have hlim := hasSum_integral_of_dominated_convergence (μ := ν) (F := F)
    (f := fun x => (f x : ℂ) * Complex.exp ((u x : ℂ) * Complex.I)) b
    (fun n => by have := hf.1; unfold F; fun_prop)
    (fun n => Filter.Eventually.of_forall fun x => by simp [F,b])
    (Filter.Eventually.of_forall fun x => (hb x).summable)
    (by simp_rw [fun x => (hb x).tsum_eq]; exact he)
    (Filter.Eventually.of_forall hF)
  have hzero (n : ℕ) : (∫ x, F n x ∂ν) = 0 := by
    have heq : F n = fun x => ((f x * u x ^ n : ℝ) : ℂ) * (Complex.I^n / n.factorial) := by
      funext x
      simp only [F, mul_pow, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    rw [heq, integral_mul_const, integral_complex_ofReal, hm]
    simp
  simp_rw [hzero] at hlim
  exact hlim.unique hasSum_zero

lemma unique_moments (f : E → ℝ) (hf : Integrable f ν)
    (he : ∀ u : StrongDual ℝ E, Integrable (fun x => |f x| * exp |u x|) ν)
    (hm : ∀ (u : StrongDual ℝ E) (n : ℕ), (∫ x, f x * u x ^ n ∂ν) = 0) :
    f =ᵐ[ν] 0 := by
  let p := fun x => ENNReal.ofReal (f x)
  let q := fun x => ENNReal.ofReal (-f x)
  have hp : AEMeasurable p ν := hf.aemeasurable.ennreal_ofReal
  have hq : AEMeasurable q ν := hf.neg.aemeasurable.ennreal_ofReal
  haveI : IsFiniteMeasure (ν.withDensity p) := isFiniteMeasure_withDensity hf.lintegral_lt_top.ne
  haveI : IsFiniteMeasure (ν.withDensity q) := isFiniteMeasure_withDensity hf.neg.lintegral_lt_top.ne
  have aux (x : E) : (p x).toReal - (q x).toReal = f x := by
    simp only [p, q, ENNReal.toReal_ofReal']
    grind
  have eq : ν.withDensity p = ν.withDensity q := by
    apply Measure.ext_of_charFunDual
    funext u
    let g := fun x => Complex.exp ((u x : ℂ) * Complex.I)
    have hg : Measurable g := by unfold g; fun_prop
    have hn (x : E) : ‖g x‖ = 1 := by simp [g, Complex.norm_exp]
    have hi (w : E → ℝ) (hw : Integrable w ν) :
        Integrable (fun x => (ENNReal.ofReal (w x)).toReal • g x) ν := by
      have := hw.1
      refine hw.norm.mono' (by simp only [ENNReal.toReal_ofReal']; fun_prop) (Filter.Eventually.of_forall fun x => ?_)
      simp [hn, ENNReal.toReal_ofReal']
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    rw [charFunDual_apply, charFunDual_apply, integral_withDensity_eq_integral_toReal_smul₀ hp
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ hq
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply sub_eq_zero.mp
    rw [← integral_sub (hi f hf) (hi (fun x => -f x) hf.neg)]
    simp_rw [← sub_smul, show ∀ x, (ENNReal.ofReal (f x)).toReal -
        (ENNReal.ofReal (-f x)).toReal = f x from aux, Complex.real_smul]
    exact zero_char f hf u (he u) (hm u)
  filter_upwards [(withDensity_eq_iff hp hq hf.lintegral_lt_top.ne).mp eq] with x hx
  simpa [hx] using (aux x).symm
end Ia5

#print axioms Ia5.zero_char
#print axioms Ia5.unique_moments
