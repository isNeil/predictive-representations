import Wick
import GaussianPair

noncomputable section
open MeasureTheory ProbabilityTheory Real Matrix
open scoped RealInnerProductSpace Matrix NNReal

namespace Ia5
variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def hermite (n : ℕ) (x : ℝ) := he n x / √(n.factorial : ℝ)

lemma hermite_cont (n : ℕ) : Continuous (hermite n) :=
  (he_cont n).div_const _

lemma pair_normal {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y) (ρ : ℝ)
    (h : ∀ s t : ℝ, projLaw μ (fun ω => s * X ω + t * Y ω) (q2 ρ s t)) (m n : ℕ) :
    (∫ ω, hermite m (X ω) * hermite n (Y ω) ∂μ) = if m = n then ρ^m else 0 := by
  have hh := pair_he (μ := μ) hx hy ρ (fun s t => by
    rw [proj_mgf (h s t)]
    unfold q2
    congr 1
    ring) m n
  simp only [hermite, div_mul_div_comm, integral_div, hh]
  split
  · subst n
    rw [Real.mul_self_sqrt (by positivity)]
    exact mul_div_cancel_left₀ _ (by positivity)
  · rw [zero_div]

variable [Fintype I] {X Y : Ω → I → ℝ} {T L R : Matrix I I ℝ} {σ : I → ℝ}
def tensor (α : I → ℕ) (x : I → ℝ) := ∏ i, hermite (α i) (x i)

lemma tensor_cont (α : I → ℕ) : Continuous (tensor α) :=
  continuous_finset_prod _ (fun i _ => (hermite_cont _).comp (continuous_apply i))

variable [DecidableEq I] [IsProbabilityMeasure μ]
theorem diagonal_tensor (hx : Measurable X) (hy : Measurable Y)
    (h : joint μ X Y (diagonal σ)) (α β : I → ℕ) :
    (∫ ω, tensor α (X ω) * tensor β (Y ω) ∂μ) =
       if α = β then ∏ i, σ i ^ α i else 0 := by
  let f := fun (i : I) (z : EuclideanSpace ℝ (Fin 2)) =>
    hermite (α i) (z 0) * hermite (β i) (z 1)
  have hf (i : I) : Continuous (f i) :=
    ((hermite_cont _).comp (PiLp.continuous_apply 2 _ 0)).mul
      ((hermite_cont _).comp (PiLp.continuous_apply 2 _ 1))
  have e := (pair_indep hx hy h).integral_fun_prod_comp (f := f)
    (fun i => (duo_meas hx hy i).aemeasurable) (fun i => (hf i).aestronglyMeasurable)
  simp only [tensor, ← Finset.prod_mul_distrib]
  change (∫ ω, ∏ i, f i (duo X Y i ω) ∂μ) = _
  rw [e]
  have heq (i : I) : (∫ ω, f i (duo X Y i ω) ∂μ) =
      if α i = β i then σ i ^ α i else 0 :=
    pair_normal (hx.eval (a := i)) (hy.eval (a := i)) (σ i) (one_proj h i) _ _
  simp_rw [heq]
  split
  · subst β
    simp
  · rename_i hne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem svd_tensor (hx : Measurable X) (hy : Measurable Y)
    (h : joint μ X Y T) (hl : Lᵀ * L = 1) (hr : Rᵀ * R = 1)
    (ht : T = L * diagonal σ * Rᵀ) (α β : I → ℕ) :
    (∫ ω, tensor α (Lᵀ *ᵥ X ω) * tensor β (Rᵀ *ᵥ Y ω) ∂μ) =
       if α = β then ∏ i, σ i ^ α i else 0 :=
  diagonal_tensor (rot_meas hx L) (rot_meas hy R) (rotate h hl hr ht) α β
end Ia5

#print axioms Ia5.hermite
#print axioms Ia5.hermite_cont
#print axioms Ia5.pair_normal
#print axioms Ia5.tensor
#print axioms Ia5.tensor_cont
#print axioms Ia5.diagonal_tensor
#print axioms Ia5.svd_tensor
