import Poly
import Unique

noncomputable section
open MeasureTheory ProbabilityTheory Real Matrix Finset
open scoped RealInnerProductSpace Matrix ENNReal NNReal

namespace Ia5
variable {I : Type*} [Fintype I] {ν : Measure (I → ℝ)}

def standard (ν : Measure (I → ℝ)) := ∀ a : I → ℝ,
  projLaw ν (fun x => a ⬝ᵥ x) (a ⬝ᵥ a)

variable [DecidableEq I] {L : Matrix I I ℝ}

lemma exp_abs (h : standard ν) (u : StrongDual ℝ (I → ℝ)) :
    MemLp (fun x => exp |u x|) 2 ν := by
  have hi (v : StrongDual ℝ (I → ℝ)) : Integrable (fun x => exp (v x)) ν := by
    obtain ⟨a,ha⟩ := dual_vec v
    simp_rw [ha]
    by_contra hn
    have he := proj_mgf (h a)
    rw [integral_undef hn] at he
    exact (exp_pos _).ne he
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  refine ((hi (u + u)).add (hi (-u + -u))).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
    sq, ← exp_add, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  rcases le_total 0 (u x) with hx|hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (exp_pos _).le
  · rw [abs_of_nonpos hx]
    exact le_add_of_nonneg_left (exp_pos _).le

lemma standard_joint (h : standard ν) : joint ν id id 1 := by
  intro u v
  have e : (u + v) ⬝ᵥ (u + v) = u ⬝ᵥ u + 2 * (u ⬝ᵥ v) + v ⬝ᵥ v := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm v u]
    ring
  simpa only [e, id_eq, one_mulVec, add_dotProduct] using h (u+v)

variable [IsProbabilityMeasure ν]

lemma gram (h : standard ν) (hl : Lᵀ * L = 1) (α β : I → ℕ) :
    (∫ x, tensor α (Lᵀ *ᵥ x) * tensor β (Lᵀ *ᵥ x) ∂ν) = if α = β then 1 else 0 := by
  have eq : (1 : Matrix I I ℝ) = L * diagonal (fun _ => 1) * Lᵀ := by
    rw [diagonal_one, Matrix.mul_one, Matrix.mul_eq_one_comm.mp hl]
  simpa using svd_tensor measurable_id measurable_id (standard_joint h) hl hl eq α β

lemma tensor_mem (h : standard ν) (hl : Lᵀ * L = 1) (α : I → ℕ) :
    MemLp (fun x => tensor α (Lᵀ *ᵥ x)) 2 ν := by
  have hm : Measurable (fun x => tensor α (Lᵀ *ᵥ x)) := (tensor_cont α).measurable.comp (rot_meas measurable_id L)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  simp only [sq]
  by_contra hn
  have e := gram h hl α α
  rw [integral_undef hn, if_pos rfl] at e
  exact zero_ne_one e

def atom (h : standard ν) (hl : Lᵀ * L = 1) (α : I → ℕ) : Lp ℝ 2 ν :=
  (tensor_mem h hl α).toLp _

lemma atom_ae (h : standard ν) (hl : Lᵀ * L = 1) (α : I → ℕ) :
    ⇑(atom h hl α) =ᵐ[ν] fun x => tensor α (Lᵀ *ᵥ x) := (tensor_mem h hl α).coeFn_toLp

lemma orth (h : standard ν) (hl : Lᵀ * L = 1) : Orthonormal ℝ (atom h hl) := by
  rw [orthonormal_iff_ite]
  intro α β
  rw [L2.inner_def, ← gram h hl]
  refine integral_congr_ae ?_
  filter_upwards [atom_ae h hl α, atom_ae h hl β] with x ha hb
  simp [ha, hb, mul_comm]

lemma complete (h : standard ν) (hl : Lᵀ * L = 1) :
    (Submodule.span ℝ (Set.range (atom h hl)))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro f hf
  have hc : cancels ν L f := by
    intro α
    have ho := Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self (f := atom h hl) α)) hf
    rw [L2.inner_def] at ho
    have ee : (∫ x, f x * tensor α (Lᵀ *ᵥ x) ∂ν) = 0 := by
      refine Eq.trans (integral_congr_ae ?_) ho
      filter_upwards [atom_ae h hl α] with x hx
      simp [hx]
    have hi : Integrable (fun x => f x * tensor α (Lᵀ *ᵥ x)) ν :=
      (Lp.memLp f).integrable_mul (tensor_mem h hl α)
    simp_rw [raw_tensor, mul_left_comm (f _) (∏ i, √((α i).factorial : ℝ))]
    exact ⟨hi.const_mul _, by rw [integral_const_mul, ee, mul_zero]⟩
  have hu := unique_moments (⇑f) ((Lp.memLp f).integrable (by norm_num))
    (fun u => (Lp.memLp f).abs.integrable_mul (exp_abs h u))
    (cancel_power hc (Matrix.mul_eq_one_comm.mp hl))
  exact (Submodule.mem_bot ℝ).mpr (Lp.ext (hu.trans (Lp.coeFn_zero ℝ 2 ν).symm))

def frame (h : standard ν) (hl : Lᵀ * L = 1) : HilbertBasis (I → ℕ) ℝ (Lp ℝ 2 ν) :=
  HilbertBasis.mkOfOrthogonalEqBot (orth h hl) (complete h hl)

lemma frame_ae (h : standard ν) (hl : Lᵀ * L = 1) (α : I → ℕ) :
    ⇑(frame h hl α) =ᵐ[ν] fun x => tensor α (Lᵀ *ᵥ x) := by
  unfold frame
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact atom_ae h hl α
end Ia5

#print axioms Ia5.standard
#print axioms Ia5.exp_abs
#print axioms Ia5.standard_joint
#print axioms Ia5.gram
#print axioms Ia5.tensor_mem
#print axioms Ia5.atom
#print axioms Ia5.atom_ae
#print axioms Ia5.orth
#print axioms Ia5.complete
#print axioms Ia5.frame
#print axioms Ia5.frame_ae
