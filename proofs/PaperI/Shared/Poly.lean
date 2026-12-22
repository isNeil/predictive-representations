import Tensor
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory ProbabilityTheory Real Matrix Finset
open scoped RealInnerProductSpace Matrix ENNReal NNReal

noncomputable section
namespace Ia5
variable {I : Type*} [Fintype I]

def raw (α : I → ℕ) (x : I → ℝ) := ∏ i, he (α i) (x i)

lemma raw_tensor (α : I → ℕ) (x : I → ℝ) :
    raw α x = (∏ i, √((α i).factorial : ℝ)) * tensor α x := by
  unfold raw tensor hermite
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [mul_div_cancel₀ _ (by positivity)]

variable [DecidableEq I]
lemma raw_step (α : I → ℕ) (x : I → ℝ) (i : I) :
    x i * raw α x = raw (Function.update α i (α i+1)) x +
      (α i : ℝ) * raw (Function.update α i (α i-1)) x := by
  let c := ∏ j ∈ univ.erase i, he (α j) (x j)
  have e (k : ℕ) : raw (Function.update α i k) x = he k (x i) * c := by
    unfold raw
    rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [e, e, show raw α x = he (α i) (x i) * c from
    (mul_prod_erase _ (fun j => he (α j) (x j)) (mem_univ i)).symm]
  cases α i with
  | zero => simp [he]
  | succ k =>
    rw [show he (k+2) (x i) = x i * he (k+1) (x i) - (k+1 : ℝ) * he k (x i) from by rw [he]]
    simp only [Nat.add_sub_cancel, Nat.cast_succ]
    ring

lemma dual_vec (u : StrongDual ℝ (I → ℝ)) :
    ∃ a : I → ℝ, ∀ x, u x = a ⬝ᵥ x := by
  refine ⟨fun i => u (Pi.single i 1), fun x => ?_⟩
  have h : x = ∑ i, x i • (Pi.single i 1 : I → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h, map_sum]
  simp [dotProduct, mul_comm]

variable {ν : Measure (I → ℝ)} {L : Matrix I I ℝ}
def cancels (ν : Measure (I → ℝ)) (L : Matrix I I ℝ) (f : (I → ℝ) → ℝ) :=
  ∀ α, Integrable (fun x => f x * raw α (Lᵀ *ᵥ x)) ν ∧
    (∫ x, f x * raw α (Lᵀ *ᵥ x) ∂ν) = 0

lemma cancel_step {f : (I → ℝ) → ℝ} (h : cancels ν L f) (i : I) :
    cancels ν L (fun x => f x * (Lᵀ *ᵥ x) i) := by
  intro α
  let g := fun β x => f x * raw β (Lᵀ *ᵥ x)
  let a := Function.update α i (α i+1)
  let b := Function.update α i (α i-1)
  have e : (fun x => f x * (Lᵀ *ᵥ x) i * raw α (Lᵀ *ᵥ x)) =
      fun x => g a x + (α i : ℝ) * g b x := by
    funext x
    rw [mul_assoc, raw_step]
    unfold g a b
    ring
  rw [e]
  refine ⟨(h a).1.add ((h b).1.const_mul _), ?_⟩
  rw [integral_add (h a).1 ((h b).1.const_mul _), integral_const_mul, (h a).2, (h b).2]
  ring

lemma cancel_power {f : (I → ℝ) → ℝ} (h : cancels ν L f) (hl : L * Lᵀ = 1)
    (u : StrongDual ℝ (I → ℝ)) (n : ℕ) : (∫ x, f x * u x ^ n ∂ν) = 0 := by
  obtain ⟨a,ha⟩ := dual_vec u
  let w := Lᵀ *ᵥ a
  have eq (x : I → ℝ) : u x = w ⬝ᵥ Lᵀ *ᵥ x := by
    rw [ha, show w = Lᵀ *ᵥ a from rfl, rot_dot, transpose_transpose,
      mulVec_mulVec, hl, one_mulVec]
  have pow_cancel (k : ℕ) : cancels ν L (fun x => f x * u x ^ k) := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      intro α
      let G := fun i x => w i * (f x * u x ^ k * (Lᵀ *ᵥ x) i * raw α (Lᵀ *ᵥ x))
      have hi (i : I) : Integrable (G i) ν := ((cancel_step ih i α).1.const_mul _)
      have e : (fun x => f x * u x ^ (k+1) * raw α (Lᵀ *ᵥ x)) =
          fun x => ∑ i, G i x := by
        funext x
        rw [pow_succ, eq, dotProduct, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine sum_congr rfl fun i _ => ?_
        unfold G
        rw [eq, dotProduct]
        ring
      rw [e]
      refine ⟨integrable_finset_sum _ (fun i _ => hi i), ?_⟩
      rw [integral_finset_sum _ (fun i _ => hi i)]
      refine sum_eq_zero fun i _ => ?_
      unfold G
      rw [integral_const_mul, (cancel_step ih i α).2, mul_zero]
  simpa [raw, he] using (pow_cancel n 0).2
end Ia5

#print axioms Ia5.raw
#print axioms Ia5.raw_tensor
#print axioms Ia5.raw_step
#print axioms Ia5.dual_vec
#print axioms Ia5.cancels
#print axioms Ia5.cancel_step
#print axioms Ia5.cancel_power
