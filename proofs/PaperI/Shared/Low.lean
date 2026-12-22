import Basis
import High

noncomputable section
open MeasureTheory Matrix Finset
open scoped RealInnerProductSpace Matrix

namespace Ia5
variable {I : Type*} [Fintype I] {ν : Measure (I → ℝ)}

def tail (f : Lp ℝ 2 ν) : Prop :=
  (∫ x, f x ∂ν) = 0 ∧ ∀ i, (∫ x, x i * f x ∂ν) = 0

lemma tensor_zero (x : I → ℝ) : tensor 0 x = 1 := by
  simp [tensor, hermite, he]

variable [DecidableEq I] {L : Matrix I I ℝ}

lemma tensor_one (x : I → ℝ) (i : I) : tensor (Pi.single i 1) x = x i := by
  unfold tensor
  rw [Finset.prod_eq_single i]
  · simp [hermite, he]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj, hermite, he]
  · simp

lemma low_index (α : I → ℕ) (h : ∑ i, α i < 2) :
    α = 0 ∨ ∃ i, α = Pi.single i 1 := by
  by_cases he : α = 0
  · exact Or.inl he
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  change α i ≠ 0 at hi
  have e := Finset.sum_erase_add _ α (mem_univ i)
  have hz : ∑ j ∈ univ.erase i, α j = 0 := by omega
  refine Or.inr ⟨i, ?_⟩
  funext j
  by_cases hj : j = i
  · subst j
    rw [Pi.single_eq_same]
    omega
  · rw [Pi.single_eq_of_ne hj]
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz j
      (mem_erase.mpr ⟨hj,mem_univ _⟩)

variable [IsProbabilityMeasure ν]
lemma frame_test (h : standard ν) (hl : Lᵀ * L = 1) (f : Lp ℝ 2 ν) (α : I → ℕ) :
    ⟪frame h hl α,f⟫ = ∫ x, tensor α (Lᵀ *ᵥ x) * f x ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [frame_ae h hl α] with x hx
  simp [hx,mul_comm]

lemma first_test (h : standard ν) (hl : Lᵀ * L = 1) (f : Lp ℝ 2 ν) (i : I) :
    ⟪frame h hl (Pi.single i 1),f⟫ = (Lᵀ *ᵥ fun j => ∫ x, x j * f x ∂ν) i := by
  have hi (j : I) : MemLp (fun x : I → ℝ => x j) 2 ν := by
    simpa [tensor_one] using tensor_mem h (L := 1) (by simp) (Pi.single j 1)
  rw [frame_test]
  simp only [tensor_one, mulVec, dotProduct, sum_mul, mul_assoc]
  have hi' (j : I) : Integrable (fun x => Lᵀ i j * (x j * f x)) ν :=
    ((hi j).integrable_mul (Lp.memLp f)).const_mul _
  rw [integral_finset_sum _ (fun j _ => hi' j)]
  simp only [integral_const_mul]

lemma high_iff (h : standard ν) (hl : Lᵀ * L = 1) (f : Lp ℝ 2 ν) :
    high (frame h hl) f ↔ tail f := by
  have hzero : ⟪frame h hl 0,f⟫ = ∫ x, f x ∂ν := by simp [frame_test, tensor_zero]
  constructor
  · intro hh
    refine ⟨hzero.symm.trans (hh 0 (by simp)), ?_⟩
    let v := fun j => ∫ x, x j * f x ∂ν
    have hz : Lᵀ *ᵥ v = 0 := by
      ext i
      exact (first_test h hl f i).symm.trans
        (hh _ (by simp [Pi.single_apply]))
    have hv := congrArg (fun z => L *ᵥ z) hz
    simp only [mulVec_mulVec, Matrix.mul_eq_one_comm.mp hl, one_mulVec, mulVec_zero] at hv
    exact fun i => congrFun hv i
  · rintro ⟨h0,h1⟩ α ha
    rcases low_index α ha with rfl|⟨i,rfl⟩
    · exact hzero.trans h0
    · rw [first_test, show (fun j => ∫ x, x j * f x ∂ν) = 0 from funext h1, mulVec_zero]
      rfl
end Ia5

#print axioms Ia5.tail
#print axioms Ia5.tensor_zero
#print axioms Ia5.tensor_one
#print axioms Ia5.low_index
#print axioms Ia5.frame_test
#print axioms Ia5.first_test
#print axioms Ia5.high_iff
