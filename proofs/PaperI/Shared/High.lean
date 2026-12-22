import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
noncomputable section
open MeasureTheory Finset
open scoped RealInnerProductSpace

namespace Ia5
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {σ : I → ℝ} {s : ℝ}

/-- Vanishing low coefficients, relative to one of the two singular frames. -/
def high (b : HilbertBasis (I → ℕ) ℝ E) (x : E) : Prop :=
  ∀ α, (∑ i, α i) < 2 → ⟪b α,x⟫ = 0

lemma weight_le (hs : 0 ≤ s) (hs1 : s ≤ 1) (hσ : ∀ i, 0 ≤ σ i ∧ σ i ≤ s)
    (α : I → ℕ) (hα : 2 ≤ ∑ i, α i) :
    0 ≤ (∏ i, σ i ^ α i) ∧ (∏ i, σ i ^ α i) ≤ s^2 := by
  refine ⟨prod_nonneg (fun i _ => pow_nonneg (hσ i).1 _), ?_⟩
  calc
    _ ≤ ∏ i, s ^ α i := prod_le_prod (fun i _ => pow_nonneg (hσ i).1 _)
      (fun i _ => pow_le_pow_left₀ (hσ i).1 (hσ i).2 _)
    _ = _ := prod_pow_eq_pow_sum _ _ _
    _ ≤ s^2 := pow_le_pow_of_le_one hs hs1 hα

variable {l r : HilbertBasis (I → ℕ) ℝ E} {K : E →L[ℝ] E}

lemma coefficient (h : ∀ α β, ⟪l α, K (r β)⟫ =
    if α = β then ∏ i, σ i ^ α i else 0) (x : E) (α : I → ℕ) :
    ⟪l α,K x⟫ = (∏ i, σ i ^ α i) * ⟪r α,x⟫ := by
  have a := ((r.hasSum_repr x).mapL K).mapL (innerSL ℝ (l α))
  simp only [innerSL_apply, map_smul, HilbertBasis.repr_apply_apply, h] at a
  refine a.unique ?_
  convert (hasSum_ite_eq α ((∏ i, σ i ^ α i) * ⟪r α,x⟫)) using 1
  funext β
  by_cases hβ : β = α
  · subst β
    simp [mul_comm]
  · simp [hβ, Ne.symm hβ]

lemma contract (hs : 0 ≤ s) (hs1 : s ≤ 1) (hσ : ∀ i, 0 ≤ σ i ∧ σ i ≤ s)
    (h : ∀ α β, ⟪l α, K (r β)⟫ = if α = β then ∏ i, σ i ^ α i else 0)
    {x : E} (hx : high r x) : high l (K x) ∧ ‖K x‖ ≤ s^2 * ‖x‖ := by
  constructor
  · intro α hα
    rw [coefficient h, hx α hα, mul_zero]
  · have b : ⟪K x,K x⟫ ≤ (s^2)^2 * ⟪x,x⟫ := by
      refine hasSum_le ?_ (l.hasSum_inner_mul_inner _ _) ((r.hasSum_inner_mul_inner _ _).mul_left _)
      intro α
      rw [real_inner_comm (l α), real_inner_comm (r α), coefficient h]
      by_cases ha : (∑ i, α i) < 2
      · simp [hx α ha]
      obtain ⟨hm, hb⟩ := weight_le hs hs1 hσ α (le_of_not_gt ha)
      rw [← sq, ← sq, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm hb _) (sq_nonneg _)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_pow] at b
    exact le_of_sq_le_sq b (by positivity)

lemma both [CompleteSpace E] (hs : 0 ≤ s) (hs1 : s ≤ 1) (hσ : ∀ i, 0 ≤ σ i ∧ σ i ≤ s)
    (h : ∀ α β, ⟪l α, K (r β)⟫ = if α = β then ∏ i, σ i ^ α i else 0) :
    (∀ x, high r x → high l (K x) ∧ ‖K x‖ ≤ s^2 * ‖x‖) ∧
    (∀ y, high l y → high r (K.adjoint y) ∧ ‖K.adjoint y‖ ≤ s^2 * ‖y‖) := by
  refine ⟨fun _ => contract hs hs1 hσ h, fun _ => contract hs hs1 hσ ?_⟩
  intro α β
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm, h]
  split
  · subst β
    simp
  · rename_i he
    simp [Ne.symm he]

theorem compressed {A B : Type*} [Fintype A] [Fintype B] {u : A → E} {v : B → E}
    (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) (hh : ∀ j, high r (v j))
    (hb : ∀ x, high r x → ‖K x‖ ≤ s^2 * ‖x‖)
    (a : Finset A) (b : Finset B) (z : B → ℝ) :
    (∑ i ∈ a, (∑ j ∈ b, ⟪u i,K (v j)⟫ * z j)^2) ≤ (s^2)^2 * ∑ j ∈ b, (z j)^2 := by
  let w := ∑ j ∈ b, z j • v j
  have hw : high r w := by
    intro α ha
    simp [w, inner_sum, inner_smul_right, fun j => hh j α ha]
  have hn : ‖w‖ ^ 2 = ∑ j ∈ b, (z j)^2 := by
    rw [← real_inner_self_eq_norm_sq, hv.inner_sum]
    simp [sq]
  have he (i : A) : (∑ j ∈ b, ⟪u i,K (v j)⟫ * z j) = ⟪u i,K w⟫ := by
    simp [w, map_sum, inner_sum, inner_smul_right, mul_comm]
  simp_rw [he]
  have hp := hu.sum_inner_products_le (s := a) (K w)
  simp only [Real.norm_eq_abs, sq_abs] at hp
  refine hp.trans ?_
  rw [← hn, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb w hw) _
end Ia5

#print axioms Ia5.high
#print axioms Ia5.weight_le
#print axioms Ia5.coefficient
#print axioms Ia5.contract
#print axioms Ia5.both
#print axioms Ia5.compressed
