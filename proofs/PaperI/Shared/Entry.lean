import Original
import Ia5

noncomputable section
open MeasureTheory Matrix Finset
open scoped RealInnerProductSpace Matrix
namespace Ia5
variable {Ω D : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype D] [DecidableEq D] {ν : Measure (Bool × D → ℝ)} [IsProbabilityMeasure ν]
  {X Y : Ω → Bool × D → ℝ} {T L R : Matrix (Bool × D) (Bool × D) ℝ} {a b c s : ℝ}

theorem forward_reverse (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν)
    (hν : standard ν) (hg : centeredGaussian μ X Y)
    (ht : ∀ i j, (∫ ω, X ω i * Y ω j ∂μ) = T i j)
    (hT : block T a b c) (hc : 0 < c) (hb : c < b)
    (hs : 0 ≤ s) (hs1 : s < 1)
    (hbound : ∀ x, (T *ᵥ x) ⬝ᵥ (T *ᵥ x) ≤ s^2 * (x ⬝ᵥ x)) :
    (∀ f, tail f → tail (kernel hx hy f) ∧ ‖kernel hx hy f‖ ≤ s^2 * ‖f‖) ∧
    (∀ g, tail g → tail (kernel hy hx g) ∧ ‖kernel hy hx g‖ ≤ s^2 * ‖g‖) :=
  two_way hx hy hν (from_moments hx hy hν hg ht) (block_inj hT hc hb) hs hs1.le hbound

theorem padded {A B : Type*} [Fintype A] [Fintype B]
    (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν)
    (hν : standard ν) (hg : centeredGaussian μ X Y)
    (ht : ∀ i j, (∫ ω, X ω i * Y ω j ∂μ) = T i j)
    (hT : block T a b c) (hc : 0 < c) (hb : c < b)
    (hs : 0 ≤ s) (hs1 : s < 1)
    (hbound : ∀ x, (T *ᵥ x) ⬝ᵥ (T *ᵥ x) ≤ s^2 * (x ⬝ᵥ x))
    (P : Finset A) (Q : Finset B) (u : P → Lp ℝ 2 ν) (v : Q → Lp ℝ 2 ν)
    (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) (hh : ∀ j, tail (v j))
    (C : A → B → ℝ)
    (hC : ∀ (i : P) (j : Q), C i j = ∫ ω, u i (X ω) * v j (Y ω) ∂μ)
    (hz : ∀ i j, i ∉ P ∨ j ∉ Q → C i j = 0) (z : B → ℝ) :
    (∑ i, (∑ j, C i j * z j)^2) ≤ (s^2)^2 * ∑ j, (z j)^2 := by
  have h := family hx hy hν (from_moments hx hy hν hg ht) (block_inj hT hc hb)
    hs hs1.le hbound hu hv hh univ univ (fun j => z j)
  have e (i : A) : (∑ j, C i j * z j) = ∑ j : Q, C i j * z j := by
    rw [sum_coe_sort Q (fun j => C i j * z j)]
    exact (sum_subset (subset_univ _) (fun j _ hj => by rw [hz i j (.inr hj), zero_mul])).symm
  have eq : (∑ i, (∑ j, C i j * z j)^2) = ∑ i : P, (∑ j, C i j * z j)^2 := by
    rw [sum_coe_sort P (fun i => (∑ j, C i j * z j)^2)]
    refine (sum_subset (subset_univ _) ?_).symm
    intro i _ hi
    simp [fun j => hz i j (.inl hi)]
  rw [eq]
  simp_rw [e, hC]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [sum_coe_sort Q (fun j => z j ^ 2)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

omit [IsProbabilityMeasure ν] in
theorem hermite_identity (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν)
    (hν : standard ν) (hg : centeredGaussian μ X Y)
    (ht : ∀ i j, (∫ ω, X ω i * Y ω j ∂μ) = T i j)
    {σ : Bool × D → ℝ} (hl : Lᵀ * L = 1) (hr : Rᵀ * R = 1)
    (hs : T = L * diagonal σ * Rᵀ) (α β : Bool × D → ℕ) :
    (∫ ω, tensor α (Lᵀ *ᵥ X ω) * tensor β (Rᵀ *ᵥ Y ω) ∂μ) =
       if α = β then ∏ i, σ i ^ α i else 0 :=
  svd_tensor hx.measurable hy.measurable (from_moments hx hy hν hg ht) hl hr hs α β
end Ia5

#print axioms Ia5.forward_reverse
#print axioms Ia5.padded
#print axioms Ia5.hermite_identity
