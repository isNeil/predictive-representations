import Mixture
import Block147

noncomputable section
open Matrix Finset Paper2Tilt91
namespace Ia6
variable {D J : Type*} [Fintype D] [Fintype J] [DecidableEq J]
  {s a k l t : ℝ} {M N C : J → J → ℝ} {p q z : J → ℝ}

/-- An actual compression on the common active columns, expressed in spectral coordinates. -/
def represented (D : Type*) [Fintype D] (S : Finset J) (M : J → J → ℝ)
    (z : J → ℝ) (l t k : ℝ) : Prop :=
  ∃ U V : Matrix D S ℝ, Uᵀ * U + Vᵀ * V = 1 ∧
    (∀ i : S, z i = (Vᵀ * V) i i) ∧
    Matrix.of (fun i j : S => M i j) =
      l • (1 : Matrix S S ℝ) - t • (Vᵀ * V) + k • (Uᵀ * V - (Uᵀ * V)ᵀ)

omit [Fintype J] in
lemma level_bound (S : Finset J) (rep : represented D S M z l t k)
    (hl : 2*l = a+t) (ht : 0 < t) (ha : a ≤ l) (hk : 2*k^2 < a*t) :
    (∑ i ∈ S, ∑ j ∈ S, M i j ^ 2) ≤ ∑ i ∈ S, (l^2 - (a*t - 2*k^2)*z i) := by
  obtain ⟨U,V,h,hz,he⟩ := rep
  have e : (∑ i ∈ S, ∑ j ∈ S, M i j ^ 2) = energy (Matrix.of (fun i j : S => M i j)) := by
    simp only [energy, Matrix.of_apply]
    rw [← sum_coe_sort S (fun i => ∑ j ∈ S, M i j ^ 2)]
    exact sum_congr rfl fun i _ => (sum_coe_sort S (fun j => M i j ^ 2)).symm
  have eq : (∑ i ∈ S, (l^2 - (a*t - 2*k^2)*z i)) =
      Fintype.card S * l^2 - (a*t - 2*k^2)*(Vᵀ*V).trace := by
    rw [← sum_coe_sort S (fun i => l^2 - (a*t - 2*k^2)*z i)]
    simp only [hz,sum_sub_distrib,← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul,
      Matrix.trace,diag_apply]
  rw [e,he,eq]
  obtain ⟨hw,hv,_,hc⟩ := B147.compression U V h l t k a hl
  have hh : a*t - 2*k^2 ≤ 2*l*t - 4*k^2 := by
    linarith only [hk, mul_le_mul_of_nonneg_right ha ht.le]
  linarith only [hc,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hv)]

theorem block_gap (hl : 2*l = a+t) (ht : 0 < t) (ha : a ≤ l) (hk : 2*k^2 < a*t)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (he : ∀ i, p i + q i = 1)
    (rep : ∀ r : ℝ, 0 ≤ r → represented D (univ.filter (fun i => r < p i)) M z l t k)
    (hr : ∀ i, (∑ j, N i j ^ 2) ≤ s^4) (hc : ∀ j, (∑ i, N i j ^ 2) ≤ s^4)
    (hC : ∀ i j, C i j = √(p i * p j) * M i j + √(q i * q j) * N i j) :
    (l^2-2*s^4) * (∑ i, q i) + (a*t-2*k^2) * (∑ i, p i * z i) ≤
      Fintype.card J * l^2 - (∑ i, ∑ j, C i j ^ 2) := by
  have h := weighted_gap (d := fun i => (a*t-2*k^2)*z i) hp hq he
    (fun r hr => level_bound _ (rep r hr) hl ht ha hk) hr hc hC
  simp_rw [mul_left_comm (p _) (a*t-2*k^2), ← Finset.mul_sum] at h
  exact h
end Ia6

#print axioms Ia6.represented
#print axioms Ia6.level_bound
#print axioms Ia6.block_gap
