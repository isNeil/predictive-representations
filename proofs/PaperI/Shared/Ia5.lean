import Svd
import Low
import Readout

noncomputable section
open MeasureTheory Matrix Finset
open scoped RealInnerProductSpace Matrix
namespace Ia5

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [DecidableEq I] {ν : Measure (I → ℝ)} [IsProbabilityMeasure ν]
  {X Y : Ω → I → ℝ} {T L R : Matrix I I ℝ} {σ : I → ℝ} {s : ℝ}

lemma cross (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν)
    (hν : standard ν) (h : joint μ X Y T)
    (hl : Lᵀ * L = 1) (hr : Rᵀ * R = 1) (ht : T = L * diagonal σ * Rᵀ)
    (α β : I → ℕ) :
    ⟪frame hν hl α,kernel hx hy (frame hν hr β)⟫ =
      if α = β then ∏ i, σ i ^ α i else 0 := by
  rw [test]
  refine Eq.trans (integral_congr_ae ?_) (svd_tensor hx.measurable hy.measurable h hl hr ht α β)
  filter_upwards [hx.quasiMeasurePreserving.ae_eq_comp (frame_ae hν hl α),
    hy.quasiMeasurePreserving.ae_eq_comp (frame_ae hν hr β)] with ω ha hb
  exact congrArg₂ (· * ·) ha hb

theorem two_way (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν)
    (hν : standard ν) (h : joint μ X Y T) (hi : ∀ x, T *ᵥ x = 0 → x = 0)
    (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hb : ∀ x, (T *ᵥ x) ⬝ᵥ (T *ᵥ x) ≤ s^2 * (x ⬝ᵥ x)) :
    (∀ f, tail f → tail (kernel hx hy f) ∧ ‖kernel hx hy f‖ ≤ s^2 * ‖f‖) ∧
    (∀ g, tail g → tail (kernel hy hx g) ∧ ‖kernel hy hx g‖ ≤ s^2 * ‖g‖) := by
  obtain ⟨L,R,σ,hl,hr,ht,hσ⟩ := factor hi hs hb
  simpa only [high_iff, reverse] using both hs hs1 hσ (cross hx hy hν h hl hr ht)

theorem family {A B : Type*} [Fintype A] [Fintype B] {u : A → Lp ℝ 2 ν} {v : B → Lp ℝ 2 ν}
    (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν)
    (hν : standard ν) (h : joint μ X Y T) (hi : ∀ x, T *ᵥ x = 0 → x = 0)
    (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hb : ∀ x, (T *ᵥ x) ⬝ᵥ (T *ᵥ x) ≤ s^2 * (x ⬝ᵥ x))
    (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) (hh : ∀ j, tail (v j))
    (a : Finset A) (b : Finset B) (z : B → ℝ) :
    (∑ i ∈ a, (∑ j ∈ b, (∫ ω, u i (X ω) * v j (Y ω) ∂μ) * z j)^2)
      ≤ (s^2)^2 * ∑ j ∈ b, (z j)^2 := by
  obtain ⟨L,R,σ,hl,hr,ht,hσ⟩ := factor hi hs hb
  have hh' := fun j => (high_iff hν hr _).mpr (hh j)
  have hg := (both hs hs1 hσ (cross hx hy hν h hl hr ht)).1
  simpa only [test] using compressed hu hv hh' (fun x fx => (hg x fx).2) a b z

theorem sharp_at (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν)
    (hν : standard ν) (h : joint μ X Y T)
    (hl : Lᵀ * L = 1) (hr : Rᵀ * R = 1) (ht : T = L * diagonal σ * Rᵀ) (i : I) :
    ∃ u v : Lp ℝ 2 ν, tail u ∧ tail v ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      ⟪u,kernel hx hy v⟫ = (σ i)^2 ∧ ⟪v,kernel hy hx u⟫ = (σ i)^2 := by
  let α : I → ℕ := Pi.single i 2
  have htail (M : Matrix I I ℝ) (hm : Mᵀ * M = 1) : tail (frame hν hm α) := by
    apply (high_iff hν hm _).mp
    intro β hβ
    have hn : β ≠ α := by
      rintro rfl
      simp [α,Pi.single_apply] at hβ
    rw [orthonormal_iff_ite.mp (frame hν hm).orthonormal, if_neg hn]
  have e := cross hx hy hν h hl hr ht α α
  rw [if_pos rfl, prod_eq_single i] at e
  · rw [show α i = 2 by simp [α]] at e
    refine ⟨_,_, htail L hl, htail R hr, (frame hν hl).orthonormal.1 α,
      (frame hν hr).orthonormal.1 α, e, ?_⟩
    rw [← reverse, ContinuousLinearMap.adjoint_inner_right, real_inner_comm, e]
  · intro j _ hj
    simp [α,Pi.single_eq_of_ne hj]
  · simp
end Ia5

#print axioms Ia5.cross
#print axioms Ia5.two_way
#print axioms Ia5.family
#print axioms Ia5.sharp_at
