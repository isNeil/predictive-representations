import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
noncomputable section
open MeasureTheory Finset Real
namespace Ia6

/-- Ia.6 scalar step. Right-hand side also works when an energy is zero. -/
lemma mix_order {p q r t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (h : r+t = 1) (x y : ℝ) :
    (√p*√r*x + √t*√q*y)^2 ≤ p*x^2 + q*y^2 := by
  have e : (√p*√r*x + √t*√q*y)^2 + (√p*√t*x - √r*√q*y)^2 =
      ((√r)^2+(√t)^2)*((√p)^2*x^2+(√q)^2*y^2) := by ring
  rw [Real.sq_sqrt hr, Real.sq_sqrt ht, Real.sq_sqrt hp, Real.sq_sqrt hq,h,one_mul] at e
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq e

lemma mix_min {p q r t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (ha : p+q = 1) (hb : r+t = 1) (x y : ℝ) :
    (√(p*r)*x + √(q*t)*y)^2 ≤ min p r*x^2 + max q t*y^2 := by
  rw [Real.sqrt_mul hp, Real.sqrt_mul hq]
  rcases le_total p r with he|he
  · rw [min_eq_left he, max_eq_left (by linarith : t ≤ q), mul_comm (√q)]
    exact mix_order hp hq hr ht hb x y
  · rw [min_eq_right he, max_eq_right (by linarith : q ≤ t), mul_comm (√p)]
    exact mix_order hr ht hp hq ha x y

def slice (p w : ℝ) := (Set.Ico 0 p).indicator (fun _ => w)

lemma slice_int (p w : ℝ) : Integrable (slice p w) volume := by
  apply (integrable_indicator_iff measurableSet_Ico).mpr
  exact integrableOn_const (by simp [Real.volume_Ico])

lemma slice_eq {p : ℝ} (hp : 0 ≤ p) (w : ℝ) : (∫ t, slice p w t) = p*w := by
  rw [slice, integral_indicator measurableSet_Ico, setIntegral_const,
      Real.volume_real_Ico, sub_zero, max_eq_left hp, smul_eq_mul]

variable {J : Type*} [Fintype J] {M N C : J → J → ℝ} {p q : J → ℝ} {l s : ℝ}
lemma layers {w : J → ℝ} (hp : ∀ i, 0 ≤ p i)
    (h : ∀ t : ℝ, 0 ≤ t → let S := univ.filter (fun i => t < p i)
      (∑ i ∈ S, ∑ j ∈ S, M i j ^ 2) ≤ ∑ i ∈ S, w i) :
    (∑ i, ∑ j, min (p i) (p j) * M i j ^ 2) ≤ ∑ i, p i * w i := by
  have hi (i : J) : Integrable (fun t => ∑ j, slice (min (p i) (p j)) (M i j ^ 2) t) volume :=
    integrable_finset_sum _ (fun j _ => slice_int _ _)
  have le (t : ℝ) : (∑ i, ∑ j, slice (min (p i) (p j)) (M i j ^ 2) t) ≤
      ∑ i, slice (p i) (w i) t := by
    by_cases ht : 0 ≤ t
    · have he := h t ht
      simp only [sum_filter] at he
      simp only [slice, Set.indicator, Set.mem_Ico, ht, true_and, lt_min_iff, ite_and]
      simp_rw [sum_ite_irrel, sum_const_zero]
      exact he
    · simp [slice,Set.indicator,ht]
  have e := integral_mono (integrable_finset_sum _ (fun i _ => hi i))
    (integrable_finset_sum _ (fun i _ => slice_int (p i) (w i))) le
  rw [integral_finset_sum _ (fun i _ => hi i),
      integral_finset_sum _ (fun i _ => slice_int (p i) (w i))] at e
  have eq (i : J) : (∫ t, ∑ j, slice (min (p i) (p j)) (M i j ^ 2) t) =
      ∑ j, min (p i) (p j) * M i j ^ 2 := by
    rw [integral_finset_sum _ (fun j _ => slice_int _ _)]
    exact sum_congr rfl fun j _ => slice_eq (le_min (hp i) (hp j)) _
  simpa only [eq, fun i => slice_eq (hp i) (w i)] using e

lemma residual (hq : ∀ i, 0 ≤ q i)
    (hr : ∀ i, (∑ j, N i j ^ 2) ≤ s^4) (hc : ∀ j, (∑ i, N i j ^ 2) ≤ s^4) :
    (∑ i, ∑ j, max (q i) (q j) * N i j ^ 2) ≤ 2 * (∑ i, q i * s^4) := by
  calc
    _ ≤ ∑ i, ∑ j, (q i + q j) * N i j ^ 2 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (max_le (le_add_of_nonneg_right (hq j))
          (le_add_of_nonneg_left (hq i))) (sq_nonneg _)
    _ = (∑ i, q i * ∑ j, N i j ^ 2) + ∑ j, q j * ∑ i, N i j ^ 2 := by
      simp only [add_mul, sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm (f := fun i j => q j * N i j ^ 2)]
    _ ≤ _ := by
      rw [two_mul]
      exact add_le_add (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hr i) (hq i)))
        (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hc i) (hq i)))

theorem weighted_gap {d : J → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (he : ∀ i, p i + q i = 1)
    (hm : ∀ t : ℝ, 0 ≤ t → let S := univ.filter (fun i => t < p i)
      (∑ i ∈ S, ∑ j ∈ S, M i j ^ 2) ≤ ∑ i ∈ S, (l^2 - d i))
    (hr : ∀ i, (∑ j, N i j ^ 2) ≤ s^4) (hc : ∀ j, (∑ i, N i j ^ 2) ≤ s^4)
    (hC : ∀ i j, C i j = √(p i * p j) * M i j + √(q i * q j) * N i j) :
    (l^2-2*s^4) * (∑ i, q i) + (∑ i, p i * d i) ≤ Fintype.card J * l^2 - (∑ i, ∑ j, C i j ^ 2) := by
  have h : (∑ i, ∑ j, C i j ^ 2) ≤
      ∑ i, ∑ j, (min (p i) (p j) * M i j ^ 2 + max (q i) (q j) * N i j ^ 2) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [hC]
    exact mix_min (hp i) (hq i) (hp j) (hq j) (he i) (he j) _ _
  simp only [sum_add_distrib] at h
  have hb := h.trans (add_le_add (layers hp hm) (residual hq hr hc))
  have e : (∑ i, p i) + (∑ i, q i) = Fintype.card J := by
    rw [← sum_add_distrib]
    simp [he]
  simp only [mul_sub, sum_sub_distrib, ← Finset.sum_mul] at hb
  rw [← e]
  linarith
end Ia6

#print axioms Ia6.mix_order
#print axioms Ia6.mix_min
#print axioms Ia6.slice
#print axioms Ia6.slice_int
#print axioms Ia6.slice_eq
#print axioms Ia6.layers
#print axioms Ia6.residual
#print axioms Ia6.weighted_gap
