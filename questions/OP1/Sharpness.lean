import questions.OP1.CompressionGap
import Mathlib.Tactic.FinCases

open Open172 Matrix
namespace OP1Proof

/-- Independent penalties x on R and y on V, in one dimension d. -/
def penalties (a b c s x y : ℝ) (d : ℕ) : Prop :=
  ∀ U V R H : Mat d, valid s U V R H →
    sqF (compression a b c U V R H) + x * sqF R + y * sqF V ≤
    (d : ℝ) * (top a b c)^2

theorem common {a b c s r : ℝ} {d : ℕ} :
    uniformBound a b c s r d ↔ penalties a b c s r r d := by
  unfold uniformBound penalties
  constructor <;> intro h U V R H hv <;> linarith only [h U V R H hv]

/-- The residual-only witness leaves the coefficient on V unrestricted. -/
theorem residual_limit {a b c s x y : ℝ} (h : penalties a b c s x y 1) :
    x ≤ (top a b c)^2 - s^4 := by
  let H : Mat 1 := (s^2) • (1 : Mat 1)
  have hv : valid s 0 0 1 H := by
    constructor
    · simp [gram]
    · intro v
      simp only [Fin.sum_univ_one, H, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
      exact le_of_eq (by ring)
  have e := h 0 0 1 H hv
  simp [sqF, compression, gram, H] at e
  linarith only [e]

/-- U = E₁₁ and V = E₁₂ give equality with no residual energy. -/
theorem linear_limit {a b c s x y : ℝ} (h : penalties a b c s x y 2) :
    y ≤ a*gap a b c - 2*((b+c)/2)^2 := by
  let U : Mat 2 := !![1,0;0,0]
  let V : Mat 2 := !![0,1;0,0]
  have hv : valid s U V 0 0 := by
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [gram,U,V,Matrix.mul_apply,Fin.sum_univ_two]
    · intro v
      simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have e := h U V 0 0 hv
  norm_num [sqF,compression,gram,U,V,Matrix.mul_apply,Fin.sum_univ_two,top] at e
  linarith only [e]

theorem residual_ceiling {a b c s r : ℝ} (h : uniformBound a b c s r 1) :
    r ≤ (top a b c)^2 - s^4 := residual_limit (common.mp h)

theorem linear_ceiling {a b c s r : ℝ} (h : uniformBound a b c s r 2) :
    r ≤ a*gap a b c - 2*((b+c)/2)^2 := linear_limit (common.mp h)

theorem threshold {a b c s r : ℝ} (hr : 0 < r)
    (h : uniformBound a b c s r 1) (ht : 0 ≤ top a b c) :
    s^2 < top a b c := by
  have he := residual_ceiling h
  by_contra! hle
  have hm := mul_self_le_mul_self ht hle
  nlinarith only [hm,hr,he]

/-- Complete feasible region for the two dimension-independent penalties. -/
theorem penalties_iff {a b c s x y : ℝ} (hyp : strip a b c s) :
    (∀ d : ℕ, 0 < d → penalties a b c s x y d) ↔
    x ≤ (top a b c)^2 - s^4 ∧ y ≤ a*gap a b c - 2*((b+c)/2)^2 := by
  constructor
  · intro h
    exact ⟨residual_limit (h 1 (by decide)), linear_limit (h 2 (by decide))⟩
  · rintro ⟨hx,hy⟩ d _ U V R H hv
    have hr := nn R
    have hn := nn V
    rw [n_eq] at hr hn
    linarith only [sharp hyp U V R H hv, mul_le_mul_of_nonneg_right hx hr,
      mul_le_mul_of_nonneg_right hy hn]

/-- For each strip tuple, the original bound holds exactly up to this endpoint. -/
theorem optimal_gap {a b c s r : ℝ} (hyp : strip a b c s) :
    (∀ d : ℕ, 0 < d → uniformBound a b c s r d) ↔
    r ≤ min ((top a b c)^2 - s^4) (a*gap a b c - 2*((b+c)/2)^2) := by
  simp only [common, le_min_iff]
  exact penalties_iff hyp

end OP1Proof
