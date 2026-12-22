import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
open MeasureTheory Real Filter
namespace Ia5
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Probabilists' Hermite recurrence. -/
def he : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n+2, x => x * he (n+1) x - (n+1 : ℝ) * he n x

lemma he_cont (n : ℕ) : Continuous (he n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_id
  | more n h k => exact (continuous_id.mul k).sub (continuous_const.mul h)

lemma dominate (w x t r : ℝ) (hr : r ∈ Metric.ball t 1) :
    ‖x * w * exp (r*x)‖ ≤ ‖w * exp ((t+2)*x)‖ + ‖w * exp ((t-2)*x)‖ := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
  simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  rw [mul_comm |x|, mul_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h : |x| ≤ exp |x| := by linarith [add_one_le_exp |x|]
  refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans ?_
  rw [← exp_add]
  rcases le_total 0 x with hx|hx
  · refine le_add_of_le_of_nonneg (exp_le_exp.mpr ?_) (exp_pos _).le
    rw [abs_of_nonneg hx]
    nlinarith [mul_le_mul_of_nonneg_right hr.2.le hx]
  · refine le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr ?_)
    rw [abs_of_nonpos hx]
    nlinarith [mul_le_mul_of_nonpos_right hr.1.le hx]

lemma tilt_deriv {X W : Ω → ℝ} (hx : Measurable X)
    (hi : ∀ t : ℝ, Integrable (fun ω => W ω * exp (t * X ω)) μ) (t : ℝ) :
    Integrable (fun ω => X ω * W ω * exp (t * X ω)) μ ∧
    HasDerivAt (fun r => ∫ ω, W ω * exp (r * X ω) ∂μ)
      (∫ ω, X ω * W ω * exp (t * X ω) ∂μ) t := by
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r ω => W ω * exp (r * X ω))
    (F' := fun r ω => X ω * W ω * exp (r * X ω))
    (by norm_num : (0:ℝ) < 1) (Eventually.of_forall fun r => (hi r).1) (hi t)
    ?_ (Eventually.of_forall fun ω r hr => dominate _ _ _ _ hr)
    ((hi (t+2)).norm.add (hi (t-2)).norm) (Eventually.of_forall fun ω r _ => ?_)
  · simp only [mul_assoc]
    exact hx.aestronglyMeasurable.mul (hi t).1
  · convert (((hasDerivAt_id' r).mul_const (X ω)).exp.const_mul (W ω)) using 1
    ring

lemma tilt_he {X W : Ω → ℝ} (hx : Measurable X)
    (hi : ∀ t : ℝ, Integrable (fun ω => W ω * exp (t * X ω)) μ)
    (g : ℕ → ℝ → ℝ) (hg : ∀ n t, HasDerivAt (g n) (g (n+1) t) t)
    (h0 : ∀ t, (∫ ω, W ω * exp (t * X ω) ∂μ) = g 0 t * exp (t^2/2))
    (n : ℕ) :
    Integrable (fun ω => he n (X ω) * W ω) μ ∧
    (∫ ω, he n (X ω) * W ω ∂μ) = g n 0 := by
  induction n using Nat.strong_induction_on generalizing W g with
  | h n ih =>
    cases n with
    | zero =>
      simpa [he] using And.intro (hi 0) (h0 0)
    | succ n =>
      let G := fun (k : ℕ) (t : ℝ) => g (k+1) t + t * g k t + k * g (k-1) t
      have hd (k : ℕ) (t : ℝ) : HasDerivAt (G k) (G (k+1) t) t := by
        convert (((hg (k+1) t).add ((hasDerivAt_id' t).mul (hg k t))).add
          ((hg (k-1) t).const_mul (k:ℝ))) using 1
        cases k <;> simp [G] <;> ring
      have h1 (t : ℝ) : (∫ ω, X ω * W ω * exp (t * X ω) ∂μ) = G 0 t * exp (t^2/2) := by
        have hb := (tilt_deriv hx hi t).2
        rw [show (fun u => ∫ ω, W ω * exp (u * X ω) ∂μ) =
          (fun u => g 0 u * exp (u^2/2)) from funext h0] at hb
        refine (hb.unique ((hg 0 t).mul (((hasDerivAt_id' t).pow 2).div_const 2).exp)).trans ?_
        norm_num [G]
        ring
      obtain ⟨ha,hb⟩ := ih n (Nat.lt_succ_self _) (W := fun ω => X ω * W ω)
        (fun t => (tilt_deriv hx hi t).1) G hd h1
      cases n with
      | zero => simpa [he,G] using And.intro ha hb
      | succ n =>
        obtain ⟨hc,heq⟩ := ih n (by omega) hi g hg h0
        have e : (fun ω => he (n+2) (X ω) * W ω) =
            fun ω => he (n+1) (X ω) * (X ω * W ω) -
              (n+1 : ℝ) * (he n (X ω) * W ω) := by
          funext ω
          rw [he]
          ring
        rw [e]
        refine ⟨ha.sub (hc.const_mul _), ?_⟩
        rw [integral_sub ha (hc.const_mul _), integral_const_mul, hb, heq]
        simp [G]

lemma pair_he {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y) (ρ : ℝ)
    (h : ∀ s t : ℝ, (∫ ω, exp (s * X ω + t * Y ω) ∂μ) =
        exp (s^2/2 + s*(ρ*t) + t^2/2)) (m n : ℕ) :
    (∫ ω, he m (X ω) * he n (Y ω) ∂μ) =
      if m = n then (m.factorial : ℝ) * ρ^m else 0 := by
  have h1 (t : ℝ) : Integrable (fun ω => he m (X ω) * exp (t * Y ω)) μ ∧
      (∫ ω, he m (X ω) * exp (t * Y ω) ∂μ) = (ρ*t)^m * exp (t^2/2) := by
    let g := fun (k : ℕ) (s : ℝ) => (ρ*t)^k * exp (s*(ρ*t) + t^2/2)
    have hg (k : ℕ) (s : ℝ) : HasDerivAt (g k) (g (k+1) s) s := by
      convert ((((hasDerivAt_id' s).mul_const (ρ*t)).add_const (t^2/2)).exp.const_mul
        ((ρ*t)^k)) using 1
      simp only [g, pow_succ]
      ring
    have h0 (s : ℝ) : (∫ ω, exp (t * Y ω) * exp (s * X ω) ∂μ) = g 0 s * exp (s^2/2) := by
      simp only [g, pow_zero, one_mul, ← exp_add]
      simp_rw [add_comm (t * Y _) (s * X _)]
      rw [h]
      congr 1
      ring
    have hi (s : ℝ) : Integrable (fun ω => exp (t * Y ω) * exp (s * X ω)) μ := by
      by_contra hn
      have hh := h0 s
      rw [integral_undef hn] at hh
      exact (ne_of_lt (by simp [g]; positivity : 0 < g 0 s * exp (s^2/2))) hh
    simpa [g] using tilt_he hx hi g hg h0 m
  let G := fun (k : ℕ) (t : ℝ) => ρ^m * (m.descFactorial k : ℝ) * t^(m-k)
  have hG (k : ℕ) (t : ℝ) : HasDerivAt (G k) (G (k+1) t) t := by
    convert (((hasDerivAt_id' t).pow (m-k)).const_mul (ρ^m * (m.descFactorial k : ℝ))) using 1
    simp only [G, Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_sub]
    ring
  have h0 (t : ℝ) : (∫ ω, he m (X ω) * exp (t * Y ω) ∂μ) = G 0 t * exp (t^2/2) := by
    simp [G, (h1 t).2, mul_pow]
  have heq := (tilt_he hy (W := fun ω => he m (X ω)) (fun t => (h1 t).1) G hG h0 n).2
  simp_rw [mul_comm (he m _) (he n _)]
  rw [heq]
  rcases lt_trichotomy m n with hlt|rfl|hgt
  · simp [G, Nat.descFactorial_of_lt hlt, hlt.ne]
  · simp [G, Nat.descFactorial_self, mul_comm]
  · simp [G, zero_pow (Nat.sub_pos_of_lt hgt).ne', hgt.ne']
end Ia5

#print axioms Ia5.he
#print axioms Ia5.he_cont
#print axioms Ia5.dominate
#print axioms Ia5.tilt_deriv
#print axioms Ia5.tilt_he
#print axioms Ia5.pair_he
