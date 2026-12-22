import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
noncomputable section
namespace DirectionI
open Real Set
variable {a b c t u x y : ℝ}

def cut (a b c : ℝ) := arctan ((b-c)/a) / 2
def q (a b c x y : ℝ) := (a*cos x-c*sin x)*cos y + b*cos x*sin y
def j (a b c x : ℝ) := (a*(cos x)^2+(b-c)*sin x*cos x)^2
def f (a b c x : ℝ) := ((a*cos x-c*sin x)^2+b^2*(cos x)^2)/2
def rev (a b c x : ℝ) := ((a*cos x+b*sin x)^2+c^2*(cos x)^2)/2

theorem cutFacts (ha : 0 < a) (hbc : c < b) :
    0 < cut a b c ∧ cut a b c < π / 4 := by
  unfold cut
  exact ⟨half_pos (arctan_pos.mpr (div_pos (sub_pos.mpr hbc) ha)),
    by linarith [arctan_lt_pi_div_two ((b-c)/a)]⟩

theorem sector (ha : 0 < a) (hx : 0 ≤ x) (hx' : x < 2*cut a b c) :
    0 < cos x ∧ 0 ≤ sin x ∧ a*sin x < (b-c)*cos x := by
  have h : x < arctan ((b-c)/a) := by unfold cut at hx'; linarith
  have hu := h.trans (arctan_lt_pi_div_two _)
  have hp := cos_pos_of_mem_Ioo (show x ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos],hu⟩)
  have ht := tan_lt_tan_of_nonneg_of_lt_pi_div_two hx (arctan_lt_pi_div_two _) h
  rw [tan_arctan,tan_eq_sin_div_cos,div_lt_div_iff₀ hp ha] at ht
  exact ⟨hp, sin_nonneg_of_nonneg_of_le_pi hx (by linarith [pi_pos]),by linarith⟩

theorem angle (ha : 0 < a) (hbc : c < b) (hx : x ∈ Icc 0 (cut a b c)) :
    0 < cos x ∧ 0 ≤ sin x ∧ sin x < cos x ∧ a*sin x < (b-c)*cos x := by
  obtain ⟨hl,hr⟩ := cutFacts ha hbc
  obtain ⟨h1,h2,h3⟩ := sector ha hx.1 (show x < 2*cut a b c by linarith [hx.2])
  have h := tan_lt_tan_of_nonneg_of_lt_pi_div_two hx.1 (by linarith [pi_pos] : π/4 < π/2)
    (hx.2.trans_lt hr)
  rw [tan_pi_div_four,tan_eq_sin_div_cos,div_lt_one h1] at h
  exact ⟨h1,h2,h,h3⟩

theorem sumDiff (u t : ℝ) :
    (cos u)^2 - (cos t)^2 = -sin (u-t)*sin (u+t) ∧
    sin u*cos u - sin t*cos t = sin (u-t)*cos (u+t) ∧
    (sin u)^2 - (sin t)^2 = sin (u-t)*sin (u+t) := by
  rw [sin_sub,sin_add,cos_add]
  have hu := sin_sq_add_cos_sq u
  have ht := sin_sq_add_cos_sq t
  constructor
  · linear_combination (cos t)^2 * hu - (cos u)^2 * ht
  constructor
  · linear_combination sin t*cos t * hu - sin u*cos u * ht
  · linear_combination (sin t)^2 * hu - (sin u)^2 * ht

theorem path (ha : 0 < a) (hbc : c < b) (hc : 0 < c)
    (ht : 0 ≤ t) (htu : t < u) (hu : u ≤ cut a b c) :
    j a b c t < j a b c u ∧ f a b c u < f a b c t ∧ rev a b c t < rev a b c u := by
  have hb := hc.trans hbc
  have hδ := sub_pos.mpr hbc
  have hπ := (cutFacts ha hbc).2
  have hsin := sin_pos_of_pos_of_lt_pi (sub_pos.mpr htu) (by linarith [pi_pos])
  obtain ⟨hc',hs',hh⟩ := sector ha (show 0 ≤ u+t by linarith)
    (show u+t < 2*cut a b c by linarith)
  obtain ⟨h1,h2,h3⟩ := sumDiff u t
  have h4 : 0 < b^2-c^2 := by nlinarith
  have ht' := angle ha hbc (show t ∈ Icc 0 (cut a b c) from ⟨ht,htu.le.trans hu⟩)
  have hp : 0 < a * cos t ^ 2 + (b-c) * sin t * cos t :=
    add_pos_of_pos_of_nonneg (mul_pos ha (sq_pos_of_pos ht'.1))
      (mul_nonneg (mul_nonneg hδ.le ht'.2.1) ht'.1.le)
  have hj : a*cos u^2+(b-c)*sin u*cos u - (a*cos t^2+(b-c)*sin t*cos t) =
      sin (u-t)*((b-c)*cos (u+t)-a*sin (u+t)) := by
    linear_combination a*h1 + (b-c)*h2
  have hf : 2*(f a b c t-f a b c u) = sin (u-t) *
      ((a^2+(b^2-c^2))*sin (u+t)+2*a*c*cos (u+t)) := by
    unfold f
    linear_combination -(a^2+b^2)*h1 + 2*a*c*h2 - c^2*h3
  have hr : 2*(rev a b c u-rev a b c t) = sin (u-t) *
      ((b^2-c^2)*sin (u+t)+a*((b+c)*cos (u+t)+((b-c)*cos (u+t)-a*sin (u+t)))) := by
    unfold rev
    linear_combination (a^2+c^2)*h1 + 2*a*b*h2 + b^2*h3
  have hk := sub_pos.mpr hh
  have hj' := sub_pos.mp (hj.symm ▸ mul_pos hsin hk :
    0 < a*cos u^2+(b-c)*sin u*cos u - (a*cos t^2+(b-c)*sin t*cos t))
  refine ⟨pow_lt_pow_left₀ hj' hp.le (by decide),?_,?_⟩
  · suffices 0 < 2*(f a b c t-f a b c u) by linarith
    rw [hf]
    exact mul_pos hsin (add_pos_of_nonneg_of_pos (mul_nonneg
      (add_nonneg (sq_nonneg a) h4.le) hs') (by positivity))
  · suffices 0 < 2*(rev a b c u-rev a b c t) by linarith
    rw [hr]
    exact mul_pos hsin (add_pos_of_nonneg_of_pos (mul_nonneg h4.le hs')
      (mul_pos ha (add_pos (by positivity) hk)))

theorem diagonal (a b c t : ℝ) : q a b c t t ^ 2 = j a b c t := by
  unfold j q
  congr 1
  ring

theorem partials (ha : 0 < a) (hbc : c < b) (hc : 0 < c) (hac : c ≤ a)
    (hx : x ∈ Icc 0 (cut a b c)) (hy : y ∈ Icc 0 (cut a b c)) :
    0 < q a b c x y ∧ deriv (fun s => q a b c s y) x < 0 ∧
      0 < deriv (q a b c x) y := by
  obtain ⟨h1,h2,h3,_⟩ := angle ha hbc hx
  obtain ⟨k1,k2,_,k4⟩ := angle ha hbc hy
  have hb := hc.trans hbc
  have h : 0 < a*cos x - c*sin x := by
    exact sub_pos.mpr ((mul_le_mul_of_nonneg_right hac h2).trans_lt
      (mul_lt_mul_of_pos_left h3 ha))
  have dh := ((((hasDerivAt_cos x).const_mul a).sub ((hasDerivAt_sin x).const_mul c)).mul_const
    (cos y)).add (((hasDerivAt_cos x).const_mul b).mul_const (sin y))
  have dk := ((hasDerivAt_cos y).const_mul (a*cos x-c*sin x)).add
    ((hasDerivAt_sin y).const_mul (b*cos x))
  refine ⟨add_pos_of_pos_of_nonneg (mul_pos h k1) (by positivity),?_,?_⟩
  · unfold q
    refine dh.deriv.trans_lt ?_
    have hs : a * (-sin x) - c * cos x < 0 := by
      nlinarith only [mul_nonneg ha.le h2,mul_pos hc h1]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos hs k1)
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hb.le (neg_nonpos.mpr h2)) k2)
  · unfold q
    refine lt_of_lt_of_eq ?_ dk.deriv.symm
    have hi : 0 < b*cos y-a*sin y := by nlinarith only [k4,mul_pos hc k1]
    linarith only [mul_pos h1 hi,mul_nonneg (mul_nonneg hc.le h2) k2]

theorem columns (ha : 0 < a) (hbc : c < b) (hc : 0 < c) (hac : c ≤ a)
    (ht : 0 ≤ t) (htu : t < u) (hu : u ≤ cut a b c) (hy : y ∈ Icc 0 (cut a b c)) :
    q a b c u y ^ 2 < q a b c t y ^ 2 ∧ q a b c y t ^ 2 < q a b c y u ^ 2 := by
  have hm : StrictAntiOn (fun s => q a b c s y) (Icc 0 (cut a b c)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) (by unfold q; fun_prop)
      (fun _ hx => (partials ha hbc hc hac (interior_subset hx) hy).2.1)
  have hn : StrictMonoOn (q a b c y) (Icc 0 (cut a b c)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold q; fun_prop)
      (fun _ hx => (partials ha hbc hc hac hy (interior_subset hx)).2.2)
  have ht' : t ∈ Icc 0 (cut a b c) := ⟨ht,htu.le.trans hu⟩
  have hu' : u ∈ Icc 0 (cut a b c) := ⟨ht.trans htu.le,hu⟩
  exact ⟨pow_lt_pow_left₀ (hm ht' hu' htu) (partials ha hbc hc hac hu' hy).1.le (by decide),
    pow_lt_pow_left₀ (hn ht' hu' htu) (partials ha hbc hc hac hy ht').1.le (by decide)⟩

end DirectionI
#print axioms DirectionI.columns
#print axioms DirectionI.path
