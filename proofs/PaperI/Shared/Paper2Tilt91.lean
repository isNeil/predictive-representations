import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace Paper2Tilt91
noncomputable section
open Matrix Finset
variable {d : Type*} [Fintype d]

def energy (X : Matrix d d ℝ) : ℝ := ∑ i, ∑ j, X i j ^ 2

theorem energy_nonneg (X : Matrix d d ℝ) : 0 ≤ energy X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem energy_trace (X : Matrix d d ℝ) : energy X = (X * Xᵀ).trace := by
  simp only [energy,trace,diag_apply,mul_apply,transpose_apply,sq]

theorem energy_split (S K : Matrix d d ℝ) (hs : Sᵀ = S) (hk : Kᵀ = -K) :
    energy (S+K) = energy S + energy K := by
  have cross : ∑ i, ∑ j, S i j * K i j = 0 := by
    have h : ∑ i, ∑ j, S i j * K i j = -(∑ i, ∑ j, S i j * K i j) := by
      conv_lhs => rw [sum_comm]
      simp only [← sum_neg_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      change Sᵀ i j * Kᵀ i j = _
      rw [hs,hk,neg_apply,mul_neg]
    linarith
  have point (a b : ℝ) : (a+b)^2 = a^2+b^2+2*(a*b) := by ring
  simp only [energy,add_apply,point,sum_add_distrib,← mul_sum,cross,mul_zero,add_zero]

theorem compressed_split (P S K : Matrix d d ℝ) (hp : Pᵀ = P)
    (hs : Sᵀ = S) (hk : Kᵀ = -K) :
    energy (P*(S+K)*P) = energy (P*S*P) + energy (P*K*P) := by
  rw [Matrix.mul_add, Matrix.add_mul]
  apply energy_split
  · rw [transpose_mul,transpose_mul,hp,hs,Matrix.mul_assoc]
  · rw [transpose_mul,transpose_mul,hp,hk,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]

theorem skew_scalar_zero (K : Matrix d d ℝ) (hk : Kᵀ = -K) (x : d → ℝ) :
    ∑ i, ∑ j, x i * K i j * x j = 0 := by
  have h : ∑ i, ∑ j, x i * K i j * x j = -(∑ i, ∑ j, x i * K i j * x j) := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    change x j * Kᵀ i j * x i = _
    rw [hk,neg_apply]
    ring
  linarith

theorem rank_one_blind (S K : Matrix d d ℝ) (hk : Kᵀ = -K) (x : d → ℝ) :
    ∑ i, ∑ j, x i * (S+K) i j * x j = ∑ i, ∑ j, x i * S i j * x j := by
  simp only [add_apply,mul_add,add_mul,sum_add_distrib,skew_scalar_zero K hk,add_zero]

theorem project_loss (X P : Matrix d d ℝ) (hp : Pᵀ = P) (hi : P * P = P) :
    energy X = energy (X*P) + energy (X-X*P) := by
  have h : X * P * (P * Xᵀ) = X * P * Xᵀ := by rw [← Matrix.mul_assoc,Matrix.mul_assoc X P P,hi]
  have h2 : X * (P * Xᵀ) = X * P * Xᵀ := (Matrix.mul_assoc _ _ _).symm
  simp only [energy_trace,transpose_sub,transpose_mul,hp,Matrix.sub_mul,Matrix.mul_sub,h,h2,trace_sub]
  ring

theorem projected_le (X P : Matrix d d ℝ) (hp : Pᵀ = P) (hi : P * P = P) :
    energy (X*P) ≤ energy X := by
  linarith [project_loss X P hp hi,energy_nonneg (X-X*P)]

theorem projection_certificate (P Q S K : Matrix d d ℝ)
    (hp : Pᵀ = P) (hi : P*P = P) (hq : Qᵀ = Q)
    (hs : Sᵀ = S) (hk : Kᵀ = -K) (keep : Q*S*Q = Q*S)
    (opt : energy (Q*(S+K)*Q) ≤ energy (P*(S+K)*P)) :
    energy (Q*S) - energy (P*S) ≤ energy (P*K*P) - energy (Q*K*Q) := by
  rw [compressed_split Q S K hq hs hk,compressed_split P S K hp hs hk,keep] at opt
  linarith [projected_le (P*S) P hp hi]

theorem displacement {g r b x y : ℝ} (hg : 0 < g) (hr : 0 ≤ r)
    (gap : g*r^2/2 ≤ x) (upper : x ≤ y) (lip : y ≤ b*r) (hb : 0 ≤ b) :
    r ≤ 2*b/g := by
  apply (le_div_iff₀ hg).mpr
  rcases hr.eq_or_lt with h|h
  · rw [← h,zero_mul]
    linarith
  · apply le_of_mul_le_mul_right _ h
    nlinarith

section Scalar
def risk (a v ρ : ℝ) : ℝ := (1-ρ)^2*a^2 + ρ^2*v

theorem shrink_price (a v ρ : ℝ) :
    risk a v ρ - risk a v 1 = (1-ρ)*((1-ρ)*a^2-(1+ρ)*v) := by
  unfold risk
  ring

theorem tied_sign (a v : ℝ) : risk a v 0 < risk a v 1 ↔ a^2 < v := by
  simp [risk]

theorem stop_penalty {a v ρ : ℝ} (hv : 0 < v) (hρ : 1 < ρ) :
    risk a v 1 < risk a v ρ := by
  have h : 0 < (ρ-1)*(ρ+1)*v :=
    mul_pos (mul_pos (by linarith) (by linarith)) hv
  unfold risk
  nlinarith [sq_nonneg ((1-ρ)*a)]

theorem shrink_square (a v ρ : ℝ) :
    (a^2+v)*risk a v ρ = a^2*v + ((a^2+v)*ρ-a^2)^2 := by
  unfold risk
  ring

theorem best_shrink (a v ρ : ℝ) (hv : 0 < v) :
    risk a v (a^2/(a^2+v)) ≤ risk a v ρ := by
  have hp : 0 < a^2+v := by linarith [sq_nonneg a]
  apply le_of_mul_le_mul_left _ hp
  rw [shrink_square,shrink_square,mul_div_cancel₀ _ hp.ne',sub_self]
  nlinarith [sq_nonneg ((a^2+v)*ρ-a^2)]

theorem first_order (s r b c : ℝ) (hm : s-r ≠ 0) (hp : s+r ≠ 0) :
    (s*b+r*c)/(s^2-r^2) = ((b+c)/2)/(s-r) + ((b-c)/2)/(s+r) := by
  rw [sq_sub_sq]
  field_simp
  ring

theorem response (s r w u b x : ℝ) (h : 0 < s-r) (hs : 0 < s)
    (hr : 0 ≤ r) (hw : 0 ≤ w)
    (stat : (s^2-r^2)*(x-u-b) + w*2*s*(s-r)*(x-u) = 0) :
    x = u + (s+r)/(s+r+2*w*s)*b := by
  have h1 : 0 < s+r+2*w*s := by nlinarith
  rw [div_mul_eq_mul_div,← sub_eq_iff_eq_add',eq_div_iff h1.ne']
  apply mul_left_cancel₀ h.ne'
  linarith

end Scalar


section Dynamics

def initial (η t : ℝ) := 1-η+η*t
def coeff (η β t : ℝ) := 1-η+β+(1-β)*η*t
def det (η β : ℝ) := (1-η)*β

theorem ema_recurrence (x y : ℕ → ℝ) (η β t : ℝ)
    (stu : ∀ n, x (n+1) = (1-η)*x n + η*t*y n)
    (tea : ∀ n, y (n+1) = β*y n + (1-β)*x (n+1)) (n : ℕ) :
    x (n+2) = coeff η β t*x (n+1) - det η β*x n := by
  rw [stu (n+1),tea n,stu n]
  unfold coeff det
  ring

theorem copied_solution (x y : ℕ → ℝ) (η β t p q c : ℝ)
    (stu : ∀ n, x (n+1) = (1-η)*x n + η*t*y n)
    (tea : ∀ n, y (n+1) = β*y n + (1-β)*x (n+1))
    (copy : y 0 = x 0)
    (hi : p^2 = coeff η β t*p - det η β) (lo : q^2 = coeff η β t*q - det η β)
    (first : initial η t = c*p+(1-c)*q) (n : ℕ) :
    x n = x 0 * (c*p^n+(1-c)*q^n) := by
  have step (j : ℕ) :
      c*p^(j+2)+(1-c)*q^(j+2) = coeff η β t*(c*p^(j+1)+(1-c)*q^(j+1)) -
        det η β*(c*p^j+(1-c)*q^j) := by
    rw [pow_add,pow_add,hi,lo,pow_succ,pow_succ]
    ring
  have h : ∀ j : ℕ, x j = x 0*(c*p^j+(1-c)*q^j) ∧
      x (j+1) = x 0*(c*p^(j+1)+(1-c)*q^(j+1)) := by
    intro j
    induction j with
    | zero =>
      constructor
      · simp only [pow_zero]
        ring
      · rw [stu 0,copy,pow_one,pow_one,← first]
        unfold initial
        ring
    | succ j ih =>
      refine ⟨ih.2,?_⟩
      rw [ema_recurrence x y η β t stu tea j, ih.1, ih.2, step j]
      ring
  exact (h n).1

theorem root_bracket (η β t : ℝ) :
    initial η t ^ 2 - coeff η β t * initial η t + det η β =
      -(β*η^2*t*(1-t)) := by
  unfold initial coeff det
  ring

theorem tilt_stop {s r : ℝ} (hr : 0 < r) (h : r < s) :
    1 < (s+r)/(s-r) := by
  rw [lt_div_iff₀ (sub_pos.mpr h)]
  linarith

theorem tilt_risk {s r v : ℝ} (a : ℝ) (hr : 0 < r) (h : r < s) (hv : 0 < v) :
    risk a v 1 < risk a v ((s+r)/(s-r)) :=
  stop_penalty hv (tilt_stop hr h)

theorem teacher_response {s r : ℝ} (b c : ℝ) (hr : 0 < r) (h : r < s) :
    b/(s-r) = ((b+c)/2)/(s-r) + ((s+r)/(s-r))*(((b-c)/2)/(s+r)) := by
  have hm : s-r ≠ 0 := by linarith
  have hp : s+r ≠ 0 := by linarith
  field_simp
  ring

end Dynamics

section Moments
variable {ι : Type*} [Fintype ι]

theorem quadratic_average (w x y : ι → ℝ) (a b : ℝ)
    (w1 : ∑ i, w i = 1) (xm : ∑ i, w i * x i = 0)
    (ym : ∑ i, w i * y i = 0) (xy : ∑ i, w i * (x i*y i) = 0) :
    (∑ i, w i*(x i + a*y i + b)^2) =
    (∑ i, w i*x i^2) + a^2*(∑ i, w i*y i^2) + b^2 := by
  have point (i : ι) : w i*(x i + a*y i + b)^2 =
      w i*x i^2 + a^2*(w i*y i^2) + b^2*w i +
      (2*a)*(w i*(x i*y i)) + (2*b)*(w i*x i) + (2*a*b)*(w i*y i) := by ring
  simp only [point,sum_add_distrib,← mul_sum,w1,xm,ym,xy,mul_one,mul_zero,add_zero]

theorem pos_part_improves {a z u : ℝ} (ha : a ≤ 0) (hz : 0 ≤ z) (hu : 0 ≤ u) :
    0 ≤ a^2*z-2*a*u := by
  have h1 := mul_nonneg (sq_nonneg a) hz
  have h2 := mul_nonpos_of_nonpos_of_nonneg ha hu
  linarith

theorem stein_gain (q v : ℝ) :
    ((q-2)*v)^2 - 2*v*((q-2)*v)*(q-2) = -((q-2)*v)^2 := by ring

end Moments

section Reverse

def direct (s r t x y : ℝ) : ℝ := (s*x+t*y)^2 + (r*y-t*x)^2
def upper (s r t d : ℝ) : ℝ := (s^2+r^2+2*t^2+(s-r)*d)/2

theorem bidirectional_response {s r : ℝ} (hr : 0 < r) (h : r < s) (ρ u b : ℝ) :
    (u+(ρ*(s-r)/(s+r))*b)/(s-r) = u/(s-r) + ρ*b/(s+r) := by
  have hm : s-r ≠ 0 := by linarith
  have hp : s+r ≠ 0 := by linarith
  field_simp

theorem corrected_rayleigh (s r t d x y : ℝ) (disc : d^2 = (s+r)^2+4*t^2) :
    2*(d+s+r)*(upper s r t d * (x^2+y^2) - direct s r t x y) =
      (s-r)*(2*t*x-(d+s+r)*y)^2 := by
  unfold upper direct
  linear_combination (s-r)*x^2 * disc

theorem corrected_max {s r t d : ℝ} (hr : 0 < r) (h : r < s) (hd : 0 < d)
    (disc : d^2 = (s+r)^2+4*t^2) (x y : ℝ) :
    direct s r t x y ≤ upper s r t d * (x^2+y^2) := by
  have hpos : 0 < 2*(d+s+r) := by linarith
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hpos
  rw [corrected_rayleigh s r t d x y disc]
  exact mul_nonneg (sub_pos.mpr h).le (sq_nonneg _)

theorem corrected_unique {s r t d : ℝ} (hr : 0 < r) (h : r < s) (hd : 0 < d)
    (disc : d^2 = (s+r)^2+4*t^2) (x y : ℝ) :
    direct s r t x y = upper s r t d * (x^2+y^2) ↔ 2*t*x = (d+s+r)*y := by
  have hpos : 2*(d+s+r) ≠ 0 := by linarith
  have hm : s-r ≠ 0 := by linarith
  have hz := corrected_rayleigh s r t d x y disc
  rw [eq_comm,← sub_eq_zero, ← mul_eq_zero_iff_left hpos, hz,
    mul_eq_zero_iff_left hm,sq_eq_zero_iff,sub_eq_zero]

theorem corrected_eigen (s r t d : ℝ) (disc : d^2 = (s+r)^2+4*t^2) :
    (2*d*s*(d+s+r)-2*(s-r)*t*(2*t) = (s+r)*(d+s-r)*(d+s+r)) ∧
    (2*(s-r)*t*(d+s+r)+2*d*r*(2*t) = (s+r)*(d+s-r)*(2*t)) := by
  constructor
  · linear_combination (s-r) * disc
  · ring

theorem corrected_roots (s r t d : ℝ) (disc : d^2 = (s+r)^2+4*t^2) (z : ℝ) :
    (2*d*s-z)*(2*d*r-z)+4*(s-r)^2*t^2 =
    (z-(s+r)*(d+s-r))*(z-(s+r)*(d-s+r)) := by
  linear_combination -(s-r)^2 * disc

theorem corrected_order {s r : ℝ} (d : ℝ) (hr : 0 < r) (h : r < s) :
    (s+r)*(d-s+r) < (s+r)*(d+s-r) := by
  exact mul_lt_mul_of_pos_left (by linarith) (by linarith)

theorem sample_determinant (s r t : ℝ) :
    (1-(s^2+t^2))*(1-(r^2+t^2)) - ((s-r)*t)^2 =
    (1-s^2)*(1-r^2)-2*(1-s*r)*t^2+t^4 := by ring

end Reverse

section Group
variable {ι : Type*} [Fintype ι]

theorem group_erase [DecidableEq ι] (x y : ι → ℝ) :
    ∑ i, ∑ j ∈ univ.erase i, x i*y j =
      (∑ i, x i)*(∑ j, y j) - ∑ i, x i*y i := by
  rw [sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ i))

theorem group_scatter (x y : ι → ℝ) (m z : ℝ)
    (hx : ∑ i, x i = (Fintype.card ι : ℝ)*m)
    (hy : ∑ i, y i = (Fintype.card ι : ℝ)*z) :
    (∑ i, x i)*(∑ i, y i) - ∑ i, x i*y i =
      (Fintype.card ι : ℝ)*((Fintype.card ι : ℝ)-1)*m*z -
      ∑ i, (x i-m)*(y i-z) := by
  have pt (i : ι) : (x i-m)*(y i-z) = x i*y i-x i*z-m*y i+m*z := by ring
  simp only [pt,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,hx,hy,
    sum_const,card_univ,nsmul_eq_mul]
  ring

theorem group_penalty (x : ι → ℝ) (m : ℝ)
    (hx : ∑ i, x i = (Fintype.card ι : ℝ)*m) :
    (∑ i, x i)^2 - ∑ i, (x i)^2 ≤
      (Fintype.card ι : ℝ)*((Fintype.card ι : ℝ)-1)*m^2 := by
  have h := group_scatter x x m m hx hx
  simp only [← sq] at h
  rw [h]
  have hpos : 0 ≤ ∑ i, (x i-m)^2 := sum_nonneg (fun i _ => sq_nonneg _)
  linarith

theorem group_independent (w x y : ι → ℝ) :
    (∑ i, ∑ j, w i*w j*(x i*y j)) = (∑ i, w i*x i)*(∑ j, w j*y j) := by
  have h (i j : ι) : w i*w j*(x i*y j) = w i*x i*(w j*y j) := by ring
  simp only [h,← mul_sum,← sum_mul]

theorem group_derivative (x y : ι → ℝ) :
    2 * ((∑ i, x i)*(∑ i, y i) - ∑ i, x i*y i) =
      ∑ i, 2 * ((∑ j, x j) - x i) * y i := by
  simp only [mul_assoc,sub_mul,← mul_sum,sum_sub_distrib]

theorem group_pair_bias (n m b c : ℝ) (hn : 1 < n) :
    (n*(m^2+b)+n*(n-1)*(m^2+c))/n^2 -
    n*(n-1)*(m^2+c)/(n*(n-1)) = (b-c)/n := by
  have hp : 0 < n := by linarith
  have hm : 0 < n-1 := by linarith
  field_simp
  ring

end Group

end
end Paper2Tilt91

#print axioms Paper2Tilt91.energy_nonneg
#print axioms Paper2Tilt91.energy_trace
#print axioms Paper2Tilt91.energy_split
#print axioms Paper2Tilt91.compressed_split
#print axioms Paper2Tilt91.skew_scalar_zero
#print axioms Paper2Tilt91.rank_one_blind
#print axioms Paper2Tilt91.project_loss
#print axioms Paper2Tilt91.projected_le
#print axioms Paper2Tilt91.projection_certificate
#print axioms Paper2Tilt91.displacement
#print axioms Paper2Tilt91.shrink_price
#print axioms Paper2Tilt91.tied_sign
#print axioms Paper2Tilt91.stop_penalty
#print axioms Paper2Tilt91.shrink_square
#print axioms Paper2Tilt91.best_shrink
#print axioms Paper2Tilt91.first_order
#print axioms Paper2Tilt91.response
#print axioms Paper2Tilt91.ema_recurrence
#print axioms Paper2Tilt91.copied_solution
#print axioms Paper2Tilt91.root_bracket
#print axioms Paper2Tilt91.tilt_stop
#print axioms Paper2Tilt91.tilt_risk
#print axioms Paper2Tilt91.teacher_response
#print axioms Paper2Tilt91.quadratic_average
#print axioms Paper2Tilt91.pos_part_improves
#print axioms Paper2Tilt91.stein_gain
#print axioms Paper2Tilt91.bidirectional_response
#print axioms Paper2Tilt91.corrected_rayleigh
#print axioms Paper2Tilt91.corrected_max
#print axioms Paper2Tilt91.corrected_unique
#print axioms Paper2Tilt91.corrected_eigen
#print axioms Paper2Tilt91.corrected_roots
#print axioms Paper2Tilt91.corrected_order
#print axioms Paper2Tilt91.sample_determinant
#print axioms Paper2Tilt91.group_erase
#print axioms Paper2Tilt91.group_scatter
#print axioms Paper2Tilt91.group_penalty
#print axioms Paper2Tilt91.group_independent
#print axioms Paper2Tilt91.group_derivative
#print axioms Paper2Tilt91.group_pair_bias

#print axioms Paper2Tilt91.energy

#print axioms Paper2Tilt91.risk

#print axioms Paper2Tilt91.initial

#print axioms Paper2Tilt91.coeff

#print axioms Paper2Tilt91.det

#print axioms Paper2Tilt91.direct

#print axioms Paper2Tilt91.upper
