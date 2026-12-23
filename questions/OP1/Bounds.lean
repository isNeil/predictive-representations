import questions.OP1.Algebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
open Matrix Open172
namespace OP1Proof
noncomputable section
variable {d : ℕ}
theorem n_eq (X : Mat d) : n X = sqF X := by
  simp only [n, sqF, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, pow_two]
  exact Finset.sum_comm

theorem nn (X : Mat d) : 0 ≤ n X := by
  rw [n_eq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem contract {H : Mat d} {h : ℝ}
    (hh : ∀ x : Vec d, (∑ i, (∑ j, H i j * x j)^2) ≤ h * ∑ i, (x i)^2)
    (Z : Mat d) : 0 ≤ loss h H Z := by
  unfold loss
  apply sub_nonneg.mpr
  rw [n_eq, n_eq]
  unfold sqF
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => Z i j ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hh (fun j => Z j i)

theorem polar (X Y : Mat d) (a b : ℝ) :
    n (a • X - b • Y) = a^2*n X+b^2*n Y-2*a*b*ip X Y := by
  have he : trace (Yᵀ*X) = trace (Xᵀ*Y) := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [n, ip, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, he]
  ring

theorem dual {H : Mat d} {h : ℝ} (hp : 0 < h)
    (hh : ∀ Z, 0 ≤ loss h H Z) (Z : Mat d) : 0 ≤ loss h Hᵀ Z := by
  have h1 := nn ((1:ℝ) • (H*(Hᵀ*Z)) - h • Z)
  rw [polar] at h1
  have e : ip (H*(Hᵀ*Z)) Z = n (Hᵀ*Z) := by
    unfold ip n
    rw [Matrix.transpose_mul H, Matrix.mul_assoc]
  rw [e] at h1
  have h2 := hh (Hᵀ*Z)
  unfold loss at h2 ⊢
  apply nonneg_of_mul_nonneg_left _ hp
  linarith only [h1,h2]

theorem finish (D k E dd ls j x y g z : ℝ)
    (hd : 0 < D) (hk : 0 < k) (hdk : k ≤ D) (h2 : 2*k^2 ≤ D^2)
    (hd0 : 0 ≤ dd) (hl : 0 ≤ ls) (hj : 0 ≤ j) (hx : 0 ≤ x)
    (de : 4*E = 2*dd+j+4*x+2*y-8*k*g)
    (ce : ls = dd+4*z-4*D*g)
    (sos : 0 ≤ D^2*y + (2*k)^2*x - 2*D*(2*k)*z) :
    0 ≤ E := by
  have he : 4*D^2*E = D^2*j + 2*D*(D-k)*dd + 2*D*k*ls +
      2*(D^2*y + (2*k)^2*x - 2*D*(2*k)*z) + 4*(D^2-2*k^2)*x := by
    linear_combination D^2 * de - 2*D*k * ce
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*D^2 by positivity)
  rw [he]
  have : 0 ≤ D - k := sub_nonneg.mpr hdk
  have : 0 ≤ D^2-2*k^2 := sub_nonneg.mpr h2
  positivity

theorem bound (l m k h : ℝ) (U V R A B : Mat d)
    (hu : Uᵀ*U = 1-Vᵀ*V-Rᵀ*R) (ha : Aᵀ = A) (hb : Bᵀ = -B)
    (hp : ∀ Z, 0 ≤ loss h (A+B) Z) (hm : ∀ Z, 0 ≤ loss h (A-B) Z)
    (hd : 0 < l-m) (hk : 0 < k) (hdk : k ≤ l-m) (h2 : 2*k^2 ≤ (l-m)^2) :
    0 ≤ l^2*trace (1 : Mat d) - n (cost l m k U V R A B) - (l^2-h)*n R -
    (l^2-m^2-2*k^2)*n V := by
  have hn : 0 ≤ other l m k U V R A B := by
    unfold other
    have hproj : 0 ≤ proj k U V R B := by
      unfold proj
      exact add_nonneg (add_nonneg (nn _) (nn _)) (nn _)
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h2)) (nn _))
      (mul_nonneg (by positivity) (nn _))) (by positivity))
      (mul_nonneg (by norm_num) (nn _))) (nn _)
  have he : 0 ≤ extra h U V R A B :=
    add_nonneg (add_nonneg (add_nonneg (hp _) (hm _)) (hp _)) (hm _)
  have hs : 0 ≤ slack h R A B := add_nonneg (hp _) (hm _)
  refine finish _ _ _ _ _ _ _ _ _ _ hd hk hdk h2 hs he hn (add_nonneg (nn _) (nn _))
    (decompose l m k h U V R A B hu ha hb) (correction l m h U V R A B hu ha hb) ?_
  have h1 := nn ((l-m) • (-(V*Rᵀ*B)) - (2*k) • left l U R A)
  have h3 := nn ((l-m) • (-(U*Rᵀ*B)) - (2*k) • left m V R A)
  rw [polar] at h1 h3
  have flip (X Y : Mat d) : ip X Y = ip Y X := by
    unfold ip
    conv_lhs => rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [flip (-(V*Rᵀ*B))] at h1
  rw [flip (-(U*Rᵀ*B))] at h3
  linarith only [h1,h3]

end
end OP1Proof
