import Block147
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

namespace JNext
noncomputable section
open Matrix Real Paper2Tilt91
theorem angles (a b c : ℝ) (ha : 0 < a) :
    let t := √(a^2+(b-c)^2)
    let x := arctan ((b-c)/a)/2
    a ≤ t ∧ t*(cos x)^2 = (a+t)/2 ∧ t*(sin x)^2 = (t-a)/2 ∧
      t*sin x*cos x = (b-c)/2 := by
  intro t x
  have ht : a ≤ t := by
    apply (Real.le_sqrt (by linarith : 0 ≤ a) (by positivity)).mpr
    linarith only [sq_nonneg (b-c)]
  have hp : 0 < t := ha.trans_le ht
  have he : √(1+((b-c)/a)^2) = t/a := by
    rw [← Real.sqrt_sq (show 0 ≤ t/a by positivity)]
    apply congrArg Real.sqrt
    rw [div_pow,div_pow,show t^2 = a^2+(b-c)^2 from Real.sq_sqrt (by positivity)]
    field_simp
  have hd : 2*x = arctan ((b-c)/a) := by unfold x; ring
  have hc : t * (2*cos x ^ 2-1) = a := by
    rw [← cos_two_mul,hd,cos_arctan,he]
    field_simp
  have hs : t * (2*sin x*cos x) = b-c := by
    rw [← sin_two_mul,hd,sin_arctan,he]
    field_simp
  exact ⟨ht,by linarith only [hc],by linarith only [hc,congrArg (t * ·) (sin_sq_add_cos_sq x)],
    by linarith only [hs]⟩

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

omit [Fintype m] [DecidableEq m] in
theorem blockRotate (X Y : Matrix n m ℝ) (u v : ℝ) (hh : u^2+v^2=1) :
    let U := u • X + v • Y
    let V := u • Y - v • X
    Uᵀ*U+Vᵀ*V = Xᵀ*X+Yᵀ*Y ∧ Uᵀ*V-(Uᵀ*V)ᵀ = Xᵀ*Y-Yᵀ*X ∧
    (V = 0 ↔ ∃ Z, X = u • Z ∧ Y = v • Z) := by
  intro U V
  refine ⟨?_,?_,?_⟩
  · ext i j
    simp only [U,V,transpose_add,transpose_sub,transpose_smul,Matrix.add_mul,
      Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      add_apply,sub_apply,smul_apply,smul_eq_mul]
    linear_combination ((Xᵀ*X) i j+(Yᵀ*Y) i j)*hh
  · rw [transpose_mul,transpose_transpose]
    ext i j
    simp only [U,V,transpose_add,transpose_sub,transpose_smul,Matrix.add_mul,
      Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      add_apply,sub_apply,smul_apply,smul_eq_mul]
    linear_combination ((Xᵀ*Y) i j-(Yᵀ*X) i j)*hh
  · constructor
    · intro h
      refine ⟨U,?_,?_⟩
      · ext i j
        have e := congrArg (fun A : Matrix n m ℝ => A i j) h
        simp only [V,sub_apply,smul_apply,smul_eq_mul,zero_apply] at e
        simp only [U,add_apply,smul_apply,smul_eq_mul]
        linear_combination -X i j * hh - v * e
      · ext i j
        have e := congrArg (fun A : Matrix n m ℝ => A i j) h
        simp only [V,sub_apply,smul_apply,smul_eq_mul,zero_apply] at e
        simp only [U,add_apply,smul_apply,smul_eq_mul]
        linear_combination -Y i j * hh + u * e
    · rintro ⟨Z,hx,hy⟩
      unfold V
      rw [hx,hy,smul_comm,sub_self]

theorem rawCompression (X Y : Matrix n m ℝ) (h : Xᵀ*X+Yᵀ*Y=1) (a b c : ℝ) (ha : 0<a) :
    let t := √(a^2+(b-c)^2)
    let l := (a+t)/2
    let k := (b+c)/2
    let x := arctan ((b-c)/a)/2
    let u := cos x
    let v := sin x
    let V := u • Y - v • X
    let D := Vᵀ*V
    let w := (D*D).trace
    let J := energy (a • (Xᵀ*X)+b • (Xᵀ*Y)-c • (Yᵀ*X))
    (2*l*t-4*k^2)*(D.trace-w)+(a*t-2*k^2)*w ≤ (Fintype.card m:ℝ)*l^2-J ∧
    (2*k^2<a*t → ((Fintype.card m:ℝ)*l^2 ≤ J ↔ ∃ Z, X=u • Z ∧ Y=v • Z)) := by
  intro t l k x u v V D w J
  have hh : u^2+v^2=1 := by rw [add_comm];exact sin_sq_add_cos_sq x
  obtain ⟨ht,hc,hs,hx⟩ := angles a b c ha
  obtain ⟨hr,hn,hv⟩ := blockRotate X Y u v hh
  let U := u • X + v • Y
  have hr' : Uᵀ*U+Vᵀ*V=1 := hr.trans h
  have hl : 2*l=a+t := by unfold l;ring
  have he : a • (Xᵀ*X)+b • (Xᵀ*Y)-c • (Yᵀ*X) =
      l • (1 : Matrix m m ℝ) - t • D + k • (Uᵀ*V-(Uᵀ*V)ᵀ) := by
    rw [← h,show Uᵀ*V-(Uᵀ*V)ᵀ = _ from hn]
    change t*u^2=l at hc
    change t*v^2=(t-a)/2 at hs
    change t*v*u=(b-c)/2 at hx
    ext i j
    simp only [D,V,transpose_sub,transpose_smul,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,
      Matrix.mul_smul,add_apply,sub_apply,smul_apply,smul_eq_mul]
    unfold l k
    unfold l at hc
    linear_combination (Xᵀ*X) i j * hs + (Yᵀ*Y) i j * hc -
      ((Xᵀ*Y) i j + (Yᵀ*X) i j)*hx
  unfold J
  rw [he]
  refine ⟨(B147.compression U V hr' l t k a hl).2.2.2,?_⟩
  intro hk
  exact (B147.onlyPositive U V hr' l t k a hl (ha.trans_le ht)
    (by unfold l; linarith only [ht]) hk).trans hv

end
end JNext
#print axioms JNext.angles
#print axioms JNext.blockRotate
#print axioms JNext.rawCompression
