import Coordinates6
noncomputable section
open Matrix Finset MeasureTheory Real
open scoped Matrix RealInnerProductSpace
namespace Ia6
variable {Ω D J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype D] [DecidableEq D] {ν : Measure (Bool × D → ℝ)} [IsProbabilityMeasure ν]
  {X Y : Ω → Bool × D → ℝ} {T : Matrix (Bool × D) (Bool × D) ℝ} {a b c s : ℝ}
  [Fintype J] [DecidableEq J]

def minusE (h : Ia5.standard ν) (u v : ℝ) (f : Lp ℝ 2 ν) :=
  ∑ i, (u * coeff h f (true,i) - v * coeff h f (false,i))^2

lemma negmix (h : Ia5.standard ν) (u v : ℝ) (x : J → Lp ℝ 2 ν)
    (O : Matrix J J ℝ) (ho : Oᵀ*O=1) :
    ∑ j, ‖mix x O j‖^2 * minusE h u v (unit (mix x O j)) = ∑ j, minusE h u v (x j) := by
  have e (f : Lp ℝ 2 ν) : ‖f‖^2 * minusE h u v (unit f) = minusE h u v f := by
    by_cases hz : f = 0
    · simp [hz,minusE,coeff]
    have hn : ‖f‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    unfold minusE
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [unit,coeff,real_inner_smul_right]
    field_simp
  simp_rw [e]
  unfold minusE
  rw [sum_comm,sum_comm (s := (univ : Finset J))]
  apply sum_congr rfl
  intro i _
  let z := fun j => u * coeff h (x j) (true,i) - v * coeff h (x j) (false,i)
  have E (j : J) : u * coeff h (mix x O j) (true,i) - v * coeff h (mix x O j) (false,i) =
      mix z O j := by
    simp only [coeff,mix,z,inner_sum,real_inner_smul_right,mul_sum,← sum_sub_distrib,smul_eq_mul]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [E]
  simpa only [Real.norm_eq_abs,sq_abs] using mix_norm z O ho

omit [IsProbabilityMeasure μ] [Fintype J] in
lemma coordinates (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν)
    (h : Ia5.standard ν) (hm : ∀ i j, (∫ ω, X ω i * Y ω j ∂μ) = T i j)
    (hT : Ia5.block T a b c) (x : J → Lp ℝ 2 ν) (hp : ∀ i, pure h (x i))
    (ho : Orthonormal ℝ x) :
    let A := Matrix.of fun i j => coeff h (x j) (false,i)
    let B := Matrix.of fun i j => coeff h (x j) (true,i)
    Aᵀ*A+Bᵀ*B=1 ∧ cov x (Ia5.kernel hx hy ∘ x) = a • (Aᵀ*A)+b • (Aᵀ*B)-c • (Bᵀ*A) := by
  intro A B
  constructor
  · ext i j
    have e := orthonormal_iff_ite.mp ho i j
    rw [pure_dot h (hp i),dotProduct,Fintype.sum_prod_type,Fintype.sum_bool] at e
    simpa only [A,B,Matrix.one_apply,Matrix.add_apply,Matrix.mul_apply,of_apply,transpose_apply,add_comm] using e
  · ext i j
    change ⟪x i, Ia5.kernel hx hy (x j)⟫ = _
    rw [pure_lag hx hy h hm (hp i) (hp j),dotProduct,Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [fun i => (hT (coeff h (x j)) i).1,fun i => (hT (coeff h (x j)) i).2,
      A,B,Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,smul_apply,smul_eq_mul,
      transpose_apply,of_apply,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring

omit [IsProbabilityMeasure μ] [Fintype J] in
lemma spectral (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν)
    (h : Ia5.standard ν) (hm : ∀ i j, (∫ ω, X ω i * Y ω j ∂μ) = T i j)
    (hT : Ia5.block T a b c) (ha : 0<a)
    (x : J → Lp ℝ 2 ν) (hp : ∀ i, pure h (x i))
    (ho : ∀ i j, i ≠ j → ⟪x i,x j⟫ = 0)
    (S : Finset J) (hs : ∀ i ∈ S, 0 < ‖x i‖^2) :
    let t := √(a^2+(b-c)^2)
    let θ := arctan ((b-c)/a)/2
    represented D S (fun i j => ⟪unit (x i),Ia5.kernel hx hy (unit (x j))⟫)
      (fun i => minusE h (cos θ) (sin θ) (unit (x i))) ((a+t)/2) t ((b+c)/2) := by
  intro t θ
  let u := cos θ
  let v := sin θ
  let y := fun i : S => unit (x i)
  let A := Matrix.of fun i j => coeff h (y j) (false,i)
  let B := Matrix.of fun i j => coeff h (y j) (true,i)
  obtain ⟨he,hh⟩ := coordinates hx hy h hm hT y (fun i => pure_unit h (hp i)) (unit_frame x ho S hs)
  change Aᵀ*A+Bᵀ*B=1 at he
  have hu : u^2+v^2=1 := by rw [add_comm]; exact sin_sq_add_cos_sq θ
  obtain ⟨h₁,h₂,_⟩ := JNext.blockRotate A B u v hu
  let U := u • A + v • B
  let V := u • B - v • A
  refine ⟨U,V,h₁.trans he,?_,?_⟩
  · intro i
    simp [minusE,V,A,B,y,u,v, Matrix.mul_apply,sq]
  change cov y (Ia5.kernel hx hy ∘ y) = _
  rw [hh,← he,show Uᵀ*V-(Uᵀ*V)ᵀ = _ from h₂]
  obtain ⟨_,hc,hs',hx'⟩ := JNext.angles a b c ha
  change t*u^2=(a+t)/2 at hc
  change t*v^2=(t-a)/2 at hs'
  change t*v*u=(b-c)/2 at hx'
  change a • (Aᵀ*A)+b • (Aᵀ*B)-c • (Bᵀ*A) = _
  ext i j
  simp only [V,transpose_sub,transpose_smul,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,
      Matrix.mul_smul,add_apply,sub_apply,smul_apply,smul_eq_mul]
  linear_combination (Aᵀ*A) i j * hs' + (Bᵀ*B) i j * hc -
      ((Aᵀ*B) i j + (Bᵀ*A) i j)*hx'
end Ia6
#print axioms Ia6.minusE
#print axioms Ia6.negmix
#print axioms Ia6.coordinates
#print axioms Ia6.spectral
