import Gap6
noncomputable section
open Matrix Finset MeasureTheory Real
open scoped Matrix RealInnerProductSpace
namespace Ia6
variable {Ω D : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype D] [DecidableEq D] {ν : Measure (Bool × D → ℝ)} [IsProbabilityMeasure ν]
  {X Y : Ω → Bool × D → ℝ} {T : Matrix (Bool × D) (Bool × D) ℝ} {a b c s : ℝ}

def rotated (h : Ia5.standard ν) (θ : ℝ) (Z : Matrix D D ℝ) (j : D) :=
  synth h (fun i => if i.1 then sin θ * Z i.2 j else cos θ * Z i.2 j)

def orbit (h : Ia5.standard ν) (θ : ℝ) (f : D → Lp ℝ 2 ν) :=
  ∃ Z : Matrix D D ℝ, Zᵀ*Z=1 ∧ f = rotated h θ Z

lemma rotated_ae (h : Ia5.standard ν) (θ : ℝ) (Z : Matrix D D ℝ) :
    ∀ᵐ x ∂ν, ∀ j, rotated h θ Z j x =
      (Zᵀ *ᵥ fun i => cos θ*x (false,i)+sin θ*x (true,i)) j := by
  have aux (v : Bool × D → ℝ) (S : Finset (Bool × D)) :
      ⇑(∑ i ∈ S, v i • axis h i) =ᵐ[ν] fun x => ∑ i ∈ S, v i*x i := by
    induction S using Finset.induction_on with
    | empty => simpa using (Lp.coeFn_zero ℝ 2 ν)
    | @insert i S hi ih =>
      rw [sum_insert hi]
      filter_upwards [Lp.coeFn_add (v i • axis h i) (∑ k ∈ S, v k • axis h k),
        Lp.coeFn_smul (v i) (axis h i),axis_ae h i,ih] with x h₁ h₂ h₃ h₄
      rw [h₁,Pi.add_apply,h₂,Pi.smul_apply,h₃,h₄,sum_insert hi]
      rfl
  rw [ae_all_iff]
  intro j
  unfold rotated synth
  filter_upwards [aux (fun i => if i.1 then sin θ * Z i.2 j else cos θ * Z i.2 j) univ] with x he
  rw [he,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Bool.false_eq_true,↓reduceIte,mulVec,dotProduct,transpose_apply,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma white (h : Ia5.standard ν) (θ : ℝ) (Z : Matrix D D ℝ) (hz : Zᵀ * Z = 1) :
    (∀ j, (∫ x, rotated h θ Z j x ∂ν) = 0) ∧ cov (rotated h θ Z) (rotated h θ Z) = 1 := by
  have e (i : Bool × D) : ⟪Ia5.frame h (L := 1) (by simp) 0,axis h i⟫ = 0 := by
    unfold axis
    rw [orthonormal_iff_ite.mp (Ia5.frame h (L := 1) (by simp)).orthonormal]
    have hn : (0 : Bool × D → ℕ) ≠ Pi.single i 1 := fun he => by simpa using congrFun he i
    simp [hn]
  constructor
  · intro j
    have he (g : Lp ℝ 2 ν) : ⟪Ia5.frame h (L := 1) (by simp) 0,g⟫ = ∫ x, g x ∂ν := by
      simp [Ia5.frame_test,Ia5.tensor_zero]
    rw [← he]
    simp only [rotated,synth,inner_sum,real_inner_smul_right,e,mul_zero,sum_const_zero]
  · ext i j
    change ⟪rotated h θ Z i,rotated h θ Z j⟫ = _
    have hp : pure h (rotated h θ Z i) := by simp [pure,rotated,coeff_synth]
    rw [pure_dot h hp,← hz]
    simp only [rotated,coeff_synth,dotProduct,Fintype.sum_prod_type,Fintype.sum_bool,
      Matrix.mul_apply,transpose_apply,Bool.false_eq_true,↓reduceIte,← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    linear_combination Z k i * Z k j * (sin_sq_add_cos_sq θ)

omit [IsProbabilityMeasure μ] in
lemma pure_equal (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν)
    (h : Ia5.standard ν) (hm : ∀ i j, (∫ ω, X ω i * Y ω j ∂μ) = T i j)
    (hT : Ia5.block T a b c) (ha : 0<a)
    (hk : 2*((b+c)/2)^2 < a*√(a^2+(b-c)^2))
    (f : D → Lp ℝ 2 ν) (hp : ∀ i, pure h (f i)) (h1 : cov f f = 1) :
    Fintype.card D * ((a+√(a^2+(b-c)^2))/2)^2 ≤ strength μ X Y f ↔
      orbit h (arctan ((b-c)/a)/2) f := by
  let θ := arctan ((b-c)/a)/2
  let A := Matrix.of fun i j => coeff h (f j) (false,i)
  let B := Matrix.of fun i j => coeff h (f j) (true,i)
  have ho : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    simpa [Matrix.one_apply,cov] using congrArg (fun Z => Z i j) h1
  obtain ⟨hAB,he⟩ := coordinates hx hy h hm hT f hp ho
  have hc : strength μ X Y f = Paper2Tilt91.energy (cov f (Ia5.kernel hx hy ∘ f)) := by
    simp only [strength,Paper2Tilt91.energy,cov,of_apply,Function.comp_apply,Ia5.test]
  rw [hc,he,(JNext.rawCompression A B hAB a b c ha).2 hk]
  constructor
  · rintro ⟨Z,hx',hy'⟩
    have hz : Zᵀ*Z=1 := by
      change Aᵀ*A+Bᵀ*B=1 at hAB
      rw [hx',hy',transpose_smul,transpose_smul,Matrix.smul_mul,Matrix.smul_mul,
        Matrix.mul_smul,Matrix.mul_smul,smul_smul,smul_smul,← add_smul,
        ← sq,← sq,add_comm,sin_sq_add_cos_sq,one_smul] at hAB
      exact hAB
    refine ⟨Z,hz,?_⟩
    funext j
    rw [← show synth h (coeff h (f j)) = f j from hp j]
    unfold rotated
    congr 1
    funext ⟨i,k⟩
    cases i
    · exact congrArg (fun M => M k j) hx'
    · exact congrArg (fun M => M k j) hy'
  · rintro ⟨Z,_,rfl⟩
    refine ⟨Z,?_,?_⟩
    · ext i j; simp [A,rotated,coeff_synth]
    · ext i j; simp [B,rotated,coeff_synth]
end Ia6
#print axioms Ia6.rotated
#print axioms Ia6.orbit
#print axioms Ia6.rotated_ae
#print axioms Ia6.white
#print axioms Ia6.pure_equal
