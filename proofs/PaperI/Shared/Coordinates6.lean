import Assemble6
import NextRotation
noncomputable section
open Matrix Finset MeasureTheory
open scoped Matrix RealInnerProductSpace
namespace Ia6
variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [DecidableEq I] {ν : Measure (I → ℝ)} [IsProbabilityMeasure ν]
  {X Y : Ω → I → ℝ} {T : Matrix I I ℝ}

def axis (h : Ia5.standard ν) (i : I) :=
  Ia5.frame h (L := 1) (by simp) (Pi.single i 1)

def coeff (h : Ia5.standard ν) (f : Lp ℝ 2 ν) := fun i => ⟪axis h i,f⟫

def synth (h : Ia5.standard ν) (x : I → ℝ) := ∑ i, x i • axis h i

def pure (h : Ia5.standard ν) (f : Lp ℝ 2 ν) := synth h (coeff h f) = f

lemma axis_ae (h : Ia5.standard ν) (i : I) :
    ⇑(axis h i) =ᵐ[ν] fun x => x i := by
  simpa [axis,Ia5.tensor_one] using Ia5.frame_ae h (L := 1) (by simp) (Pi.single i 1)

lemma axis_test (h : Ia5.standard ν) (f : Lp ℝ 2 ν) (i : I) :
    coeff h f i = ∫ x, x i * f x ∂ν := by
  simp [coeff,axis,Ia5.frame_test,Ia5.tensor_one]

lemma coeff_synth (h : Ia5.standard ν) (x : I → ℝ) :
    coeff h (synth h x) = x := by
  have e (i j : I) : ⟪axis h i,axis h j⟫ = if i = j then (1:ℝ) else 0 := by
    unfold axis
    rw [orthonormal_iff_ite.mp (Ia5.frame h (L := 1) (by simp)).orthonormal]
    by_cases hij : i = j
    · simp [hij]
    have hn : (Pi.single i 1 : I → ℕ) ≠ Pi.single j 1 := fun he => by
      simpa [Pi.single_apply,hij] using congrFun he i
    simp [hn,hij]
  funext i
  simp [coeff,synth,inner_sum,real_inner_smul_right,e]

lemma proj_tail (h : Ia5.standard ν) (f : Lp ℝ 2 ν) (hc : (∫ x, f x ∂ν) = 0) :
    Ia5.tail (f-synth h (coeff h f)) := by
  let B := Ia5.frame h (L := 1) (by simp)
  have e (i : I) : ⟪B 0,axis h i⟫ = 0 := by
    unfold axis B
    rw [orthonormal_iff_ite.mp (Ia5.frame h (L := 1) (by simp)).orthonormal]
    have hn : (0 : I → ℕ) ≠ Pi.single i 1 := fun he => by simpa using congrFun he i
    simp [hn]
  have he (g : Lp ℝ 2 ν) : ⟪B 0,g⟫ = ∫ x, g x ∂ν := by simp [B,Ia5.frame_test,Ia5.tensor_zero]
  constructor
  · rw [← he, inner_sub_right, he,hc]
    simp [synth,inner_sum,real_inner_smul_right,e]
  · intro i
    rw [← axis_test h]
    change ⟪axis h i,_⟫ = 0
    rw [inner_sub_right,show ⟪axis h i,synth h (coeff h f)⟫ = coeff h f i from
      congrFun (coeff_synth h _) i,coeff,sub_self]

lemma pure_orth (h : Ia5.standard ν) {f g : Lp ℝ 2 ν}
    (hf : pure h f) (hg : Ia5.tail g) : ⟪f,g⟫ = 0 := by
  have e (i : I) : ⟪axis h i,g⟫ = 0 := (axis_test h g i).trans (hg.2 i)
  rw [← show synth h (coeff h f) = f from hf]
  simp [synth,sum_inner,real_inner_smul_left,e]

lemma pure_dot (h : Ia5.standard ν) {f : Lp ℝ 2 ν} (hf : pure h f) (g : Lp ℝ 2 ν) :
    ⟪f,g⟫ = coeff h f ⬝ᵥ coeff h g := by
  calc
    _ = ⟪synth h (coeff h f),g⟫ := by rw [hf]
    _ = _ := by simp [coeff,synth,dotProduct,sum_inner,real_inner_smul_left]

omit [IsProbabilityMeasure μ] in
lemma pure_lag (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν)
    (h : Ia5.standard ν) (hm : ∀ i j, (∫ ω, X ω i * Y ω j ∂μ) = T i j)
    {f g : Lp ℝ 2 ν} (hf : pure h f) (hg : pure h g) :
    ⟪f,Ia5.kernel hx hy g⟫ = coeff h f ⬝ᵥ (T *ᵥ coeff h g) := by
  have e (i j : I) : ⟪axis h i,Ia5.kernel hx hy (axis h j)⟫ = T i j := by
    rw [Ia5.test,← hm]
    apply integral_congr_ae
    filter_upwards [hx.quasiMeasurePreserving.ae_eq_comp (axis_ae h i),
      hy.quasiMeasurePreserving.ae_eq_comp (axis_ae h j)] with ω hi hj
    exact congrArg₂ (· * ·) hi hj
  rw [pure_dot h hf]
  congr 1
  funext i
  change ⟪axis h i,_⟫ = _
  conv_lhs => rhs; rhs; rw [← show synth h (coeff h g) = g from hg]
  simp [synth,map_sum,inner_sum,real_inner_smul_right,e,mulVec,dotProduct,mul_comm]

variable {J : Type*} [Fintype J]

lemma pure_combine (h : Ia5.standard ν) {f : J → Lp ℝ 2 ν}
    (hf : ∀ i, pure h (f i)) (t : J → ℝ) :
    pure h (∑ i, t i • f i) := by
  have he (j : J) : (∑ i, (t j * coeff h (f j) i) • axis h i) = t j • f j := by
    simp only [MulAction.mul_smul, ← Finset.smul_sum]
    exact congrArg (t j • ·) (show synth h (coeff h (f j)) = f j from hf j)
  unfold pure synth
  simp only [coeff,inner_sum,real_inner_smul_right,Finset.sum_smul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => he j

lemma pure_unit (h : Ia5.standard ν) {f : Lp ℝ 2 ν} (hf : pure h f) :
    pure h (unit f) := by
  unfold pure unit synth
  simp only [coeff,real_inner_smul_right,MulAction.mul_smul,← Finset.smul_sum]
  exact congrArg (‖f‖⁻¹ • ·) (show synth h (coeff h f) = f from hf)
end Ia6
#print axioms Ia6.axis
#print axioms Ia6.coeff
#print axioms Ia6.synth
#print axioms Ia6.pure
#print axioms Ia6.axis_ae
#print axioms Ia6.axis_test
#print axioms Ia6.coeff_synth
#print axioms Ia6.proj_tail
#print axioms Ia6.pure_orth
#print axioms Ia6.pure_dot
#print axioms Ia6.pure_lag
#print axioms Ia6.pure_combine
#print axioms Ia6.pure_unit
