import Paper2Tilt91

noncomputable section
namespace B147
open Matrix Paper2Tilt91
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

theorem rectPos {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) :
    0 ≤ (Aᵀ * A).trace := by
  simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem rectZero {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ)
    (h : (Aᵀ * A).trace = 0) : A = 0 := by
  simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply] at h
  ext i j
  have t := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).mp h j (Finset.mem_univ j)
  exact mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)).mp t i (Finset.mem_univ i))

theorem plusEnergy {α : Type*} [Fintype α] (K : Matrix α α ℝ) :
    energy (K + Kᵀ) = 2 * (Kᵀ*K).trace + 2 * (K*K).trace := by
  rw [energy_trace]
  simp only [transpose_add,transpose_transpose,Matrix.add_mul,Matrix.mul_add,trace_add,
    trace_transpose_mul,trace_mul_comm K Kᵀ]
  ring

theorem minusEnergy {α : Type*} [Fintype α] (K : Matrix α α ℝ) :
    energy (K - Kᵀ) = 2 * (Kᵀ*K).trace - 2 * (K*K).trace := by
  rw [energy_trace]
  simp only [transpose_sub,transpose_transpose,Matrix.sub_mul,Matrix.mul_sub,trace_sub,
    trace_transpose_mul,trace_mul_comm K Kᵀ]
  ring

theorem blockDefect (U V : Matrix n m ℝ) (h : Uᵀ*U + Vᵀ*V = 1) :
    let D := Vᵀ*V
    let K := Uᵀ*V
    let A := V*Uᵀ
    let E := V-U*K
    (Aᵀ*A).trace = D.trace - (D*D).trace ∧
    4*D.trace - 2*(D*D).trace - energy (K-Kᵀ) =
      2*((Eᵀ*E).trace + ((V*K)ᵀ*(V*K)).trace) + energy (A+Aᵀ) := by
  intro D K A E
  have hu : Uᵀ*U = 1 - D := eq_sub_of_add_eq h
  have ha : (Aᵀ*A).trace = D.trace - (D*D).trace := by
    unfold A
    rw [transpose_mul,transpose_transpose,← Matrix.mul_assoc,Matrix.mul_assoc U Vᵀ,
      trace_mul_cycle,← Matrix.mul_assoc,hu]
    simp [D,Matrix.sub_mul,Matrix.mul_assoc]
  have hc : (A*A).trace = (K*K).trace := by
    unfold A K
    rw [← Matrix.mul_assoc,trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  have he : (Eᵀ*E).trace + ((V*K)ᵀ*(V*K)).trace = D.trace - (Kᵀ*K).trace := by
    have ht : Vᵀ*U = Kᵀ := by simp [K]
    have hs : Uᵀ*V = K := rfl
    have hm : (U*K)ᵀ*(U*K) + (V*K)ᵀ*(V*K) = Kᵀ*K := by
      calc
        _ = Kᵀ * (Uᵀ*U + Vᵀ*V) * K := by
          rw [transpose_mul U K,transpose_mul V K]
          simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
        _ = _ := by rw [h,Matrix.mul_one]
    have hw : Vᵀ*(U*K) = Kᵀ*K := by rw [← Matrix.mul_assoc,ht]
    have hw' : (U*K)ᵀ*V = Kᵀ*K := by rw [transpose_mul,Matrix.mul_assoc,hs]
    have hh := congrArg Matrix.trace hm
    rw [trace_add] at hh
    unfold E D
    rw [transpose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hw,hw',trace_sub,
      trace_sub,trace_sub]
    linarith only [hh]
  exact ⟨ha,by rw [minusEnergy,he,plusEnergy,ha,hc]; ring⟩

theorem compression (U V : Matrix n m ℝ) (h : Uᵀ*U + Vᵀ*V = 1)
    (l t k a : ℝ) (hl : 2*l = a+t) :
    let D := Vᵀ*V
    let K := Uᵀ*V
    let J := energy (l • (1 : Matrix m m ℝ) - t • D + k • (K-Kᵀ))
    let v := D.trace
    let w := (D*D).trace
    0 ≤ w ∧ w ≤ v ∧ energy (k • (K-Kᵀ)) ≤ k^2*(4*v-2*w) ∧
    (2*l*t-4*k^2)*(v-w) + (a*t-2*k^2)*w ≤ (Fintype.card m : ℝ)*l^2-J := by
  intro D K J v w
  have hd : Dᵀ = D := by simp [D]
  have hw : 0 ≤ w := by simpa only [hd] using rectPos D
  obtain ⟨he,hk⟩ := blockDefect U V h
  have hv : w ≤ v := sub_nonneg.mp (he ▸ rectPos (V*Uᵀ) : 0 ≤ v-w)
  have bound : energy (K-Kᵀ) ≤ 4*v - 2*w := by
    apply sub_nonneg.mp
    rw [show 4*v-2*w-energy (K-Kᵀ) = _ from hk]
    exact add_nonneg (mul_nonneg (by norm_num) (add_nonneg (rectPos _) (rectPos _)))
      (energy_nonneg _)
  have hb : energy (k • (K-Kᵀ)) ≤ k^2*(4*v-2*w) := by
    have sc (Z : Matrix m m ℝ) : energy (k • Z) = k^2*energy Z := by
      simp only [energy,Matrix.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]
    rw [sc]
    exact mul_le_mul_of_nonneg_left bound (sq_nonneg k)
  refine ⟨hw,hv,hb,?_⟩
  let S := l • (1 : Matrix m m ℝ) - t • D
  have hs : Sᵀ = S := by simp only [S,transpose_sub,transpose_smul,transpose_one,hd]
  have ht : (k • (K-Kᵀ))ᵀ = -(k • (K-Kᵀ)) := by
    rw [transpose_smul,transpose_sub,transpose_transpose,← neg_sub,smul_neg]
  have hf : energy S = (Fintype.card m : ℝ)*l^2 - 2*l*t*v+t^2*w := by
    rw [energy_trace,hs]
    simp only [S,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,trace_sub,trace_smul,trace_one,smul_eq_mul,v,w]
    ring
  unfold J
  rw [energy_split _ _ hs ht,hf]
  linarith only [hb,congrArg (fun x => x*t*w) hl]

theorem onlyPositive (U V : Matrix n m ℝ) (h : Uᵀ*U + Vᵀ*V = 1)
    (l t k a : ℝ) (hl : 2*l = a+t) (ht : 0 < t) (ha : a ≤ l) (hk : 2*k^2 < a*t) :
    let K := Uᵀ*V
    let J := energy (l • (1 : Matrix m m ℝ) - t • (Vᵀ*V) + k • (K-Kᵀ))
    (Fintype.card m : ℝ)*l^2 ≤ J ↔ V = 0 := by
  intro K J
  obtain ⟨hw,hv,_,hc⟩ := compression U V h l t k a hl
  constructor
  · intro hi
    have hp : 0 < 2*l*t-4*k^2 := by linarith only [hk,mul_le_mul_of_nonneg_right ha ht.le]
    have hw' := sub_pos.mpr hk
    apply rectZero
    have h1 := mul_nonneg hp.le (sub_nonneg.mpr hv)
    have h2 := mul_nonneg hw'.le hw
    have e1 : (2*l*t-4*k^2)*((Vᵀ*V).trace-((Vᵀ*V)*(Vᵀ*V)).trace) = 0 := by
      linarith only [hi,hc,h1,h2]
    have e2 : (a*t-2*k^2)*((Vᵀ*V)*(Vᵀ*V)).trace = 0 := by linarith only [hi,hc,h1,h2]
    linarith only [(mul_eq_zero.mp e1).resolve_left hp.ne',
      (mul_eq_zero.mp e2).resolve_left hw'.ne']
  · intro hz
    simp [J,K,hz,energy_trace,trace_smul]
    exact le_of_eq (by ring)
end B147
#print axioms B147.rectPos
#print axioms B147.rectZero
#print axioms B147.plusEnergy
#print axioms B147.minusEnergy
#print axioms B147.blockDefect
#print axioms B147.compression
#print axioms B147.onlyPositive
