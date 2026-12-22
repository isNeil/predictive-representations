import Frame6
noncomputable section
open Matrix Finset MeasureTheory
open scoped Matrix RealInnerProductSpace
namespace Ia6
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def unit (x : H) := ‖x‖⁻¹ • x

lemma vanish (x : H) (h : ¬ 0 < ‖x‖ ^ 2) : unit x = 0 := by
  by_cases e : x = 0
  · simp [unit,e]
  exact False.elim (h (sq_pos_of_pos (norm_pos_iff.mpr e)))

omit [Fintype J] [DecidableEq J] in
lemma split_moment (K : H →L[ℝ] H) (x y : J → H)
    (h : ∀ i j, ⟪x i,K (y j)⟫ = 0) (g : ∀ i j, ⟪y i,K (x j)⟫ = 0) (i j : J) :
    ⟪(x+y) i,K ((x+y) j)⟫ =
    √(‖x i‖^2 * ‖x j‖^2) * ⟪unit (x i), K (unit (x j))⟫ +
    √(‖y i‖^2 * ‖y j‖^2) * ⟪unit (y i), K (unit (y j))⟫ := by
  have e (a b : H) : √(‖a‖^2 * ‖b‖^2) * ⟪unit a,K (unit b)⟫ = ⟪a,K b⟫ := by
    rw [Real.sqrt_mul (sq_nonneg _),mul_assoc,← real_inner_smul_right,← real_inner_smul_left,
      ← map_smul,unit,unit,expand_unit,expand_unit]
  rw [e,e]
  simp [map_add,inner_add_left,inner_add_right,h,g]

variable {Ω D : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype D] [DecidableEq D] {ν : Measure (Bool × D → ℝ)} [IsProbabilityMeasure ν]
  {X Y : Ω → Bool × D → ℝ} {T : Matrix (Bool × D) (Bool × D) ℝ} {a b c l t k s : ℝ}

theorem assembled (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν)
    (hν : Ia5.standard ν) (hg : Ia5.centeredGaussian μ X Y)
    (hm : ∀ i j, (∫ ω, X ω i * Y ω j ∂μ) = T i j)
    (hT : Ia5.block T a b c) (hc : 0 < c) (hb : c < b)
    (hs : 0 ≤ s) (hs1 : s < 1)
    (hbound : ∀ x, (T *ᵥ x) ⬝ᵥ (T *ᵥ x) ≤ s^2 * (x ⬝ᵥ x))
    (hl : 2*l = a+t) (ht : 0 < t) (ha : a ≤ l) (hk : 2*k^2 < a*t)
    (x y : J → Lp ℝ 2 ν) (h : cov (x+y) (x+y) = 1) (hxy : cov x y = 0)
    (tail : ∀ i, Ia5.tail (y i))
    (lin : ∀ i v, Ia5.tail v → ⟪x i,v⟫ = 0)
    (w : Lp ℝ 2 ν → ℝ) (hw : ∀ i : Matrix J J ℝ, iᵀ * i = 1 →
      ∑ j, ‖mix x i j‖^2 * w (unit (mix x i j)) = ∑ j, w (x j))
    (spec : ∀ O : Matrix J J ℝ, Oᵀ * O = 1 →
      (∀ i j, i ≠ j → ⟪mix x O i,mix x O j⟫ = 0) →
      ∀ r : ℝ, 0 ≤ r →
        represented D (univ.filter (fun i => r < ‖mix x O i‖^2))
          (fun i j => ⟪unit (mix x O i),Ia5.kernel hx hy (unit (mix x O j))⟫) (fun i => w (unit (mix x O i))) l t k) :
    (l^2-2*s^4) * (∑ i, ‖y i‖^2) + (a*t-2*k^2)*(∑ i, w (x i)) ≤
      Fintype.card J * l^2 - (∑ i, ∑ j, (∫ ω, (x+y) i (X ω) * (x+y) j (Y ω) ∂μ)^2) := by
  obtain ⟨O,ho,he,hu,hv⟩ := split_gram x y h hxy
  have rep := spec O ho hu
  let u := mix x O
  let v := mix y O
  let P := univ.filter fun i => 0 < ‖v i‖^2
  let K := Ia5.kernel hx hy
  have hv' := unit_frame v hv P (fun i hi => (mem_filter.mp hi).2)
  have hh (i : J) : Ia5.tail (v i) := by
    rw [← Ia5.high_iff hν (L := 1) (by simp)]
    intro α hα
    have ez (j : J) := (Ia5.high_iff hν (L := 1) (by simp) _).mpr (tail j) α hα
    simp [v,mix,inner_sum,real_inner_smul_right,ez]
  have ht' (i : P) : Ia5.tail (unit (v i)) := by
    rw [← Ia5.high_iff hν (L := 1) (by simp)]
    intro α hα
    rw [unit, real_inner_smul_right,
      (Ia5.high_iff hν (L := 1) (by simp) _).mpr (hh i) α hα,mul_zero]
  have hz' (i j : J) (hij : i ∉ P ∨ j ∉ P) : ⟪unit (v i),K (unit (v j))⟫ = 0 := by
    rcases hij with hi|hj
    · rw [vanish _ (by simpa [P] using hi),inner_zero_left]
    · rw [vanish (v j) (by simpa [P] using hj),map_zero,inner_zero_right]
  obtain ⟨hf,hr⟩ := Ia5.forward_reverse hx hy hν hg hm hT hc hb hs hs1 hbound
  have ort (i : J) w (hw : Ia5.tail w) : ⟪u i,w⟫ = 0 := by
    simp [u,mix,sum_inner,real_inner_smul_left,fun j => lin j w hw]
  have hlr (i j : J) : ⟪u i,K (v j)⟫ = 0 := ort i _ (hf _ (hh j)).1
  have hrl (i j : J) : ⟪v i,K (u j)⟫ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_comm, show K.adjoint = _ from Ia5.reverse hx hy]
    exact ort j _ (hr _ (hh i)).1
  have gap := coupled_gap hx hy hν hg hm hT hc hb hs hs1 hbound hl ht ha hk
    (fun i => sq_nonneg ‖u i‖) (fun i => sq_nonneg ‖v i‖) he rep P
    (fun i => unit (v i)) hv' ht' (fun _ _ => Ia5.test hx hy _ _) hz'
    (split_moment K u v hlr hrl)
  have hy' : (∑ i, ‖v i‖^2) = ∑ i, ‖y i‖^2 := mix_norm y O ho
  have hvu : u + v = mix (x+y) O := by ext i; simp [u,v,mix,smul_add,sum_add_distrib]
  rw [hw O ho,hy',hvu,energy_invariant K _ _ ho] at gap
  simp_rw [← Ia5.test hx hy]
  exact gap
end Ia6
#print axioms Ia6.unit
#print axioms Ia6.vanish
#print axioms Ia6.split_moment
#print axioms Ia6.assembled
