import Gap6
/- Restricted extraction of round131/B/B131Fit.lean, column through fit. -/

namespace FitA
noncomputable section
open Matrix MeasureTheory
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {n p k : Type*} [Fintype n] [Fintype p] [Fintype k]
variable {X Y : n → H} {Z : p → H} {e : H}

def cov (X : n → H) (Z : p → H) : Matrix n p ℝ := Matrix.of fun i j => ⟪X i,Z j⟫
def act (X : n → H) (U : Matrix n k ℝ) (j : k) := ∑ i, U i j • X i
def centered (e : H) (X : n → H) := ∀ i, ⟪e,X i⟫ = 0

omit [Fintype n] [Fintype p] in
theorem cov_flip (X : n → H) (Z : p → H) : (cov X Z)ᵀ = cov Z X := by
  ext i j
  exact real_inner_comm _ _

omit [Fintype n] [Fintype k] in
theorem cov_act (X : n → H) (Z : p → H) (U : Matrix p k ℝ) :
    cov X (act Z U) = cov X Z * U := by
  ext i j
  simp [cov,act,Matrix.mul_apply,inner_sum,real_inner_smul_right,mul_comm]

omit [Fintype p] [Fintype k] in
theorem cov_l (X : n → H) (Z : p → H) (U : Matrix n k ℝ) :
    cov (act X U) Z = Uᵀ * cov X Z := by
  rw [← cov_flip,cov_act,transpose_mul,cov_flip]

omit [Fintype k] in
theorem centered_act (hc : centered e X) (U : Matrix n k ℝ) : centered e (act X U) := by
  intro j
  simp [act,inner_sum,real_inner_smul_right,show ∀ i, ⟪e,X i⟫ = 0 from hc]

def risk (e : H) (X : n → H) (Z : p → H) (W : Matrix n p ℝ) (b : p → ℝ) :=
  ∑ j, ‖Z j - act X W j - b j • e‖^2

variable [DecidableEq n]

omit [Fintype p] in
theorem column (hx : cov X X = 1) (he : ⟪e,e⟫ = 1)
    (cx : centered e X) (cz : centered e Z) (W : Matrix n p ℝ) (b : p → ℝ) (j : p) :
    ‖Z j - act X W j - b j • e‖^2 =
      cov Z Z j j - ((cov X Z)ᵀ * cov X Z) j j +
      (((W - cov X Z)ᵀ * (W - cov X Z)) j j + (b j)^2) := by
  have hw := cov_l X (act X W) W
  rw [cov_act X X W,hx,Matrix.one_mul] at hw
  have h₁ : ⟪act X W j,act X W j⟫ = (Wᵀ * W) j j := congrArg (fun N => N j j) hw
  have h₂ : ⟪act X W j,Z j⟫ = (Wᵀ * cov X Z) j j := congrArg (fun N => N j j) (cov_l X Z W)
  have h₃ : ⟪Z j,act X W j⟫ = ((cov X Z)ᵀ * W) j j := by
    rw [cov_flip]
    exact congrArg (fun N => N j j) (cov_act Z X W)
  have h₄ : ⟪Z j,e⟫ = 0 := (real_inner_comm _ _).trans (cz j)
  have h₅ : ⟪act X W j,e⟫ = 0 := (real_inner_comm _ _).trans (centered_act cx W j)
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    h₁,h₂,h₃,h₄,h₅,he,cz j,centered_act cx W j,transpose_sub,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.sub_apply]
  change _ = ⟪Z j,Z j⟫ - _ + _
  ring

theorem fit (hx : cov X X = 1) (he : ⟪e,e⟫ = 1)
    (cx : centered e X) (cz : centered e Z) :
    IsLeast (Set.range fun wb : Matrix n p ℝ × (p → ℝ) => risk e X Z wb.1 wb.2)
      ((cov Z Z).trace - ((cov X Z)ᵀ * cov X Z).trace) := by
  have hh (W : Matrix n p ℝ) (b : p → ℝ) :
      risk e X Z W b = (cov Z Z).trace - ((cov X Z)ᵀ * cov X Z).trace +
        ∑ j, (((W - cov X Z)ᵀ * (W - cov X Z)) j j + (b j)^2) := by
    simp only [risk,column hx he cx cz,Finset.sum_add_distrib, Finset.sum_sub_distrib,
      trace,diag_apply]
  constructor
  · refine ⟨(cov X Z,0),?_⟩
    simp [hh]
  · rintro _ ⟨⟨W,b⟩,rfl⟩
    dsimp only
    rw [hh]
    apply le_add_of_nonneg_right
    apply Finset.sum_nonneg
    intro j _
    rw [Matrix.mul_apply]
    exact add_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (sq_nonneg _)


section law
variable {Ω D : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [Fintype D] [DecidableEq D] {ν : Measure (Bool × D → ℝ)} [IsProbabilityMeasure ν]
  {U V : Ω → Bool × D → ℝ}

theorem actual (hu : MeasurePreserving U μ ν) (hv : MeasurePreserving V μ ν)
    (h : Ia5.standard ν) (f : D → Lp ℝ 2 ν)
    (h0 : ∀ i, (∫ x, f i x ∂ν) = 0) (h1 : Ia6.cov f f = 1) :
    ∃ e : Lp ℝ 2 μ, (⇑e =ᵐ[μ] fun _ => (1:ℝ)) ∧
      IsLeast (Set.range fun wb : Matrix D D ℝ × (D → ℝ) =>
        risk e (Ia5.pull hu ∘ f) (Ia5.pull hv ∘ f) wb.1 wb.2)
        (Fintype.card D-Ia6.strength μ U V f) := by
  let one := Ia5.frame h (L := 1) (by simp) 0
  have he {W : Ω → Bool × D → ℝ} (hw : MeasurePreserving W μ ν) :
      ⇑(Ia5.pull hw one) =ᵐ[μ] fun _ => (1:ℝ) := by
    have he' : ⇑one =ᵐ[ν] fun _ => (1:ℝ) := by
      simpa [one,Ia5.tensor_zero] using Ia5.frame_ae h (L := 1) (by simp) 0
    exact (Lp.coeFn_compMeasurePreserving one hw).trans (hw.quasiMeasurePreserving.ae_eq_comp he')
  have hs {W : Ω → Bool × D → ℝ} (hw : MeasurePreserving W μ ν) (a b : Lp ℝ 2 ν) :
      ⟪Ia5.pull hw a,Ia5.pull hw b⟫ = ⟪a,b⟫ :=
    (Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℝ) ℝ W hw).inner_map_map a b
  have hc {W : Ω → Bool × D → ℝ} (hw : MeasurePreserving W μ ν) :
      cov (Ia5.pull hw ∘ f) (Ia5.pull hw ∘ f) = 1 := by
    rw [← h1]
    ext i j
    exact hs hw _ _
  have hh {W : Ω → Bool × D → ℝ} (hw : MeasurePreserving W μ ν) :
      centered (Ia5.pull hu one) (Ia5.pull hw ∘ f) := by
    intro i
    rw [show Ia5.pull hu one = Ia5.pull hw one from Lp.ext ((he hu).trans (he hw).symm),
      Function.comp_apply,hs]
    simp [one,Ia5.frame_test,Ia5.tensor_zero,h0]
  have h01 : ⟪Ia5.pull hu one,Ia5.pull hu one⟫ = 1 := by
    rw [hs]
    rw [real_inner_self_eq_norm_sq,show ‖one‖ = 1 from (Ia5.frame h (L := 1) (by simp)).orthonormal.1 0,one_pow]
  have hfit := fit (hc hu) h01 (hh hu) (hh hv)
  have e (i j : D) : ⟪Ia5.pull hu (f i),Ia5.pull hv (f j)⟫ =
      ∫ ω, f i (U ω) * f j (V ω) ∂μ := by
    rw [← Ia5.test hu hv,Ia5.kernel,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
  rw [hc hv] at hfit
  refine ⟨_,he hu,?_⟩
  convert hfit using 1
  simp [Ia6.strength,cov,Matrix.trace,Matrix.mul_apply,e,sq]
  rw [Finset.sum_comm]
end law
end
end FitA
#print axioms FitA.cov
#print axioms FitA.act
#print axioms FitA.centered
#print axioms FitA.cov_flip
#print axioms FitA.cov_act
#print axioms FitA.cov_l
#print axioms FitA.centered_act
#print axioms FitA.risk
#print axioms FitA.column
#print axioms FitA.fit
#print axioms FitA.actual
