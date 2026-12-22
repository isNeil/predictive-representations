import Interval165

noncomputable section
open Matrix Finset MeasureTheory Real
open scoped Matrix RealInnerProductSpace
namespace Ia6
variable {Ω D : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [Fintype D] [DecidableEq D] {ν : Measure (Bool × D → ℝ)} [IsProbabilityMeasure ν]
  {X Y : Ω → Bool × D → ℝ} {T : Matrix (Bool × D) (Bool × D) ℝ} {a b c s : ℝ}

theorem bothCross (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν)
    (h : Ia5.standard ν) (hm : ∀ i j, (∫ ω, X ω i * Y ω j ∂μ) = T i j)
    (hT : Ia5.block T a b c) (x y : ℝ) (Z W : Matrix D D ℝ) :
    FitA.cov (Ia5.pull hx ∘ rotated h x Z) (Ia5.pull hy ∘ rotated h y W) =
      DirectionI.q a b c x y • (Zᵀ * W) := by
  have hp (t : ℝ) (M : Matrix D D ℝ) (i : D) : pure h (rotated h t M i) := by
    unfold pure rotated
    rw [coeff_synth]
  ext i j
  change ⟪Ia5.pull hx (rotated h x Z i), Ia5.pull hy (rotated h y W j)⟫ = _
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change ⟪rotated h x Z i, Ia5.kernel hx hy (rotated h y W j)⟫ = _
  rw [pure_lag hx hy h hm (hp _ _ _) (hp _ _ _)]
  unfold rotated
  rw [coeff_synth,coeff_synth]
  simp only [dotProduct,Fintype.sum_prod_type,Fintype.sum_bool,(hT _ _).1,(hT _ _).2,
    Bool.false_eq_true,↓reduceIte, Matrix.smul_apply,smul_eq_mul]
  rw [Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [transpose_apply, DirectionI.q]
  ring

theorem bothFit (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν)
    (h : Ia5.standard ν) (hm : ∀ i j, (∫ ω, X ω i * Y ω j ∂μ) = T i j)
    (hT : Ia5.block T a b c) (x y : ℝ) (Z W : Matrix D D ℝ)
    (hz : Zᵀ * Z = 1) (hw : Wᵀ * W = 1) :
    let e := Ia5.pull hx (Ia5.frame h (L := 1) (by simp) 0)
    IsLeast (fixedRisks hx hy e (rotated h x Z) (rotated h y W))
      (Fintype.card D * (1 - DirectionI.q a b c x y ^ 2)) := by
  let one := Ia5.frame h (L := 1) (by simp) 0
  have he {W : Ω → Bool × D → ℝ} (hw : MeasurePreserving W μ ν) :
      ⇑(Ia5.pull hw one) =ᵐ[μ] fun _ => (1:ℝ) := by
    have he' : ⇑one =ᵐ[ν] fun _ => (1:ℝ) := by
      simpa [one,Ia5.tensor_zero] using Ia5.frame_ae h (L := 1) (by simp) 0
    exact (Lp.coeFn_compMeasurePreserving one hw).trans (hw.quasiMeasurePreserving.ae_eq_comp he')
  have hs {W : Ω → Bool × D → ℝ} (hw : MeasurePreserving W μ ν) (u v : Lp ℝ 2 ν) :
      ⟪Ia5.pull hw u,Ia5.pull hw v⟫ = ⟪u,v⟫ :=
    (Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℝ) ℝ W hw).inner_map_map u v
  have hc {W : Ω → Bool × D → ℝ} (hw : MeasurePreserving W μ ν) (t : ℝ)
      (M : Matrix D D ℝ) (hM : Mᵀ * M = 1) :
      FitA.cov (Ia5.pull hw ∘ rotated h t M) (Ia5.pull hw ∘ rotated h t M) = 1 ∧
      FitA.centered (Ia5.pull hx one) (Ia5.pull hw ∘ rotated h t M) := by
    obtain ⟨h0,h1⟩ := white h t M hM
    constructor
    · rw [← h1]
      ext i j
      exact hs hw _ _
    · intro i
      rw [show Ia5.pull hx one = Ia5.pull hw one from Lp.ext ((he hx).trans (he hw).symm),
        Function.comp_apply,hs]
      simp [one,Ia5.frame_test,Ia5.tensor_zero,h0]
  have h01 : ⟪Ia5.pull hx one,Ia5.pull hx one⟫ = 1 := by
    rw [hs,real_inner_self_eq_norm_sq,show ‖one‖ = 1 from
      (Ia5.frame h (L := 1) (by simp)).orthonormal.1 0,one_pow]
  obtain ⟨xx,cx⟩ := hc hx x Z hz
  obtain ⟨yy,cy⟩ := hc hy y W hw
  have fit := FitA.fit xx h01 cx cy
  rw [yy,bothCross hx hy h hm hT,transpose_smul,
      Matrix.smul_mul,Matrix.mul_smul,transpose_mul,transpose_transpose,
      ← Matrix.mul_assoc, Matrix.mul_assoc Wᵀ, Matrix.mul_eq_one_comm.mp hz, Matrix.mul_one,hw,smul_smul,← sq,
      Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at fit
  intro e
  rw [mul_sub,mul_one,mul_comm _ (DirectionI.q a b c x y ^ 2)]
  exact fit


variable [IsProbabilityMeasure μ] [Nonempty D]

/-- Equation (4.4). Both the best code and its challenger predict the actual future
    code of the optimum, with exactly the same orthogonal output coordinates. -/
theorem ownTargetDominance (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν)
    (h : Ia5.standard ν) (hg : Ia5.centeredGaussian μ X Y)
    (hm : ∀ i j, (∫ ω, X ω i * Y ω j ∂μ) = T i j)
    (hT : Ia5.block T a b c) (ha : 0<a) (hc : 0 < c) (hb : c < b) (hac : c ≤ a)
    (hs : 0 ≤ s) (hs1 : s < 1)
    (hbound : ∀ x, (T *ᵥ x) ⬝ᵥ (T *ᵥ x) ≤ s^2 * (x ⬝ᵥ x))
    (hk : 2*((b+c)/2)^2 < a*√(a^2+(b-c)^2))
    (hsq : 2*s^4 < ((a+√(a^2+(b-c)^2))/2)^2) :
    let C := {f : D → Lp ℝ 2 ν | (∀ i, (∫ x, f i x ∂ν) = 0) ∧ cov f f = 1}
    let d := (Fintype.card D:ℝ)
    let risk := fun f : D → Lp ℝ 2 ν => d - strength μ X Y f
    let θ := DirectionI.cut a b c
    let R := fun x y => d * (1 - DirectionI.q a b c x y ^ 2)
    let e := Ia5.pull hx (Ia5.frame h (L := 1) (by simp) 0)
    let g := fun x => rotated h x 1
    (⇑e =ᵐ[μ] fun _ => (1:ℝ)) ∧ g 0 ∈ C ∧
    (∃ f ∈ C, IsLeast (risk '' C) (risk f)) ∧
    ∀ f ∈ C, IsLeast (risk '' C) (risk f) →
      IsLeast (fixedRisks hx hy e (g 0) f) (R 0 θ) ∧
      IsLeast (fixedRisks hx hy e f f) (R θ θ) ∧
      IsLeast (fixedRisks hx hy e (g 0) (g 0)) (R 0 0) ∧
      R 0 θ < R θ θ ∧ R θ θ < R 0 0 := by
  intro C d risk θ R e g
  obtain ⟨he,hg0,hex,_⟩ := intervalDominance hx hy h hg hm hT ha hc hb hac hs hs1 hbound hk hsq
  refine ⟨he,hg0,hex,?_⟩
  intro f hf hmin
  have hh := hmin.unique (full hx hy h hg hm hT ha hc hb hs hs1 hbound hk hsq).1
  obtain ⟨Z,hz,hfZ⟩ := (optimal hx hy h hg hm hT ha hc hb hs hs1 hbound hk hsq f hf.1 hf.2).2.mp hh
  rw [hfZ]
  refine ⟨bothFit hx hy h hm hT 0 θ 1 Z (by simp) hz,
    bothFit hx hy h hm hT θ θ Z Z hz hz, fixedFit hx hy h hm hT 0 0 1 (by simp), ?_, ?_⟩
  · have hθ : 0 < θ := (DirectionI.cutFacts ha hb).1
    have hl := (DirectionI.columns ha hb hc hac le_rfl hθ le_rfl ⟨hθ.le,le_rfl⟩).1
    have hd : (0:ℝ) < d := by unfold d; exact_mod_cast Fintype.card_pos (α := D)
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left hl 1) hd
  · have hθ : 0 < θ := (DirectionI.cutFacts ha hb).1
    have eq (x : ℝ) : DirectionI.q a b c x x ^ 2 = DirectionI.j a b c x := by
      unfold DirectionI.q DirectionI.j
      ring
    have hl := (DirectionI.path ha hb hc le_rfl hθ le_rfl).1
    rw [← eq, ← eq] at hl
    have hd : (0:ℝ) < d := by unfold d; exact_mod_cast Fintype.card_pos (α := D)
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left hl 1) hd

end Ia6

#print axioms Ia6.bothCross
#print axioms Ia6.bothFit
#print axioms Ia6.ownTargetDominance
