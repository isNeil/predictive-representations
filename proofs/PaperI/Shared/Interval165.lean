import Final6
import AnglesI

/- Corollary 4.3. Two different columns are fitted on the same law. -/
noncomputable section
open Matrix Finset MeasureTheory Real
open scoped Matrix RealInnerProductSpace
namespace Ia6
variable {Ω D : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [Fintype D] [DecidableEq D] {ν : Measure (Bool × D → ℝ)} [IsProbabilityMeasure ν]
  {X Y : Ω → Bool × D → ℝ} {T : Matrix (Bool × D) (Bool × D) ℝ} {a b c s : ℝ}

def fixedRisks (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν)
    (e : Lp ℝ 2 μ) (f g : D → Lp ℝ 2 ν) :=
  Set.range fun wb : Matrix D D ℝ × (D → ℝ) =>
    FitA.risk e (Ia5.pull hx ∘ f) (Ia5.pull hy ∘ g) wb.1 wb.2

theorem rotatedCross (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν)
    (h : Ia5.standard ν) (hm : ∀ i j, (∫ ω, X ω i * Y ω j ∂μ) = T i j)
    (hT : Ia5.block T a b c) (x y : ℝ) (Z : Matrix D D ℝ) :
    FitA.cov (Ia5.pull hx ∘ rotated h x Z) (Ia5.pull hy ∘ rotated h y 1) =
      DirectionI.q a b c x y • Zᵀ := by
  have hp (t : ℝ) (M : Matrix D D ℝ) (i : D) : pure h (rotated h t M i) := by
    unfold pure rotated
    rw [coeff_synth]
  ext i j
  change ⟪Ia5.pull hx (rotated h x Z i), Ia5.pull hy (rotated h y 1 j)⟫ = _
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change ⟪rotated h x Z i, Ia5.kernel hx hy (rotated h y 1 j)⟫ = _
  rw [pure_lag hx hy h hm (hp _ _ _) (hp _ _ _)]
  unfold rotated
  rw [coeff_synth,coeff_synth]
  simp only [dotProduct,Fintype.sum_prod_type,Fintype.sum_bool,(hT _ _).1,(hT _ _).2,
    Bool.false_eq_true,↓reduceIte, Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,transpose_apply]
  simp [mul_ite,mul_add,Finset.sum_add_distrib,DirectionI.q]
  ring

theorem fixedFit (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν)
    (h : Ia5.standard ν) (hm : ∀ i j, (∫ ω, X ω i * Y ω j ∂μ) = T i j)
    (hT : Ia5.block T a b c) (x y : ℝ) (Z : Matrix D D ℝ) (hz : Zᵀ * Z = 1) :
    let e := Ia5.pull hx (Ia5.frame h (L := 1) (by simp) 0)
    IsLeast (fixedRisks hx hy e (rotated h x Z) (rotated h y 1))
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
  obtain ⟨yy,cy⟩ := hc hy y 1 (by simp)
  have fit := FitA.fit xx h01 cx cy
  rw [yy,rotatedCross hx hy h hm hT,transpose_smul,transpose_transpose,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_eq_one_comm.mp hz,smul_smul,← sq,
      Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at fit
  intro e
  rw [mul_sub,mul_one,mul_comm _ (DirectionI.q a b c x y ^ 2)]
  exact fit


variable [IsProbabilityMeasure μ] [Nonempty D]

/-- A single competitor, for every globally optimal code and every target in the interval.
    Both compared values are attained by actual affine predictors on the same pair law. -/
theorem intervalDominance (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν)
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
      ∀ y ∈ Set.Icc 0 θ, IsLeast (fixedRisks hx hy e f (g y)) (R θ y) ∧
        IsLeast (fixedRisks hx hy e (g 0) (g y)) (R 0 y) ∧ R 0 y < R θ y := by
  intro C d risk θ R e g
  have hfull := (full hx hy h hg hm hT ha hc hb hs hs1 hbound hk hsq).1
  have he : ⇑e =ᵐ[μ] fun _ => (1:ℝ) := by
    let one := Ia5.frame h (L := 1) (by simp) 0
    have he' : ⇑one =ᵐ[ν] fun _ => (1:ℝ) := by
      simpa [one,Ia5.tensor_zero] using Ia5.frame_ae h (L := 1) (by simp) 0
    exact (Lp.coeFn_compMeasurePreserving one hx).trans (hx.quasiMeasurePreserving.ae_eq_comp he')
  refine ⟨he, white h 0 1 (by simp), ?_, ?_⟩
  · obtain ⟨f,hf,heq⟩ := hfull.1
    refine ⟨f,hf,?_⟩
    change risk f = _ at heq
    rw [heq]
    exact hfull
  intro f hf hmin y hy'
  have hh := hmin.unique hfull
  obtain ⟨Z,hz,hfZ⟩ := (optimal hx hy h hg hm hT ha hc hb hs hs1 hbound hk hsq f hf.1 hf.2).2.mp hh
  rw [hfZ]
  refine ⟨fixedFit hx hy h hm hT θ y Z hz, fixedFit hx hy h hm hT 0 y 1 (by simp), ?_⟩
  have hlt := (DirectionI.columns ha hb hc hac le_rfl (DirectionI.cutFacts ha hb).1 le_rfl hy').1
  have hd : (0:ℝ) < d := by unfold d; exact_mod_cast Fintype.card_pos (α := D)
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left hlt 1) hd

end Ia6
#print axioms Ia6.fixedRisks
#print axioms Ia6.rotatedCross
#print axioms Ia6.fixedFit

#print axioms Ia6.intervalDominance
