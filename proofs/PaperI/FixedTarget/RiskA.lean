import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Tactic.Linarith
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace RiskA
variable {Ω E S : Type*} {m n k : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] [MeasurableSpace S]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω}

def proj (hm : m ≤ m₀) (y : Lp E 2 μ) : Lp E 2 μ := condExpL2 E ℝ hm y

lemma visible (hm : m ≤ m₀) (y : Lp E 2 μ) :
    AEStronglyMeasurable[m] (proj hm y) μ := aestronglyMeasurable_condExpL2 hm y

lemma orth (hm : m ≤ m₀) (y z : Lp E 2 μ) (hz : AEStronglyMeasurable[m] z μ) :
    ⟪y-proj hm y,z⟫ = 0 := by
  rw [inner_sub_left,proj,inner_condExpL2_eq_inner_fun hm y z hz,sub_self]

lemma pyth (hm : m ≤ m₀) (y z : Lp E 2 μ) (hz : AEStronglyMeasurable[m] z μ) :
    ‖y-z‖^2 = ‖y-proj hm y‖^2 + ‖proj hm y-z‖^2 := by
  have hv : AEStronglyMeasurable[m] ⇑(proj hm y - z) μ :=
    ((visible hm y).sub hz).congr (Lp.coeFn_sub _ _).symm
  calc
    _ = ‖(y-proj hm y)+(proj hm y-z)‖^2 := by rw [sub_add_sub_cancel]
    _ = _ := by rw [norm_add_sq_real,orth hm y _ hv,mul_zero,add_zero]

lemma best (hm : m ≤ m₀) (y z : Lp E 2 μ) (hz : AEStronglyMeasurable[m] z μ) :
    ‖y-proj hm y‖ ≤ ‖y-z‖ := by
  nlinarith only [pyth hm y z hz,sq_nonneg ‖proj hm y-z‖,norm_nonneg (y-z)]

lemma tower (hm : m ≤ m₀) (hn : n ≤ m₀) (h : n ≤ m) (y : Lp E 2 μ) :
    proj hn (proj hm y) = proj hn y := by
  have e (z : Lp E 2 μ) (hz : AEStronglyMeasurable[n] z μ) :
      ⟪proj hn (proj hm y)-proj hn y,z⟫ = 0 := by
    rw [inner_sub_left,proj,proj,proj,inner_condExpL2_eq_inner_fun hn _ _ hz,
      inner_condExpL2_eq_inner_fun hn _ _ hz,inner_condExpL2_eq_inner_fun hm _ _ (hz.mono h),sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    (e _ (((visible hn _).sub (visible hn _)).congr (Lp.coeFn_sub _ _).symm)))

theorem delta (hm : m ≤ m₀) (hn : n ≤ m₀) (h : n ≤ m) (y : Lp E 2 μ) :
    ‖y-proj hn y‖^2 - ‖y-proj hm y‖^2 = ‖proj hm y-proj hn (proj hm y)‖^2 := by
  rw [pyth hm y _ ((visible hn y).mono h),tower hm hn h,add_sub_cancel_left]

theorem branches (hn : n ≤ m₀) (hk : k ≤ m₀) (h : n ≤ k) (b : Lp E 2 μ) :
    ‖b-proj hn b‖^2 = ‖b-proj hk b‖^2 + ‖proj hk b-proj hn b‖^2 :=
  pyth hk b _ ((visible hn b).mono h)

lemma realized {V : Ω → S} (hv : Measurable V) (y : Lp E 2 μ) :
    ∃ h : S → E, StronglyMeasurable h ∧ ⇑(proj hv.comap_le y) =ᵐ[μ] h ∘ V := by
  obtain ⟨w,hw,he⟩ := visible hv.comap_le y
  obtain ⟨h,hh,hh'⟩ := hw.exists_eq_measurable_comp
  exact ⟨h,hh,hh' ▸ he⟩

omit [CompleteSpace E] in
lemma integral_risk (y z : Lp E 2 μ) :
    ‖y-z‖^2 = ∫ ω, ‖y ω-z ω‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub y z] with ω hω
  rw [real_inner_self_eq_norm_sq,hω]
  rfl

theorem optimum {V : Ω → S} (hv : Measurable V) (y : Lp E 2 μ) :
    IsLeast {r : ℝ | ∃ h : S → E, StronglyMeasurable h ∧ MemLp (h ∘ V) 2 μ ∧
      r = ∫ ω, ‖y ω - h (V ω)‖^2 ∂μ} (‖y-proj hv.comap_le y‖^2) := by
  constructor
  · obtain ⟨h,hh,he⟩ := realized hv y
    refine ⟨h,hh,(Lp.memLp _).ae_eq he,?_⟩
    rw [integral_risk]
    exact integral_congr_ae (he.mono fun _ e => by dsimp only; rw [e]; rfl)
  · rintro _ ⟨h,hh,hi,rfl⟩
    let z := hi.toLp _
    have hv' : Measurable[MeasurableSpace.comap V ‹_›] V := Measurable.of_comap_le le_rfl
    have hz : AEStronglyMeasurable[MeasurableSpace.comap V ‹_›] z μ :=
      (hh.comp_measurable hv').aestronglyMeasurable.congr hi.coeFn_toLp.symm
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (best hv.comap_le y z hz) 2)
    rw [integral_risk]
    exact le_of_eq (integral_congr_ae (hi.coeFn_toLp.mono fun _ e => by dsimp only [z]; rw [e]; rfl))

theorem class_risk (hm : m ≤ m₀) (hn : n ≤ m₀) (h : n ≤ m) (y : Lp E 2 μ)
    (C : Set (Lp E 2 μ)) (hc : ∀ z ∈ C, AEStronglyMeasurable[n] z μ)
    (z : Lp E 2 μ) (hz : z ∈ C) :
    let r := sInf ((fun v => ‖y-v‖^2) '' C)
    ‖y-z‖^2 = ‖y-proj hm y‖^2 + ‖proj hm y-proj hn (proj hm y)‖^2 +
      (r - ‖y-proj hn y‖^2) + (‖y-z‖^2-r) ∧
    0 ≤ r - ‖y-proj hn y‖^2 ∧ 0 ≤ ‖y-z‖^2-r := by
  dsimp only
  have hl : ∀ a ∈ ((fun v => ‖y-v‖^2) '' C), ‖y-proj hn y‖^2 ≤ a := by
    rintro _ ⟨v,hv,rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (best hn y _ (hc v hv)) _
  have hm' : ‖y-z‖^2 ∈ ((fun v => ‖y-v‖^2) '' C) := ⟨z,hz,rfl⟩
  exact ⟨by linarith only [delta hm hn h y],sub_nonneg.mpr (le_csInf ⟨_,hm'⟩ hl),
    sub_nonneg.mpr (csInf_le ⟨_,hl⟩ hm')⟩

theorem zero_iff {V : Ω → S} (hv : Measurable V) (b : Lp E 2 μ) :
    ‖b-proj hv.comap_le b‖^2 = 0 ↔
      ∃ g : S → E, StronglyMeasurable g ∧ ⇑b =ᵐ[μ] g ∘ V := by
  constructor
  · intro h
    have he := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))
    obtain ⟨g,hg,he'⟩ := realized hv b
    exact ⟨g,hg,by rw [he]; exact he'⟩
  · rintro ⟨g,hg,he⟩
    have hv' : Measurable[MeasurableSpace.comap V ‹_›] V := Measurable.of_comap_le le_rfl
    have hb : AEStronglyMeasurable[MeasurableSpace.comap V ‹_›] b μ :=
      (hg.comp_measurable hv').aestronglyMeasurable.congr he.symm
    have h := best hv.comap_le b b hb
    rw [sub_self,norm_zero] at h
    rw [le_antisymm h (norm_nonneg _),sq,zero_mul]
end RiskA
#print axioms RiskA.proj
#print axioms RiskA.visible
#print axioms RiskA.orth
#print axioms RiskA.pyth
#print axioms RiskA.best
#print axioms RiskA.tower
#print axioms RiskA.delta
#print axioms RiskA.branches
#print axioms RiskA.realized
#print axioms RiskA.integral_risk
#print axioms RiskA.optimum
#print axioms RiskA.class_risk
#print axioms RiskA.zero_iff
