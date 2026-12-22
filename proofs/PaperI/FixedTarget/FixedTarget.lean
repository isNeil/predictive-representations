import LimitA
open MeasureTheory Filter RiskA
open scoped NNReal Topology
noncomputable section

namespace PredictiveGeometry.Transfer

variable {Ω A E : Type*} {m n : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The band is defined using actual differences between two optimal risks.
C indexes observable information, possibly with duplicates removed. -/
def excessSet (hm : m ≤ m₀) (F : Lp A 2 μ) (Y : Lp E 2 μ)
    (C : Set (Set.Iic m₀)) (e : ℝ) :=
  {r : ℝ | ∃ i ∈ C,
    ‖F-proj i.property F‖^2 - ‖F-proj hm F‖^2 ≤ e ∧
    r = ‖Y-proj i.property Y‖^2 - ‖Y-proj hm Y‖^2}

omit [IsProbabilityMeasure μ] in
theorem excess_eq (hm : m ≤ m₀) (F : Lp A 2 μ) (Y : Lp E 2 μ)
    (C : Set (Set.Iic m₀)) (sub : ∀ i ∈ C, i.val ≤ m) (e : ℝ) :
    excessSet hm F Y C e = band C (proj hm F) (proj hm Y) e := by
  ext z
  constructor
  · rintro ⟨i,hi,hf,hy⟩
    exact ⟨i,hi,(delta hm i.property (sub i hi) F) ▸ hf,
      hy.trans (delta hm i.property (sub i hi) Y)⟩
  · rintro ⟨i,hi,hf,hy⟩
    exact ⟨i,hi,(delta hm i.property (sub i hi) F).symm ▸ hf,
      hy.trans (delta hm i.property (sub i hi) Y).symm⟩

/-- V is a measurable version of the best prediction from the history.
The code family contains this version and cannot see beyond that history. -/
theorem worstLimit [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    [SecondCountableTopology E] (hm : m ≤ m₀) (F : Lp A 2 μ) (Y : Lp E 2 μ)
    {V : Ω → A} (hv : Measurable V) [(μ.map V).Regular] (ha : ⇑(proj hm F) =ᵐ[μ] V)
    (C : Set (Set.Iic m₀)) (sub : ∀ i ∈ C, i.val ≤ m) (hc : ⟨_,hv.comap_le⟩ ∈ C) :
    let B := fun e => sSup (excessSet hm F Y C e)
    let r := ‖proj hm Y-proj hv.comap_le (proj hm Y)‖^2
    B 0 = r ∧ Tendsto B (𝓝[>] (0:ℝ)) (𝓝 r) ∧
    (B 0 = 0 ↔ ∃ g : A → E, StronglyMeasurable g ∧ ⇑(proj hm Y) =ᵐ[μ] g ∘ V) := by
  dsimp only
  simp_rw [excess_eq hm F Y C sub]
  obtain ⟨h₁,h₂⟩ := endpoint hv (proj hm F) ha (proj hm Y) C hc
  exact ⟨h₁,h₂,by dsimp only at h₁; rw [h₁]; exact zero_iff hv (proj hm Y)⟩

/- The error of an installed predictor controls the lost conditional mean.
No assumption that the predictor or the encoder is optimal. -/
omit [IsProbabilityMeasure μ] in
theorem proxyBudget (hm : m ≤ m₀) (hn : n ≤ m₀) (h : n ≤ m)
    (F p : Lp A 2 μ) (hp : AEStronglyMeasurable[n] p μ) {t : ℝ} (ht : 0 ≤ t)
    (budget : ‖F-p‖^2 ≤ ‖F-proj hm F‖^2 + t^2) :
    ‖proj hm F-proj hn (proj hm F)‖ ≤ t := by
  nlinarith only [pyth hn F p hp, delta hm hn h F, budget, ht, sq_nonneg ‖proj hn F-p‖]

theorem installed (hm : m ≤ m₀) (hn : n ≤ m₀) (h : n ≤ m)
    (F p : Lp A 2 μ) (hp : AEStronglyMeasurable[n] p μ) {t : ℝ} (ht : 0 ≤ t)
    (budget : ‖F-p‖^2 ≤ ‖F-proj hm F‖^2 + t^2)
    (Y z : Lp E 2 μ) (hz : AEStronglyMeasurable[n] z μ)
    {g : A → E} {L : ℝ≥0} (hg : LipschitzWith L g) :
    ‖Y-z‖^2 ≤ ‖Y-proj hm Y‖^2 +
      (‖proj hm Y-act hg (proj hm F)‖ + (L:ℝ)*t)^2 + ‖proj hn Y-z‖^2 := by
  have hh := (decode hn hg (proj hm F) (proj hm Y)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (proxyBudget hm hn h F p hp ht budget) L.coe_nonneg))
  have hh' := pow_le_pow_left₀ (norm_nonneg _) hh 2
  linarith only [hh', pyth hn Y z hz, delta hm hn h Y]

/-- One information set and one proxy predictor are fixed before all tasks.
Each z j is the given deployed output. No per-task selection of the code. -/
theorem allTasks {J : Type*} {T : J → Type*}
    [∀ j, NormedAddCommGroup (T j)] [∀ j, InnerProductSpace ℝ (T j)] [∀ j, CompleteSpace (T j)]
    (hm : m ≤ m₀) (hn : n ≤ m₀) (h : n ≤ m)
    (F p : Lp A 2 μ) (hp : AEStronglyMeasurable[n] p μ) {t : ℝ} (ht : 0 ≤ t)
    (budget : ‖F-p‖^2 ≤ ‖F-proj hm F‖^2 + t^2)
    (Y z : ∀ j, Lp (T j) 2 μ) (hz : ∀ j, AEStronglyMeasurable[n] (z j) μ)
    (g : ∀ j, A → T j) (L : J → ℝ≥0) (hg : ∀ j, LipschitzWith (L j) (g j))
    (c : J → ℝ) (test : ∀ j, ‖Y j-proj hm (Y j)‖^2 +
      (‖proj hm (Y j)-act (hg j) (proj hm F)‖ + (L j:ℝ)*t)^2 + ‖proj hn (Y j)-z j‖^2 ≤ c j) :
    ∀ j, ‖Y j-z j‖^2 ≤ c j :=
  fun j => (installed hm hn h F p hp ht budget (Y j) (z j) (hz j) (hg j)).trans (test j)

#print axioms excessSet
#print axioms excess_eq
#print axioms worstLimit
#print axioms proxyBudget
#print axioms installed
#print axioms allTasks
end PredictiveGeometry.Transfer
