import RiskA
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.MetricSpace.ThickenedIndicator
open MeasureTheory Set Metric
open scoped NNReal ENNReal
noncomputable section
namespace RiskA
variable {A E : Type*} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
  {μ : Measure A} [μ.Regular]

def boundedLip (f : A → E) := (∃ K, LipschitzWith K f) ∧ ∃ B, ∀ x, ‖f x‖ ≤ B

omit [SecondCountableTopology E] in
lemma approx_closed {s : Set A} (hs : IsCompact s) (hμ : μ s ≠ ∞) (c : E)
    {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ f : A → E, eLpNorm (f - s.indicator (fun _ => c)) 2 μ ≤ ε ∧ boundedLip f := by
  obtain ⟨η,hη,hη'⟩ :
      ∃ η : ℝ≥0, 0 < η ∧ ∀ t : Set A, μ t ≤ η → eLpNorm (t.indicator fun _ => c) 2 μ ≤ ε :=
    exists_eLpNorm_indicator_le (by norm_num) c he
  obtain ⟨V,hV,ho,_,hd⟩ := hs.isClosed.measurableSet.exists_isOpen_diff_lt hμ (ENNReal.coe_pos.mpr hη).ne'
  obtain ⟨δ,hδ,ht⟩ := hs.exists_thickening_subset_open ho hV
  let w := fun x => (thickenedIndicator hδ s x : ℝ)
  let f := fun x => w x • c
  have hle (x : A) : ‖f x‖ ≤ ‖c‖ := by
    rw [show f x = w x • c by rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast thickenedIndicator_le_one hδ s x)
  refine ⟨f,le_trans (eLpNorm_mono ?_) (hη' _ hd.le),?_,‖c‖,hle⟩
  · intro x
    by_cases hx : x ∈ s
    · have e : w x = 1 := by unfold w; rw [thickenedIndicator_one hδ s hx]; rfl
      simp [f,e,hx]
    by_cases hv : x ∈ V
    · simpa [hx,hv] using hle x
    · have hn : x ∉ thickening δ s := fun he' => hv (ht he')
      have e : w x = 0 := by unfold w; rw [thickenedIndicator_zero hδ s hn]; rfl
      simp [f,e,hx,hv]
  · have hw : LipschitzWith δ.toNNReal⁻¹ w := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      exact (lipschitzWith_thickenedIndicator hδ s).dist_le_mul x y
    exact ⟨_,(ContinuousLinearMap.toSpanSingleton ℝ c).lipschitz.comp hw⟩

theorem dense {g : A → E} (hg : MemLp g 2 μ) {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ f : A → E, eLpNorm (g-f) 2 μ ≤ ε ∧ boundedLip f := by
  apply hg.induction_dense (by norm_num) boundedLip _ _ _ he
  · intro c t ht htμ r hr
    obtain ⟨δ,hδ,hδ'⟩ := exists_Lp_half E μ 2 hr
    obtain ⟨η,hη,hη'⟩ :
        ∃ η : ℝ≥0, 0 < η ∧ ∀ s : Set A, μ s ≤ η → eLpNorm (s.indicator fun _ => c) 2 μ ≤ δ :=
      exists_eLpNorm_indicator_le (by norm_num) c hδ.ne'
    obtain ⟨s,hst,hs,hsc,hd⟩ := ht.exists_isCompact_isClosed_diff_lt htμ.ne (ENNReal.coe_pos.mpr hη).ne'
    obtain ⟨f,hf,hb⟩ := approx_closed hs ((measure_mono hst).trans_lt htμ).ne c hδ.ne'
    have hu : eLpNorm (s.indicator (fun _ => c) - t.indicator (fun _ => c)) 2 μ ≤ δ := by
      rw [← eLpNorm_neg,neg_sub,← indicator_diff hst]
      exact hη' _ hd.le
    have hfa : AEStronglyMeasurable f μ := hb.1.choose_spec.continuous.aestronglyMeasurable
    have hsa : AEStronglyMeasurable (s.indicator (fun _ => c)) μ := aestronglyMeasurable_const.indicator hsc.measurableSet
    refine ⟨f,?_,hb⟩
    simpa only [sub_add_sub_cancel] using (hδ' _ _ (hfa.sub hsa)
      (hsa.sub (aestronglyMeasurable_const.indicator ht)) hf hu).le
  · rintro f g ⟨⟨_,hf⟩,a,ha⟩ ⟨⟨_,hg'⟩,b,hb⟩
    exact ⟨⟨_,hf.add hg'⟩,a+b,fun x => (norm_add_le _ _).trans (add_le_add (ha x) (hb x))⟩
  · intro f hf
    exact hf.1.choose_spec.continuous.aestronglyMeasurable
end RiskA
#print axioms RiskA.boundedLip
#print axioms RiskA.approx_closed
#print axioms RiskA.dense
