import DenseA
noncomputable section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology
namespace RiskA
variable {Ω A E : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : A → E} {K : ℝ≥0}

omit [InnerProductSpace ℝ A] [InnerProductSpace ℝ E] [CompleteSpace A] [CompleteSpace E] in
lemma lip_mem (hg : LipschitzWith K g) (a : Lp A 2 μ) : MemLp (g ∘ ⇑a) 2 μ := by
  have hl : LipschitzWith K (fun u => g u - g 0) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa using hg.dist_le_mul x y
  have hh := (hl.comp_memLp (sub_self _) (Lp.memLp a)).add (memLp_const (g 0))
  change MemLp (fun x => g (a x) - g 0 + g 0) 2 μ at hh
  simpa using hh

def act (hg : LipschitzWith K g) (a : Lp A 2 μ) : Lp E 2 μ := (lip_mem hg a).toLp _

omit [InnerProductSpace ℝ A] [InnerProductSpace ℝ E] [CompleteSpace A] [CompleteSpace E] in
lemma act_le (hg : LipschitzWith K g) (a a' : Lp A 2 μ) :
    ‖act hg a - act hg a'‖ ≤ (K : ℝ) * ‖a-a'‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (act hg a) (act hg a'),Lp.coeFn_sub a a',
    (lip_mem hg a).coeFn_toLp,(lip_mem hg a').coeFn_toLp] with ω h h' u v
  rw [h,h',Pi.sub_apply,Pi.sub_apply,act,act,u,v]
  exact hg.norm_sub_le _ _

theorem decode (hm : m ≤ m₀) (hg : LipschitzWith K g) (a : Lp A 2 μ) (b : Lp E 2 μ) :
    ‖b-proj hm b‖ ≤ ‖b-act hg a‖ + (K : ℝ)*‖a-proj hm a‖ := by
  have h : AEStronglyMeasurable[m] ⇑(act hg (proj hm a)) μ :=
    (hg.continuous.comp_aestronglyMeasurable (visible hm a)).congr (lip_mem hg _).coeFn_toLp.symm
  exact (best hm b _ h).trans ((norm_sub_le_norm_sub_add_norm_sub b (act hg a) _).trans
    (add_le_add le_rfl (act_le hg a _)))

variable [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology E]
    {V : Ω → A}

omit [CompleteSpace A] [InnerProductSpace ℝ A] in
lemma approx (hv : Measurable V) [(μ.map V).Regular] (a : Lp A 2 μ)
    (ha : ⇑a =ᵐ[μ] V) (b : Lp E 2 μ) {δ : ℝ} (hd : 0 < δ) :
    ∃ (g : A → E) (K : ℝ≥0) (hg : LipschitzWith K g),
      ‖proj hv.comap_le b-act hg a‖ ≤ δ := by
  obtain ⟨w,hw,he⟩ := realized hv b
  have hi : MemLp w 2 (μ.map V) :=
    (memLp_map_measure_iff hw.aestronglyMeasurable hv.aemeasurable).mpr ((Lp.memLp _).ae_eq he)
  obtain ⟨f,hf,⟨K,hk⟩,_⟩ := dense hi (ENNReal.ofReal_pos.mpr hd).ne'
  refine ⟨f,K,hk,?_⟩
  have eq : ⇑(proj hv.comap_le b-act hk a) =ᵐ[μ] (w-f) ∘ V := by
    filter_upwards [Lp.coeFn_sub (proj hv.comap_le b) (act hk a),he,ha,(lip_mem hk a).coeFn_toLp]
      with ω h h' h'' h'''
    rw [h,Pi.sub_apply,h',act,h''',Function.comp_apply,Function.comp_apply,h'']
    rfl
  rw [eLpNorm_map_measure (hw.sub hk.continuous.stronglyMeasurable).aestronglyMeasurable hv.aemeasurable] at hf
  rw [Lp.norm_def,eLpNorm_congr_ae eq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hf).trans (le_of_eq (ENNReal.toReal_ofReal hd.le))

theorem uniform (hv : Measurable V) [(μ.map V).Regular] (a : Lp A 2 μ)
    (ha : ⇑a =ᵐ[μ] V) (b : Lp E 2 μ) {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : Set.Iic m₀, ‖a-proj n.property a‖^2 ≤ ε →
      ‖b-proj n.property b‖ ≤ ‖b-proj hv.comap_le b‖ + δ := by
  obtain ⟨g,K,hg,he⟩ := approx hv a ha b (half_pos hd)
  let t := δ/(2*((K : ℝ)+1))
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t^2,sq_pos_of_pos ht,fun n h => ?_⟩
  have hn := n.property
  have h' : ‖a-proj hn a‖ ≤ t := by nlinarith only [h,ht]
  have et : t * (2*((K:ℝ)+1)) = δ := div_mul_cancel₀ _ (by positivity)
  linarith only [decode hn hg a b, norm_sub_le_norm_sub_add_norm_sub b (proj hv.comap_le b)
    (act hg a), he, et, ht, mul_le_mul_of_nonneg_left h' K.coe_nonneg]
end RiskA
#print axioms RiskA.lip_mem
#print axioms RiskA.act
#print axioms RiskA.act_le
#print axioms RiskA.decode
#print axioms RiskA.approx
#print axioms RiskA.uniform
