import DecodeA
import Mathlib.Tactic.FieldSimp
noncomputable section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology
namespace RiskA
variable {Ω A E : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem decode_inf (hm : m ≤ m₀) (a : Lp A 2 μ) (b : Lp E 2 μ) :
    ‖b-proj hm b‖ ≤ sInf {r | ∃ (g : A → E) (K : ℝ≥0) (hg : LipschitzWith K g),
      r = ‖b-act hg a‖ + (K:ℝ)*‖a-proj hm a‖} := by
  apply le_csInf
  · exact ⟨_,fun _ => 0,0,LipschitzWith.const _,rfl⟩
  · rintro _ ⟨g,K,hg,rfl⟩
    exact decode hm hg a b

def band (C : Set (Set.Iic m₀)) (a : Lp A 2 μ) (b : Lp E 2 μ) (e : ℝ) :=
  {r : ℝ | ∃ n ∈ C, ‖a-proj n.property a‖^2 ≤ e ∧ r = ‖b-proj n.property b‖^2}

variable [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [SecondCountableTopology E] {V : Ω → A}

theorem endpoint (hv : Measurable V) [(μ.map V).Regular] (a : Lp A 2 μ)
    (ha : ⇑a =ᵐ[μ] V) (b : Lp E 2 μ)
    (C : Set (Set.Iic m₀)) (hc : ⟨_,hv.comap_le⟩ ∈ C) :
    let B := fun e => sSup (band C a b e)
    B 0 = ‖b-proj hv.comap_le b‖^2 ∧
    Tendsto B (𝓝[>] (0:ℝ)) (𝓝 (‖b-proj hv.comap_le b‖^2)) := by
  let r := ‖b-proj hv.comap_le b‖
  have hr : 0 ≤ r := norm_nonneg _
  have hz : ‖a-proj hv.comap_le a‖^2 = 0 :=
    (zero_iff hv a).mpr ⟨id, stronglyMeasurable_id,ha⟩
  have hw (e : ℝ) (he : 0 ≤ e) : r^2 ∈ band C a b e := ⟨_,hc,hz.trans_le he,rfl⟩
  have low (e : ℝ) (he : 0 ≤ e) : r^2 ≤ sSup (band C a b e) := by
    refine le_csSup ⟨‖b-0‖^2,?_⟩ (hw e he)
    rintro _ ⟨n,_,_,rfl⟩
    have hm : AEStronglyMeasurable[n.val] ⇑(0 : Lp E 2 μ) μ :=
      aestronglyMeasurable_const.congr (Lp.coeFn_zero E 2 μ).symm
    exact pow_le_pow_left₀ (norm_nonneg _) (best n.property b _ hm) _
  have up (u : ℝ) (hu : r^2 < u) :
      ∃ ε : ℝ, 0 < ε ∧ ∀ e : ℝ, 0 ≤ e → e ≤ ε → sSup (band C a b e) < u := by
    have hp : r < √u := (Real.lt_sqrt hr).mpr hu
    let δ := (√u-r)/2
    have hd : 0 < δ := by unfold δ; linarith only [hp]
    obtain ⟨ε,hε,he⟩ := uniform hv a ha b hd
    refine ⟨ε,hε,fun e h h' => lt_of_le_of_lt (b := (r+δ)^2) (csSup_le ⟨_,hw e h⟩ ?_) ?_⟩
    · rintro _ ⟨n,_,h₁,rfl⟩
      exact pow_le_pow_left₀ (norm_nonneg _) (he n (h₁.trans h')) 2
    · change (r+δ)^2 < u
      exact (Real.lt_sqrt (add_nonneg hr hd.le)).mp (by unfold δ; linarith only [hp])
  dsimp only
  constructor
  · apply le_antisymm _ (low 0 le_rfl)
    by_contra! hu
    obtain ⟨ε,hε,h⟩ := up _ hu
    exact (lt_irrefl _) (h 0 le_rfl hε.le)
  · apply tendsto_order.2
    constructor
    · intro l hl
      filter_upwards [self_mem_nhdsWithin] with e he
      exact hl.trans_le (low e (le_of_lt he))
    · intro u hu
      obtain ⟨ε,hε,h⟩ := up u hu
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)] with e he he'
      exact h e (le_of_lt he) (le_of_lt he')
end RiskA
#print axioms RiskA.decode_inf
#print axioms RiskA.band
#print axioms RiskA.endpoint
