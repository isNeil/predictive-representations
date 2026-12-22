import RiskA
noncomputable section
open MeasureTheory
namespace ReadA
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem square (hs : μ.map (fun x => -x) = μ)
    (h4 : Integrable (fun x => x^4) μ)
    (hvar : ¬ ∃ c : ℝ, ∀ᵐ x ∂μ, |x| = c) :
    let a := ∫ x, x^2 ∂μ
    let r := ∫ x, (x^2-a)^2 ∂μ
    0 < r ∧
    IsLeast (Set.range fun p : ℝ × ℝ => ∫ x, (x^2-(p.1*x+p.2))^2 ∂μ) r ∧
    IsLeast {t : ℝ | ∃ g : ℝ → ℝ, Measurable g ∧ MemLp g 2 μ ∧
      t = ∫ x, (x^2-g x)^2 ∂μ} 0 := by
  intro a r
  have h2 : MemLp (fun x : ℝ => x^2) 2 μ := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    simp only [← pow_mul]
    exact h4
  have hi := h2.integrable (by norm_num)
  have hx : MemLp (fun x : ℝ => x) 2 μ :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr hi
  have he := h2.sub (memLp_const a)
  have hp : Integrable (fun x => (x^2-a)^2) μ := he.integrable_sq
  have hpos : 0 < r := by
    have hn : 0 ≤ r := integral_nonneg fun _ => sq_nonneg _
    by_contra! h
    have hz := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (x^2-a)) hp).mp (le_antisymm h hn)
    apply hvar
    refine ⟨√a,?_⟩
    filter_upwards [hz] with x he'
    have e : x^2-a = 0 := sq_eq_zero_iff.mp he'
    rw [← sub_eq_zero.mp e,Real.sqrt_sq_eq_abs]
  refine ⟨hpos,⟨⟨(0,a),by simp [r]⟩,?_⟩,⟨⟨fun x => x^2,by fun_prop,h2,by simp⟩,?_⟩⟩
  · rintro _ ⟨⟨u,v⟩,rfl⟩
    have hc : Integrable (fun x => (x^2-a)*x) μ := he.integrable_mul hx
    have hec : (∫ x, (x^2-a)*x ∂μ) = 0 := by
      have e := integral_map (μ := μ) (f := fun x => (x^2-a)*x) measurable_neg.aemeasurable (by fun_prop)
      rw [hs] at e
      simp only [neg_sq,mul_neg,integral_neg] at e
      linarith
    have he0 : (∫ x, x^2-a ∂μ)=0 := by rw [integral_sub hi (integrable_const _)]; simp [a]
    have hv : MemLp (fun x => u*x+(v-a)) 2 μ :=
      (hx.const_mul u).add (memLp_const (v-a))
    have he0' : Integrable (fun x => x^2-a) μ := hi.sub (integrable_const a)
    have hh : Integrable (fun x => (x^2-a)^2+(u*x+(v-a))^2) μ := hp.add hv.integrable_sq
    have hi' : Integrable (fun x => (x^2-a)*u*x + (x^2-a)*(v-a)) μ := by
      simp_rw [show ∀ x : ℝ, (x^2-a)*u*x=(x^2-a)*x*u from fun x => by ring]
      exact (hc.mul_const _).add (he0'.mul_const _)
    have hz : (∫ x, ((x^2-a)*u*x + (x^2-a)*(v-a)) ∂μ) = 0 := by
      simp_rw [show ∀ x : ℝ, (x^2-a)*u*x=(x^2-a)*x*u from fun x => by ring]
      rw [integral_add (hc.mul_const _) (he0'.mul_const _),
        integral_mul_const,integral_mul_const,hec,he0]
      ring
    have eq (x : ℝ) : (x^2-(u*x+v))^2 =
        (x^2-a)^2+(u*x+(v-a))^2-2*((x^2-a)*u*x+(x^2-a)*(v-a)) := by ring
    dsimp only
    simp_rw [eq]
    rw [integral_sub hh (hi'.const_mul 2),integral_add hp hv.integrable_sq,
      integral_const_mul,hz,mul_zero,sub_zero]
    exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
  · rintro _ ⟨g,_,_,rfl⟩
    exact integral_nonneg fun _ => sq_nonneg _
end ReadA
#print axioms ReadA.square
