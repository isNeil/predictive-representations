import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Paper I, discussion. All costs and scores are for a fixed decision interface.
   No empirical, causal identification, or planning accuracy assumption is inferred here. -/
namespace PredictiveGeometry.PaperI
variable {A : Type*}

def Contrast (s C : A → ℝ) (w d : ℝ) : Prop :=
  ∀ a b, |(s a - s b) - w * (C a - C b)| ≤ d

theorem shift (s C : A → ℝ) (w d k : ℝ) :
    Contrast (fun a => s a + k) C w d ↔ Contrast s C w d := by
  simp only [Contrast, add_sub_add_right_eq_sub]

theorem regret {s C : A → ℝ} {w d e : ℝ} (p : A)
    (hd : Contrast s C w d) (h : ∀ a, s p ≤ s a + e) (a : A) :
    w * (C p - C a) ≤ d + e := by
  linarith only [(abs_le.mp (hd p a)).1, h a]

theorem strictChoice {s C : A → ℝ} {w d e : ℝ} {p a : A}
    (hd : Contrast s C w d) (h : ∀ b, s p ≤ s b + e)
    (gap : ∀ b, b ≠ a → d + e < w * (C b - C a)) : p = a := by
  by_contra hne
  exact (not_lt.mpr (regret p hd h a)) (gap p hne)

theorem tieBoundary {w g : ℝ} (hw : 0 < w) (hg : 0 < g) :
    ∃ s C : Bool → ℝ, Contrast s C w (w * g) ∧
      (∀ a, s true ≤ s a + 0) ∧ C false < C true ∧
      w * (C true - C false) = w * g := by
  have h := (mul_pos hw hg).le
  refine ⟨fun _ => 0, fun a => if a then g else 0, ?_, ?_, ?_, ?_⟩
  · intro a b
    apply abs_le.mpr
    cases a <;> cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      constructor <;> linarith
  · intro a
    simp
  · simpa using hg
  · simp

theorem opposed {s C₁ C₂ : A → ℝ} {w d g : ℝ} {a b : A}
    (hw : 0 < w) (h₁ : Contrast s C₁ w d) (h₂ : Contrast s C₂ w d)
    (h : C₁ a + g ≤ C₁ b) (k : C₂ b + g ≤ C₂ a) :
    w * g ≤ d := by
  have h' := mul_le_mul_of_nonneg_left h hw.le
  have k' := mul_le_mul_of_nonneg_left k hw.le
  linarith only [h', k', (abs_le.mp (h₁ b a)).1, (abs_le.mp (h₂ a b)).1]

theorem transfer {s C E : A → ℝ} {w d r : ℝ} (hw : 0 < w)
    (hd : Contrast s E w d) (hr : ∀ a, |C a - E a| ≤ r) :
    Contrast s C w (d + 2 * w * r) := by
  intro a b
  have ha := abs_le.mp (hr a)
  have hb := abs_le.mp (hr b)
  have ha₁ := mul_le_mul_of_nonneg_left ha.1 hw.le
  have ha₂ := mul_le_mul_of_nonneg_left ha.2 hw.le
  have hb₁ := mul_le_mul_of_nonneg_left hb.1 hw.le
  have hb₂ := mul_le_mul_of_nonneg_left hb.2 hw.le
  have m := abs_le.mp (hd a b)
  apply abs_le.mpr
  constructor <;> linarith only [ha₁, ha₂, hb₁, hb₂, m.1, m.2]

#print axioms shift
#print axioms regret
#print axioms strictChoice
#print axioms tieBoundary
#print axioms opposed
#print axioms transfer
end PredictiveGeometry.PaperI

