import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
noncomputable section
namespace JNext
open Finset

theorem splitWorld {a b : ℝ} (hb : 0 < b) (ha : b < a) (hu : a < 1)
    (i j : ℕ) (hn : 0 < i+j) :
    (a^i*b^j)^2 ≤ if j=0 then a^2 else b^2 := by
  have h0 := hb.trans ha
  split_ifs with h
  · rw [h,pow_zero,mul_one]
    apply pow_le_pow_left₀ (pow_nonneg h0.le _)
    simpa using pow_le_pow_of_le_one h0.le hu.le (by omega : 1 ≤ i)
  have hq : b^j ≤ b := by simpa using pow_le_pow_of_le_one hb.le (ha.trans hu).le (by omega : 1≤j)
  exact pow_le_pow_left₀ (by positivity) ((mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ h0.le hu.le)).trans hq) _

theorem splitScore {I : Type*} (k p : I → ℝ) (bg : I → Prop) [DecidablePred bg]
    (a b h d s : ℝ) (hp : ∀ i,0 ≤ p i)
    (hk : ∀ i,k i ≤ if bg i then a^2 else b^2)
    (hm : HasSum p d) (hh : HasSum (fun i => if bg i then 0 else p i) h)
    (hs : HasSum (fun i => k i*p i) s) :
    s ≤ a^2*(d-h)+b^2*h := by
  refine hasSum_le ?_ hs (((hm.sub hh).mul_left (a^2)).add (hh.mul_left (b^2)))
  intro i
  have he := mul_le_mul_of_nonneg_right (hk i) (hp i)
  by_cases h : bg i <;> simpa [h] using he

theorem growingWitness {E : Type*} (D : E → ℝ) (C : E → Prop) (lo hi : ℝ)
    (hl : ∀ z,C z → lo ≤ D z) (z : E) (hz : C z) (he : D z=hi) :
    lo ≤ sInf (D '' {x | C x}) ∧ sInf (D '' {x | C x}) ≤ hi := by
  have hx : hi ∈ D '' {x | C x} := ⟨z,hz,he⟩
  have h : lo ∈ lowerBounds (D '' {x | C x}) := by
    rintro _ ⟨w,hw,rfl⟩
    exact hl w hw
  exact ⟨le_csInf ⟨hi,hx⟩ h,csInf_le ⟨lo,h⟩ hx⟩

end JNext
#print axioms JNext.splitWorld
#print axioms JNext.splitScore
#print axioms JNext.growingWitness
