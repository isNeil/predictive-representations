import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Matrix.Mul

/- Paper I, OP1 and OP2, specification v1. These are propositions to
   investigate. No proof of either proposition is declared here. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Open172

abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
variable {d : ℕ}

def gap (a b c : ℝ) := Real.sqrt (a^2 + (b-c)^2)
def top (a b c : ℝ) := (a + gap a b c)/2
def strip (a b c s : ℝ) : Prop :=
  0 < c ∧ c < b ∧ c ≤ a ∧ 0 ≤ s ∧ s < 1 ∧
  (∀ x y : ℝ, (a*x + b*y)^2 + (c*x)^2 ≤ s^2 * (x^2+y^2)) ∧
  2*((b+c)/2)^2 < a*gap a b c ∧
  s^2 < top a b c ∧ (top a b c)^2 ≤ 2*s^4

def sqF (X : Mat d) : ℝ := ∑ i, ∑ j, (X i j)^2
def gram (U V : Mat d) : Mat d := U.transpose * V
def valid (s : ℝ) (U V R H : Mat d) : Prop :=
  gram U U + gram V V + gram R R = 1 ∧
  ∀ x : Vec d, (∑ i, (∑ j, H i j * x j)^2) ≤ s^4 * ∑ i, (x i)^2

def compression (a b c : ℝ) (U V R H : Mat d) : Mat d :=
  (top a b c) • gram U U + ((a-gap a b c)/2) • gram V V +
  ((b+c)/2) • (gram U V - gram V U) + gram R (H * R)

def uniformBound (a b c s r : ℝ) (d : ℕ) : Prop :=
  ∀ U V R H : Mat d, valid s U V R H →
    sqF (compression a b c U V R H) + r*(sqF V + sqF R) ≤
    (d : ℝ)*(top a b c)^2

def CompressionGap : Prop :=
  forall a b c s : Real, strip a b c s ->
    Exists fun r : Real => 0 < r /\
      forall d : Nat, 0 < d -> uniformBound a b c s r d

/- OP2. The first index selects A, B, the two innovations, or G.
   The product measure is over individual scalar coordinates. -/
abbrev Draw (d : ℕ) := Fin 5 × Fin d → ℝ
def law (d : ℕ) : Measure (Draw d) :=
  Measure.pi (fun _ : Fin 5 × Fin d => gaussianReal 0 1)

def block (w : Draw d) (k : Fin 5) : Vec d := fun j => w (k,j)
def future (r : ℝ) (x y : Vec d) : Vec d :=
  fun j => r * x j + Real.sqrt (1-r^2) * y j

abbrev Code (d : ℕ) := Vec d × Vec d → Vec d
abbrev Heads (d : ℕ) := Vec d → Fin d → Bool
def now (f : Code d) (w : Draw d) : Vec d := f (block w 0, block w 1)
def task (b : ℝ) (w : Draw d) : Vec d := future b (block w 1) (block w 3)
def later (a b : ℝ) (f : Code d) (w : Draw d) : Vec d :=
  f (future a (block w 0) (block w 2), task b w)
def deployed (s : ℝ) (f : Code d) (w : Draw d) : Vec d :=
  fun j => now f w j + s * block w 4 j

def white (f : Code d) : Prop :=
  Measurable f ∧
  (∀ i, Integrable (fun w => now f w i) (law d) ∧
    (∫ w, now f w i ∂(law d)) = 0) ∧
  (∀ i j, Integrable (fun w => now f w i * now f w j) (law d) ∧
    (∫ w, now f w i * now f w j ∂(law d)) = if i = j then 1 else 0)

def pass (b t s : ℝ) (f : Code d) (h : Heads d) : Prop :=
  Measurable h ∧ ∀ j : Fin d, 1/2 + t ≤
    ((law d) {w | h (deployed s f w) j = true ↔ 0 ≤ task b w j}).toReal

def loss (a b : ℝ) (f : Code d) (M : Mat d) (w : Draw d) : ℝ :=
  ∑ i, (later a b f w i - ∑ j, M i j * now f w j)^2

def price (a b t : ℝ) (d : ℕ) (s e : ℝ) : Prop :=
  ∃ (f : Code d) (M : Mat d) (h : Heads d),
    white f ∧ pass b t s f h ∧ Integrable (loss a b f M) (law d) ∧
    e = (∫ w, loss a b f M w ∂(law d)) / (d : ℝ) - (1-a^2)

def regime (a b t : ℝ) : Prop :=
  0 < b ∧ b < a ∧ a < 1 ∧ 0 < t ∧ t < Real.arcsin b / Real.pi

def window (a b t L eta : ℝ) : Prop :=
  ∃ (n : ℕ) (r : ℝ), 0 < r ∧
    ∀ (d : ℕ), 0 < d → n ≤ d → ∀ s : ℝ, 0 < s → s < r →
      (∀ e, price a b t d s e → (L-eta)*s^2 ≤ e) ∧
      (∃ e, price a b t d s e ∧ e ≤ (L+eta)*s^2)

def JointPrice : Prop :=
  forall a b t : Real, regime a b t ->
    Exists fun L : Real => 0 < L /\
      forall eta : Real, 0 < eta -> window a b t L eta

#check CompressionGap
#check JointPrice
#print axioms CompressionGap
#print axioms JointPrice
end Open172
