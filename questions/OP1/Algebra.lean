import questions.Open172
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Matrix Open172
namespace OP1Proof
noncomputable section
set_option maxHeartbeats 12000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {d : ℕ}
def n (X : Mat d) := trace (Xᵀ * X)
def loss (h : ℝ) (M Z : Mat d) := h*n Z - n (M*Z)
def ip (X Y : Mat d) := trace (Xᵀ * Y)
def cost (l m k : ℝ) (U V R A B : Mat d) :=
  l • (Uᵀ * U) + m • (Vᵀ * V) + k • (Uᵀ * V - Vᵀ * U) + Rᵀ * ((A+B)*R)
def slack (h : ℝ) (R A B : Mat d) := loss h (A+B) R + loss h (A-B) R
def extra (h : ℝ) (U V R A B : Mat d) :=
  loss h (A+B) (R*Uᵀ + R*Vᵀ) + loss h (A-B) (R*Uᵀ - R*Vᵀ) +
  loss h (A+B) (R*Rᵀ) + loss h (A-B) (R*Rᵀ)
def proj (k : ℝ) (U V R B : Mat d) :=
  let Z := (2*k) • (Uᵀ*V) + Rᵀ*B*R
  n ((2*k) • V - U*Z) + n (V*Z) + n (B*R-R*Z)
def other (l m k : ℝ) (U V R A B : Mat d) :=
  4*((l-m)^2-2*k^2)*n (U*Vᵀ) + 4*k^2*n (U*Vᵀ+V*Uᵀ) + 2*proj k U V R B +
  2*n (R*Rᵀ*A-A*R*Rᵀ) + n (R*Rᵀ*B-B*R*Rᵀ)
def left (l : ℝ) (U R A : Mat d) := l • (U*Rᵀ) - U*Rᵀ*A
def mix (U V R B : Mat d) := ip (R*Uᵀ*V) (B*R)

theorem decompose (l m k h : ℝ) (U V R A B : Mat d)
    (hu : Uᵀ*U = 1-Vᵀ*V-Rᵀ*R) (ha : Aᵀ = A) (hb : Bᵀ = -B) :
    4*(l^2*trace (1 : Mat d) - n (cost l m k U V R A B) - (l^2-h)*n R -
    (l^2-m^2-2*k^2)*n V) =
    2*slack h R A B + other l m k U V R A B +
    4*(n (left l U R A)+n (left m V R A)) +
    2*(n (-(V*Rᵀ*B))+n (-(U*Rᵀ*B))) - 8*k*mix U V R B := by
  have wARrRrA : trace (A * (R * (Rᵀ * (R * (Rᵀ * (A)))))) = trace (A * (A * (R * (Rᵀ * (R * (Rᵀ)))))) := by
    have hrot : trace (A * (R * (Rᵀ * (R * (Rᵀ * (A)))))) = trace (A * (A * (R * (Rᵀ * (R * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (A * (R * (Rᵀ * (R * (Rᵀ))))) (A)
    rw [hrot]
  have wARuUr : trace (A * (R * (Uᵀ * (U * (Rᵀ))))) = trace (Rᵀ * (A * (R))) - trace (Vᵀ * (V * (Rᵀ * (A * (R))))) - trace (Rᵀ * (R * (Rᵀ * (A * (R))))) := by
    have hrot : trace (A * (R * (Uᵀ * (U * (Rᵀ))))) = trace (Uᵀ * (U * (Rᵀ * (A * (R))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (A * (R)) (Uᵀ * (U * (Rᵀ)))
    rw [hrot]
    rw [← Matrix.mul_assoc Uᵀ U, hu]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have wARuUrA : trace (A * (R * (Uᵀ * (U * (Rᵀ * (A)))))) = trace (Rᵀ * (A * (A * (R)))) - trace (Vᵀ * (V * (Rᵀ * (A * (A * (R)))))) - trace (Rᵀ * (R * (Rᵀ * (A * (A * (R)))))) := by
    have hrot : trace (A * (R * (Uᵀ * (U * (Rᵀ * (A)))))) = trace (Uᵀ * (U * (Rᵀ * (A * (A * (R)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (A * (R)) (Uᵀ * (U * (Rᵀ * (A))))
    rw [hrot]
    rw [← Matrix.mul_assoc Uᵀ U, hu]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have wARvVrA : trace (A * (R * (Vᵀ * (V * (Rᵀ * (A)))))) = trace (A * (A * (R * (Vᵀ * (V * (Rᵀ)))))) := by
    have hrot : trace (A * (R * (Vᵀ * (V * (Rᵀ * (A)))))) = trace (A * (A * (R * (Vᵀ * (V * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (A * (R * (Vᵀ * (V * (Rᵀ))))) (A)
    rw [hrot]
  have wBRrRrB : trace (B * (R * (Rᵀ * (R * (Rᵀ * (B)))))) = trace (B * (B * (R * (Rᵀ * (R * (Rᵀ)))))) := by
    have hrot : trace (B * (R * (Rᵀ * (R * (Rᵀ * (B)))))) = trace (B * (B * (R * (Rᵀ * (R * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (B * (R * (Rᵀ * (R * (Rᵀ))))) (B)
    rw [hrot]
  have wBRuUrB : trace (B * (R * (Uᵀ * (U * (Rᵀ * (B)))))) = trace (Rᵀ * (B * (B * (R)))) - trace (Vᵀ * (V * (Rᵀ * (B * (B * (R)))))) - trace (Rᵀ * (R * (Rᵀ * (B * (B * (R)))))) := by
    have hrot : trace (B * (R * (Uᵀ * (U * (Rᵀ * (B)))))) = trace (Uᵀ * (U * (Rᵀ * (B * (B * (R)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (B * (R)) (Uᵀ * (U * (Rᵀ * (B))))
    rw [hrot]
    rw [← Matrix.mul_assoc Uᵀ U, hu]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have wBRvVrB : trace (B * (R * (Vᵀ * (V * (Rᵀ * (B)))))) = trace (B * (B * (R * (Vᵀ * (V * (Rᵀ)))))) := by
    have hrot : trace (B * (R * (Vᵀ * (V * (Rᵀ * (B)))))) = trace (B * (B * (R * (Vᵀ * (V * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (B * (R * (Vᵀ * (V * (Rᵀ))))) (B)
    rw [hrot]
  have wRrAARr : trace (R * (Rᵀ * (A * (A * (R * (Rᵀ)))))) = trace (A * (A * (R * (Rᵀ * (R * (Rᵀ)))))) := by
    have hrot : trace (R * (Rᵀ * (A * (A * (R * (Rᵀ)))))) = trace (A * (A * (R * (Rᵀ * (R * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (R * (Rᵀ)) (A * (A * (R * (Rᵀ))))
    rw [hrot]
  have wRrARrA : trace (R * (Rᵀ * (A * (R * (Rᵀ * (A)))))) = trace (A * (R * (Rᵀ * (A * (R * (Rᵀ)))))) := by
    have hrot : trace (R * (Rᵀ * (A * (R * (Rᵀ * (A)))))) = trace (A * (R * (Rᵀ * (A * (R * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (R * (Rᵀ)) (A * (R * (Rᵀ * (A))))
    rw [hrot]
  have wRrBBRr : trace (R * (Rᵀ * (B * (B * (R * (Rᵀ)))))) = trace (B * (B * (R * (Rᵀ * (R * (Rᵀ)))))) := by
    have hrot : trace (R * (Rᵀ * (B * (B * (R * (Rᵀ)))))) = trace (B * (B * (R * (Rᵀ * (R * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (R * (Rᵀ)) (B * (B * (R * (Rᵀ))))
    rw [hrot]
  have wRrBRrB : trace (R * (Rᵀ * (B * (R * (Rᵀ * (B)))))) = trace (B * (R * (Rᵀ * (B * (R * (Rᵀ)))))) := by
    have hrot : trace (R * (Rᵀ * (B * (R * (Rᵀ * (B)))))) = trace (B * (R * (Rᵀ * (B * (R * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (R * (Rᵀ)) (B * (R * (Rᵀ * (B))))
    rw [hrot]
  have wRuUr : trace (R * (Uᵀ * (U * (Rᵀ)))) = trace (Rᵀ * (R)) - trace (Vᵀ * (V * (Rᵀ * (R)))) - trace (Rᵀ * (R * (Rᵀ * (R)))) := by
    have hrot : trace (R * (Uᵀ * (U * (Rᵀ)))) = trace (Uᵀ * (U * (Rᵀ * (R)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (R) (Uᵀ * (U * (Rᵀ)))
    rw [hrot]
    rw [← Matrix.mul_assoc Uᵀ U, hu]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have wRuUrA : trace (R * (Uᵀ * (U * (Rᵀ * (A))))) = trace (Rᵀ * (A * (R))) - trace (Vᵀ * (V * (Rᵀ * (A * (R))))) - trace (Rᵀ * (R * (Rᵀ * (A * (R))))) := by
    have hrot : trace (R * (Uᵀ * (U * (Rᵀ * (A))))) = trace (Uᵀ * (U * (Rᵀ * (A * (R))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (R) (Uᵀ * (U * (Rᵀ * (A))))
    rw [hrot]
    rw [← Matrix.mul_assoc Uᵀ U, hu]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have wRvVrA : trace (R * (Vᵀ * (V * (Rᵀ * (A))))) = trace (A * (R * (Vᵀ * (V * (Rᵀ))))) := by
    have hrot : trace (R * (Vᵀ * (V * (Rᵀ * (A))))) = trace (A * (R * (Vᵀ * (V * (Rᵀ))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (R * (Vᵀ * (V * (Rᵀ)))) (A)
    rw [hrot]
  have wUvVu : trace (U * (Vᵀ * (V * (Uᵀ)))) = trace (Vᵀ * (V)) - trace (Vᵀ * (V * (Vᵀ * (V)))) - trace (Rᵀ * (R * (Vᵀ * (V)))) := by
    have hrot : trace (U * (Vᵀ * (V * (Uᵀ)))) = trace (Uᵀ * (U * (Vᵀ * (V)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (U * (Vᵀ * (V))) (Uᵀ)
    rw [hrot]
    rw [← Matrix.mul_assoc Uᵀ U, hu]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have wVuUv : trace (V * (Uᵀ * (U * (Vᵀ)))) = trace (Vᵀ * (V)) - trace (Vᵀ * (V * (Vᵀ * (V)))) - trace (Rᵀ * (R * (Vᵀ * (V)))) := by
    have hrot : trace (V * (Uᵀ * (U * (Vᵀ)))) = trace (Uᵀ * (U * (Vᵀ * (V)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (V) (Uᵀ * (U * (Vᵀ)))
    rw [hrot]
    rw [← Matrix.mul_assoc Uᵀ U, hu]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have wVuVu : trace (V * (Uᵀ * (V * (Uᵀ)))) = trace (U * (Vᵀ * (U * (Vᵀ)))) := by
    conv_lhs => rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
  have wrAAR : trace (Rᵀ * (A * (A * (R)))) = trace (A * (A * (R * (Rᵀ)))) := by
    have hrot : trace (Rᵀ * (A * (A * (R)))) = trace (A * (A * (R * (Rᵀ)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ) (A * (A * (R)))
    rw [hrot]
  have wrABR : trace (Rᵀ * (A * (B * (R)))) = trace (A * (B * (R * (Rᵀ)))) := by
    have hrot : trace (Rᵀ * (A * (B * (R)))) = trace (A * (B * (R * (Rᵀ)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ) (A * (B * (R)))
    rw [hrot]
  have wrAR : trace (Rᵀ * (A * (R))) = trace (A * (R * (Rᵀ))) := by
    have hrot : trace (Rᵀ * (A * (R))) = trace (A * (R * (Rᵀ))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ) (A * (R))
    rw [hrot]
  have wrARrAR : trace (Rᵀ * (A * (R * (Rᵀ * (A * (R)))))) = trace (A * (R * (Rᵀ * (A * (R * (Rᵀ)))))) := by
    have hrot : trace (Rᵀ * (A * (R * (Rᵀ * (A * (R)))))) = trace (A * (R * (Rᵀ * (A * (R * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ) (A * (R * (Rᵀ * (A * (R)))))
    rw [hrot]
  have wrARrBR : trace (Rᵀ * (A * (R * (Rᵀ * (B * (R)))))) = 0 := by
    have hn : trace (Rᵀ * (A * (R * (Rᵀ * (B * (R)))))) = -trace (Rᵀ * (A * (R * (Rᵀ * (B * (R)))))) := by
      conv_lhs => rw [← Matrix.trace_transpose]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
      have hrot : trace (Rᵀ * (B * (R * (Rᵀ * (A * (R)))))) = trace (Rᵀ * (A * (R * (Rᵀ * (B * (R)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ * (B * (R))) (Rᵀ * (A * (R)))
      rw [hrot]
    linarith only [hn]
  have wrARuU : trace (Rᵀ * (A * (R * (Uᵀ * (U))))) = trace (Rᵀ * (A * (R))) - trace (Vᵀ * (V * (Rᵀ * (A * (R))))) - trace (Rᵀ * (R * (Rᵀ * (A * (R))))) := by
    have hrot : trace (Rᵀ * (A * (R * (Uᵀ * (U))))) = trace (Uᵀ * (U * (Rᵀ * (A * (R))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ * (A * (R))) (Uᵀ * (U))
    rw [hrot]
    rw [← Matrix.mul_assoc Uᵀ U, hu]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have wrARuV : trace (Rᵀ * (A * (R * (Uᵀ * (V))))) = trace (A * (R * (Uᵀ * (V * (Rᵀ))))) := by
    have hrot : trace (Rᵀ * (A * (R * (Uᵀ * (V))))) = trace (A * (R * (Uᵀ * (V * (Rᵀ))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ) (A * (R * (Uᵀ * (V))))
    rw [hrot]
  have wrARvU : trace (Rᵀ * (A * (R * (Vᵀ * (U))))) = trace (A * (R * (Uᵀ * (V * (Rᵀ))))) := by
    conv_lhs => rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
    have hrot : trace (Uᵀ * (V * (Rᵀ * (A * (R))))) = trace (A * (R * (Uᵀ * (V * (Rᵀ))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Uᵀ * (V * (Rᵀ))) (A * (R))
    rw [hrot]
  have wrARvV : trace (Rᵀ * (A * (R * (Vᵀ * (V))))) = trace (A * (R * (Vᵀ * (V * (Rᵀ))))) := by
    have hrot : trace (Rᵀ * (A * (R * (Vᵀ * (V))))) = trace (A * (R * (Vᵀ * (V * (Rᵀ))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ) (A * (R * (Vᵀ * (V))))
    rw [hrot]
  have wrBAR : trace (Rᵀ * (B * (A * (R)))) = -trace (A * (B * (R * (Rᵀ)))) := by
    conv_lhs => rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
    have hrot : trace (Rᵀ * (A * (B * (R)))) = trace (A * (B * (R * (Rᵀ)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ) (A * (B * (R)))
    rw [hrot]
  have wrBBR : trace (Rᵀ * (B * (B * (R)))) = trace (B * (B * (R * (Rᵀ)))) := by
    have hrot : trace (Rᵀ * (B * (B * (R)))) = trace (B * (B * (R * (Rᵀ)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ) (B * (B * (R)))
    rw [hrot]
  have wrBRrAR : trace (Rᵀ * (B * (R * (Rᵀ * (A * (R)))))) = 0 := by
    have hn : trace (Rᵀ * (B * (R * (Rᵀ * (A * (R)))))) = -trace (Rᵀ * (B * (R * (Rᵀ * (A * (R)))))) := by
      conv_lhs => rw [← Matrix.trace_transpose]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
      have hrot : trace (Rᵀ * (A * (R * (Rᵀ * (B * (R)))))) = trace (Rᵀ * (B * (R * (Rᵀ * (A * (R)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ * (A * (R))) (Rᵀ * (B * (R)))
      rw [hrot]
    linarith only [hn]
  have wrBRrBR : trace (Rᵀ * (B * (R * (Rᵀ * (B * (R)))))) = trace (B * (R * (Rᵀ * (B * (R * (Rᵀ)))))) := by
    have hrot : trace (Rᵀ * (B * (R * (Rᵀ * (B * (R)))))) = trace (B * (R * (Rᵀ * (B * (R * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ) (B * (R * (Rᵀ * (B * (R)))))
    rw [hrot]
  have wrBRrRrBR : trace (Rᵀ * (B * (R * (Rᵀ * (R * (Rᵀ * (B * (R)))))))) = trace (B * (R * (Rᵀ * (B * (R * (Rᵀ * (R * (Rᵀ)))))))) := by
    have hrot : trace (Rᵀ * (B * (R * (Rᵀ * (R * (Rᵀ * (B * (R)))))))) = trace (B * (R * (Rᵀ * (B * (R * (Rᵀ * (R * (Rᵀ)))))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ * (B * (R * (Rᵀ * (R * (Rᵀ)))))) (B * (R))
    rw [hrot]
  have wrBRrRuV : trace (Rᵀ * (B * (R * (Rᵀ * (R * (Uᵀ * (V))))))) = trace (B * (R * (Rᵀ * (R * (Uᵀ * (V * (Rᵀ))))))) := by
    have hrot : trace (Rᵀ * (B * (R * (Rᵀ * (R * (Uᵀ * (V))))))) = trace (B * (R * (Rᵀ * (R * (Uᵀ * (V * (Rᵀ))))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ) (B * (R * (Rᵀ * (R * (Uᵀ * (V))))))
    rw [hrot]
  have wrBRuU : trace (Rᵀ * (B * (R * (Uᵀ * (U))))) = trace (Rᵀ * (B * (R))) - trace (Vᵀ * (V * (Rᵀ * (B * (R))))) - trace (Rᵀ * (R * (Rᵀ * (B * (R))))) := by
    have hrot : trace (Rᵀ * (B * (R * (Uᵀ * (U))))) = trace (Uᵀ * (U * (Rᵀ * (B * (R))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ * (B * (R))) (Uᵀ * (U))
    rw [hrot]
    rw [← Matrix.mul_assoc Uᵀ U, hu]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have wrBR : trace (Rᵀ * (B * (R))) = 0 := by
    have hn : trace (Rᵀ * (B * (R))) = -trace (Rᵀ * (B * (R))) := by
      conv_lhs => rw [← Matrix.trace_transpose]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
    linarith only [hn]
  have wrBRuUrBR : trace (Rᵀ * (B * (R * (Uᵀ * (U * (Rᵀ * (B * (R)))))))) = trace (Rᵀ * (B * (R * (Rᵀ * (B * (R)))))) - trace (Vᵀ * (V * (Rᵀ * (B * (R * (Rᵀ * (B * (R)))))))) - trace (Rᵀ * (R * (Rᵀ * (B * (R * (Rᵀ * (B * (R)))))))) := by
    have hrot : trace (Rᵀ * (B * (R * (Uᵀ * (U * (Rᵀ * (B * (R)))))))) = trace (Uᵀ * (U * (Rᵀ * (B * (R * (Rᵀ * (B * (R)))))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ * (B * (R))) (Uᵀ * (U * (Rᵀ * (B * (R)))))
    rw [hrot]
    rw [← Matrix.mul_assoc Uᵀ U, hu]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have wrBRuUuV : trace (Rᵀ * (B * (R * (Uᵀ * (U * (Uᵀ * (V))))))) = trace (Uᵀ * (V * (Rᵀ * (B * (R))))) - trace (Vᵀ * (V * (Uᵀ * (V * (Rᵀ * (B * (R))))))) - trace (Rᵀ * (R * (Uᵀ * (V * (Rᵀ * (B * (R))))))) := by
    have hrot : trace (Rᵀ * (B * (R * (Uᵀ * (U * (Uᵀ * (V))))))) = trace (Uᵀ * (U * (Uᵀ * (V * (Rᵀ * (B * (R))))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ * (B * (R))) (Uᵀ * (U * (Uᵀ * (V))))
    rw [hrot]
    rw [← Matrix.mul_assoc Uᵀ U, hu]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have wrBRuV : trace (Rᵀ * (B * (R * (Uᵀ * (V))))) = trace (B * (R * (Uᵀ * (V * (Rᵀ))))) := by
    have hrot : trace (Rᵀ * (B * (R * (Uᵀ * (V))))) = trace (B * (R * (Uᵀ * (V * (Rᵀ))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ) (B * (R * (Uᵀ * (V))))
    rw [hrot]
  have wrBRvU : trace (Rᵀ * (B * (R * (Vᵀ * (U))))) = -trace (B * (R * (Uᵀ * (V * (Rᵀ))))) := by
    conv_lhs => rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
    have hrot : trace (Uᵀ * (V * (Rᵀ * (B * (R))))) = trace (B * (R * (Uᵀ * (V * (Rᵀ))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Uᵀ * (V * (Rᵀ))) (B * (R))
    rw [hrot]
  have wrBRvV : trace (Rᵀ * (B * (R * (Vᵀ * (V))))) = 0 := by
    have hn : trace (Rᵀ * (B * (R * (Vᵀ * (V))))) = -trace (Rᵀ * (B * (R * (Vᵀ * (V))))) := by
      conv_lhs => rw [← Matrix.trace_transpose]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
      have hrot : trace (Vᵀ * (V * (Rᵀ * (B * (R))))) = trace (Rᵀ * (B * (R * (Vᵀ * (V))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ * (V)) (Rᵀ * (B * (R)))
      rw [hrot]
    linarith only [hn]
  have wrBRvVrBR : trace (Rᵀ * (B * (R * (Vᵀ * (V * (Rᵀ * (B * (R)))))))) = trace (B * (R * (Rᵀ * (B * (R * (Vᵀ * (V * (Rᵀ)))))))) := by
    have hrot : trace (Rᵀ * (B * (R * (Vᵀ * (V * (Rᵀ * (B * (R)))))))) = trace (B * (R * (Rᵀ * (B * (R * (Vᵀ * (V * (Rᵀ)))))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ * (B * (R * (Vᵀ * (V * (Rᵀ)))))) (B * (R))
    rw [hrot]
  have wrBRvVuV : trace (Rᵀ * (B * (R * (Vᵀ * (V * (Uᵀ * (V))))))) = -trace (B * (R * (Vᵀ * (U * (Vᵀ * (V * (Rᵀ))))))) := by
    conv_lhs => rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
    have hrot : trace (Vᵀ * (U * (Vᵀ * (V * (Rᵀ * (B * (R))))))) = trace (B * (R * (Vᵀ * (U * (Vᵀ * (V * (Rᵀ))))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ * (U * (Vᵀ * (V * (Rᵀ))))) (B * (R))
    rw [hrot]
  have wrR : trace (Rᵀ * (R)) = trace (R * (Rᵀ)) := by
    have hrot : trace (Rᵀ * (R)) = trace (R * (Rᵀ)) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ) (R)
    rw [hrot]
  have wrRrAAR : trace (Rᵀ * (R * (Rᵀ * (A * (A * (R)))))) = trace (A * (A * (R * (Rᵀ * (R * (Rᵀ)))))) := by
    have hrot : trace (Rᵀ * (R * (Rᵀ * (A * (A * (R)))))) = trace (A * (A * (R * (Rᵀ * (R * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ * (R * (Rᵀ))) (A * (A * (R)))
    rw [hrot]
  have wrRrAR : trace (Rᵀ * (R * (Rᵀ * (A * (R))))) = trace (A * (R * (Rᵀ * (R * (Rᵀ))))) := by
    have hrot : trace (Rᵀ * (R * (Rᵀ * (A * (R))))) = trace (A * (R * (Rᵀ * (R * (Rᵀ))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ * (R * (Rᵀ))) (A * (R))
    rw [hrot]
  have wrRrBBR : trace (Rᵀ * (R * (Rᵀ * (B * (B * (R)))))) = trace (B * (B * (R * (Rᵀ * (R * (Rᵀ)))))) := by
    have hrot : trace (Rᵀ * (R * (Rᵀ * (B * (B * (R)))))) = trace (B * (B * (R * (Rᵀ * (R * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ * (R * (Rᵀ))) (B * (B * (R)))
    rw [hrot]
  have wrRrBR : trace (Rᵀ * (R * (Rᵀ * (B * (R))))) = 0 := by
    have hn : trace (Rᵀ * (R * (Rᵀ * (B * (R))))) = -trace (Rᵀ * (R * (Rᵀ * (B * (R))))) := by
      conv_lhs => rw [← Matrix.trace_transpose]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
      have hrot : trace (Rᵀ * (B * (R * (Rᵀ * (R))))) = trace (Rᵀ * (R * (Rᵀ * (B * (R))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ * (B * (R))) (Rᵀ * (R))
      rw [hrot]
    linarith only [hn]
  have wrRrBRrBR : trace (Rᵀ * (R * (Rᵀ * (B * (R * (Rᵀ * (B * (R)))))))) = trace (B * (R * (Rᵀ * (B * (R * (Rᵀ * (R * (Rᵀ)))))))) := by
    have hrot : trace (Rᵀ * (R * (Rᵀ * (B * (R * (Rᵀ * (B * (R)))))))) = trace (B * (R * (Rᵀ * (B * (R * (Rᵀ * (R * (Rᵀ)))))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ * (R * (Rᵀ))) (B * (R * (Rᵀ * (B * (R)))))
    rw [hrot]
  have wrRrR : trace (Rᵀ * (R * (Rᵀ * (R)))) = trace (R * (Rᵀ * (R * (Rᵀ)))) := by
    have hrot : trace (Rᵀ * (R * (Rᵀ * (R)))) = trace (R * (Rᵀ * (R * (Rᵀ)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ) (R * (Rᵀ * (R)))
    rw [hrot]
  have wrRuVrBR : trace (Rᵀ * (R * (Uᵀ * (V * (Rᵀ * (B * (R))))))) = trace (B * (R * (Rᵀ * (R * (Uᵀ * (V * (Rᵀ))))))) := by
    have hrot : trace (Rᵀ * (R * (Uᵀ * (V * (Rᵀ * (B * (R))))))) = trace (B * (R * (Rᵀ * (R * (Uᵀ * (V * (Rᵀ))))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ * (R * (Uᵀ * (V * (Rᵀ))))) (B * (R))
    rw [hrot]
  have wrRvV : trace (Rᵀ * (R * (Vᵀ * (V)))) = trace (R * (Vᵀ * (V * (Rᵀ)))) := by
    have hrot : trace (Rᵀ * (R * (Vᵀ * (V)))) = trace (R * (Vᵀ * (V * (Rᵀ)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ) (R * (Vᵀ * (V)))
    rw [hrot]
  have wuUrAR : trace (Uᵀ * (U * (Rᵀ * (A * (R))))) = trace (Rᵀ * (A * (R))) - trace (Vᵀ * (V * (Rᵀ * (A * (R))))) - trace (Rᵀ * (R * (Rᵀ * (A * (R))))) := by
    rw [← Matrix.mul_assoc Uᵀ U, hu]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have wuUrBR : trace (Uᵀ * (U * (Rᵀ * (B * (R))))) = trace (Rᵀ * (B * (R))) - trace (Vᵀ * (V * (Rᵀ * (B * (R))))) - trace (Rᵀ * (R * (Rᵀ * (B * (R))))) := by
    rw [← Matrix.mul_assoc Uᵀ U, hu]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have wuUuU : trace (Uᵀ * (U * (Uᵀ * (U)))) = trace (Uᵀ * (U)) - trace (Vᵀ * (V * (Uᵀ * (U)))) - trace (Rᵀ * (R * (Uᵀ * (U)))) := by
    rw [← Matrix.mul_assoc Uᵀ U, hu]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have wrRuU : trace (Rᵀ * (R * (Uᵀ * (U)))) = trace (Rᵀ * (R)) - trace (Vᵀ * (V * (Rᵀ * (R)))) - trace (Rᵀ * (R * (Rᵀ * (R)))) := by
    have hrot : trace (Rᵀ * (R * (Uᵀ * (U)))) = trace (Uᵀ * (U * (Rᵀ * (R)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ * (R)) (Uᵀ * (U))
    rw [hrot]
    rw [← Matrix.mul_assoc Uᵀ U, hu]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have wuU : trace (Uᵀ * (U)) = trace (1 : Mat d) - trace (Vᵀ * (V)) - trace (Rᵀ * (R)) := by
    rw [hu]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have wuUuV : trace (Uᵀ * (U * (Uᵀ * (V)))) = trace (Uᵀ * (V)) - trace (Vᵀ * (V * (Uᵀ * (V)))) - trace (Rᵀ * (R * (Uᵀ * (V)))) := by
    rw [← Matrix.mul_assoc Uᵀ U, hu]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have wrRuV : trace (Rᵀ * (R * (Uᵀ * (V)))) = trace (R * (Uᵀ * (V * (Rᵀ)))) := by
    have hrot : trace (Rᵀ * (R * (Uᵀ * (V)))) = trace (R * (Uᵀ * (V * (Rᵀ)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ) (R * (Uᵀ * (V)))
    rw [hrot]
  have wuUvU : trace (Uᵀ * (U * (Vᵀ * (U)))) = trace (Vᵀ * (U)) - trace (Vᵀ * (V * (Vᵀ * (U)))) - trace (Rᵀ * (R * (Vᵀ * (U)))) := by
    rw [← Matrix.mul_assoc Uᵀ U, hu]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have wrRvU : trace (Rᵀ * (R * (Vᵀ * (U)))) = trace (R * (Uᵀ * (V * (Rᵀ)))) := by
    conv_lhs => rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
    have hrot : trace (Uᵀ * (V * (Rᵀ * (R)))) = trace (R * (Uᵀ * (V * (Rᵀ)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Uᵀ * (V * (Rᵀ))) (R)
    rw [hrot]
  have wuUvV : trace (Uᵀ * (U * (Vᵀ * (V)))) = trace (Vᵀ * (V)) - trace (Vᵀ * (V * (Vᵀ * (V)))) - trace (Rᵀ * (R * (Vᵀ * (V)))) := by
    rw [← Matrix.mul_assoc Uᵀ U, hu]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have wuV : trace (Uᵀ * (V)) = trace (U * (Vᵀ)) := by
    conv_lhs => rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
    have hrot : trace (Vᵀ * (U)) = trace (U * (Vᵀ)) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ) (U)
    rw [hrot]
  have wuVrAR : trace (Uᵀ * (V * (Rᵀ * (A * (R))))) = trace (A * (R * (Uᵀ * (V * (Rᵀ))))) := by
    have hrot : trace (Uᵀ * (V * (Rᵀ * (A * (R))))) = trace (A * (R * (Uᵀ * (V * (Rᵀ))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Uᵀ * (V * (Rᵀ))) (A * (R))
    rw [hrot]
  have wuVrBR : trace (Uᵀ * (V * (Rᵀ * (B * (R))))) = trace (B * (R * (Uᵀ * (V * (Rᵀ))))) := by
    have hrot : trace (Uᵀ * (V * (Rᵀ * (B * (R))))) = trace (B * (R * (Uᵀ * (V * (Rᵀ))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Uᵀ * (V * (Rᵀ))) (B * (R))
    rw [hrot]
  have wuVuU : trace (Uᵀ * (V * (Uᵀ * (U)))) = trace (Uᵀ * (V)) - trace (Vᵀ * (V * (Uᵀ * (V)))) - trace (Rᵀ * (R * (Uᵀ * (V)))) := by
    have hrot : trace (Uᵀ * (V * (Uᵀ * (U)))) = trace (Uᵀ * (U * (Uᵀ * (V)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Uᵀ * (V)) (Uᵀ * (U))
    rw [hrot]
    rw [← Matrix.mul_assoc Uᵀ U, hu]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have wuVuV : trace (Uᵀ * (V * (Uᵀ * (V)))) = trace (U * (Vᵀ * (U * (Vᵀ)))) := by
    conv_lhs => rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
    have hrot : trace (Vᵀ * (U * (Vᵀ * (U)))) = trace (U * (Vᵀ * (U * (Vᵀ)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ) (U * (Vᵀ * (U)))
    rw [hrot]
  have wuVvU : trace (Uᵀ * (V * (Vᵀ * (U)))) = trace (U * (Uᵀ * (V * (Vᵀ)))) := by
    have hrot : trace (Uᵀ * (V * (Vᵀ * (U)))) = trace (U * (Uᵀ * (V * (Vᵀ)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Uᵀ * (V * (Vᵀ))) (U)
    rw [hrot]
  have wuVvV : trace (Uᵀ * (V * (Vᵀ * (V)))) = trace (U * (Vᵀ * (V * (Vᵀ)))) := by
    conv_lhs => rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
    have hrot : trace (Vᵀ * (V * (Vᵀ * (U)))) = trace (U * (Vᵀ * (V * (Vᵀ)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ * (V * (Vᵀ))) (U)
    rw [hrot]
  have wvU : trace (Vᵀ * (U)) = trace (U * (Vᵀ)) := by
    have hrot : trace (Vᵀ * (U)) = trace (U * (Vᵀ)) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ) (U)
    rw [hrot]
  have wvUrAR : trace (Vᵀ * (U * (Rᵀ * (A * (R))))) = trace (A * (R * (Uᵀ * (V * (Rᵀ))))) := by
    conv_lhs => rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
    have hrot : trace (Rᵀ * (A * (R * (Uᵀ * (V))))) = trace (A * (R * (Uᵀ * (V * (Rᵀ))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ) (A * (R * (Uᵀ * (V))))
    rw [hrot]
  have wvUrBR : trace (Vᵀ * (U * (Rᵀ * (B * (R))))) = -trace (B * (R * (Uᵀ * (V * (Rᵀ))))) := by
    conv_lhs => rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
    have hrot : trace (Rᵀ * (B * (R * (Uᵀ * (V))))) = trace (B * (R * (Uᵀ * (V * (Rᵀ))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ) (B * (R * (Uᵀ * (V))))
    rw [hrot]
  have wvUrRrBR : trace (Vᵀ * (U * (Rᵀ * (R * (Rᵀ * (B * (R))))))) = -trace (B * (R * (Rᵀ * (R * (Uᵀ * (V * (Rᵀ))))))) := by
    conv_lhs => rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
    have hrot : trace (Rᵀ * (B * (R * (Rᵀ * (R * (Uᵀ * (V))))))) = trace (B * (R * (Rᵀ * (R * (Uᵀ * (V * (Rᵀ))))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ) (B * (R * (Rᵀ * (R * (Uᵀ * (V))))))
    rw [hrot]
  have wvUrRuV : trace (Vᵀ * (U * (Rᵀ * (R * (Uᵀ * (V)))))) = trace (R * (Uᵀ * (V * (Vᵀ * (U * (Rᵀ)))))) := by
    have hrot : trace (Vᵀ * (U * (Rᵀ * (R * (Uᵀ * (V)))))) = trace (R * (Uᵀ * (V * (Vᵀ * (U * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ * (U * (Rᵀ))) (R * (Uᵀ * (V)))
    rw [hrot]
  have wvUuU : trace (Vᵀ * (U * (Uᵀ * (U)))) = trace (Vᵀ * (U)) - trace (Vᵀ * (V * (Vᵀ * (U)))) - trace (Rᵀ * (R * (Vᵀ * (U)))) := by
    have hrot : trace (Vᵀ * (U * (Uᵀ * (U)))) = trace (Uᵀ * (U * (Vᵀ * (U)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ * (U)) (Uᵀ * (U))
    rw [hrot]
    rw [← Matrix.mul_assoc Uᵀ U, hu]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have wvUuUrBR : trace (Vᵀ * (U * (Uᵀ * (U * (Rᵀ * (B * (R))))))) = trace (Rᵀ * (B * (R * (Vᵀ * (U))))) - trace (Vᵀ * (V * (Rᵀ * (B * (R * (Vᵀ * (U))))))) - trace (Rᵀ * (R * (Rᵀ * (B * (R * (Vᵀ * (U))))))) := by
    have hrot : trace (Vᵀ * (U * (Uᵀ * (U * (Rᵀ * (B * (R))))))) = trace (Uᵀ * (U * (Rᵀ * (B * (R * (Vᵀ * (U))))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ * (U)) (Uᵀ * (U * (Rᵀ * (B * (R)))))
    rw [hrot]
    rw [← Matrix.mul_assoc Uᵀ U, hu]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have wrRrBRvU : trace (Rᵀ * (R * (Rᵀ * (B * (R * (Vᵀ * (U))))))) = -trace (B * (R * (Rᵀ * (R * (Uᵀ * (V * (Rᵀ))))))) := by
    conv_lhs => rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
    have hrot : trace (Uᵀ * (V * (Rᵀ * (B * (R * (Rᵀ * (R))))))) = trace (B * (R * (Rᵀ * (R * (Uᵀ * (V * (Rᵀ))))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Uᵀ * (V * (Rᵀ))) (B * (R * (Rᵀ * (R))))
    rw [hrot]
  have wvUuUuV : trace (Vᵀ * (U * (Uᵀ * (U * (Uᵀ * (V)))))) = trace (Uᵀ * (V * (Vᵀ * (U)))) - trace (Vᵀ * (V * (Uᵀ * (V * (Vᵀ * (U)))))) - trace (Rᵀ * (R * (Uᵀ * (V * (Vᵀ * (U)))))) := by
    have hrot : trace (Vᵀ * (U * (Uᵀ * (U * (Uᵀ * (V)))))) = trace (Uᵀ * (U * (Uᵀ * (V * (Vᵀ * (U)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ * (U)) (Uᵀ * (U * (Uᵀ * (V))))
    rw [hrot]
    rw [← Matrix.mul_assoc Uᵀ U, hu]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have wrRuVvU : trace (Rᵀ * (R * (Uᵀ * (V * (Vᵀ * (U)))))) = trace (R * (Uᵀ * (V * (Vᵀ * (U * (Rᵀ)))))) := by
    have hrot : trace (Rᵀ * (R * (Uᵀ * (V * (Vᵀ * (U)))))) = trace (R * (Uᵀ * (V * (Vᵀ * (U * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ) (R * (Uᵀ * (V * (Vᵀ * (U)))))
    rw [hrot]
  have wvUuV : trace (Vᵀ * (U * (Uᵀ * (V)))) = trace (U * (Uᵀ * (V * (Vᵀ)))) := by
    have hrot : trace (Vᵀ * (U * (Uᵀ * (V)))) = trace (U * (Uᵀ * (V * (Vᵀ)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ) (U * (Uᵀ * (V)))
    rw [hrot]
  have wvUvU : trace (Vᵀ * (U * (Vᵀ * (U)))) = trace (U * (Vᵀ * (U * (Vᵀ)))) := by
    have hrot : trace (Vᵀ * (U * (Vᵀ * (U)))) = trace (U * (Vᵀ * (U * (Vᵀ)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ) (U * (Vᵀ * (U)))
    rw [hrot]
  have wvUvV : trace (Vᵀ * (U * (Vᵀ * (V)))) = trace (U * (Vᵀ * (V * (Vᵀ)))) := by
    have hrot : trace (Vᵀ * (U * (Vᵀ * (V)))) = trace (U * (Vᵀ * (V * (Vᵀ)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ) (U * (Vᵀ * (V)))
    rw [hrot]
  have wvUvVrBR : trace (Vᵀ * (U * (Vᵀ * (V * (Rᵀ * (B * (R))))))) = trace (B * (R * (Vᵀ * (U * (Vᵀ * (V * (Rᵀ))))))) := by
    have hrot : trace (Vᵀ * (U * (Vᵀ * (V * (Rᵀ * (B * (R))))))) = trace (B * (R * (Vᵀ * (U * (Vᵀ * (V * (Rᵀ))))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ * (U * (Vᵀ * (V * (Rᵀ))))) (B * (R))
    rw [hrot]
  have wvUvVuV : trace (Vᵀ * (U * (Vᵀ * (V * (Uᵀ * (V)))))) = trace (U * (Vᵀ * (V * (Uᵀ * (V * (Vᵀ)))))) := by
    have hrot : trace (Vᵀ * (U * (Vᵀ * (V * (Uᵀ * (V)))))) = trace (U * (Vᵀ * (V * (Uᵀ * (V * (Vᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ) (U * (Vᵀ * (V * (Uᵀ * (V)))))
    rw [hrot]
  have wvV : trace (Vᵀ * (V)) = trace (V * (Vᵀ)) := by
    have hrot : trace (Vᵀ * (V)) = trace (V * (Vᵀ)) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ) (V)
    rw [hrot]
  have wvVrAAR : trace (Vᵀ * (V * (Rᵀ * (A * (A * (R)))))) = trace (A * (A * (R * (Vᵀ * (V * (Rᵀ)))))) := by
    have hrot : trace (Vᵀ * (V * (Rᵀ * (A * (A * (R)))))) = trace (A * (A * (R * (Vᵀ * (V * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ * (V * (Rᵀ))) (A * (A * (R)))
    rw [hrot]
  have wvVrAR : trace (Vᵀ * (V * (Rᵀ * (A * (R))))) = trace (A * (R * (Vᵀ * (V * (Rᵀ))))) := by
    have hrot : trace (Vᵀ * (V * (Rᵀ * (A * (R))))) = trace (A * (R * (Vᵀ * (V * (Rᵀ))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ * (V * (Rᵀ))) (A * (R))
    rw [hrot]
  have wvVrBBR : trace (Vᵀ * (V * (Rᵀ * (B * (B * (R)))))) = trace (B * (B * (R * (Vᵀ * (V * (Rᵀ)))))) := by
    have hrot : trace (Vᵀ * (V * (Rᵀ * (B * (B * (R)))))) = trace (B * (B * (R * (Vᵀ * (V * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ * (V * (Rᵀ))) (B * (B * (R)))
    rw [hrot]
  have wvVrBR : trace (Vᵀ * (V * (Rᵀ * (B * (R))))) = 0 := by
    have hn : trace (Vᵀ * (V * (Rᵀ * (B * (R))))) = -trace (Vᵀ * (V * (Rᵀ * (B * (R))))) := by
      conv_lhs => rw [← Matrix.trace_transpose]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
      have hrot : trace (Rᵀ * (B * (R * (Vᵀ * (V))))) = trace (Vᵀ * (V * (Rᵀ * (B * (R))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ * (B * (R))) (Vᵀ * (V))
      rw [hrot]
    linarith only [hn]
  have wvVrBRrBR : trace (Vᵀ * (V * (Rᵀ * (B * (R * (Rᵀ * (B * (R)))))))) = trace (B * (R * (Rᵀ * (B * (R * (Vᵀ * (V * (Rᵀ)))))))) := by
    have hrot : trace (Vᵀ * (V * (Rᵀ * (B * (R * (Rᵀ * (B * (R)))))))) = trace (B * (R * (Rᵀ * (B * (R * (Vᵀ * (V * (Rᵀ)))))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ * (V * (Rᵀ))) (B * (R * (Rᵀ * (B * (R)))))
    rw [hrot]
  have wvVrBRvU : trace (Vᵀ * (V * (Rᵀ * (B * (R * (Vᵀ * (U))))))) = trace (B * (R * (Vᵀ * (U * (Vᵀ * (V * (Rᵀ))))))) := by
    have hrot : trace (Vᵀ * (V * (Rᵀ * (B * (R * (Vᵀ * (U))))))) = trace (B * (R * (Vᵀ * (U * (Vᵀ * (V * (Rᵀ))))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ * (V * (Rᵀ))) (B * (R * (Vᵀ * (U))))
    rw [hrot]
  have wvVrR : trace (Vᵀ * (V * (Rᵀ * (R)))) = trace (R * (Vᵀ * (V * (Rᵀ)))) := by
    have hrot : trace (Vᵀ * (V * (Rᵀ * (R)))) = trace (R * (Vᵀ * (V * (Rᵀ)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ * (V * (Rᵀ))) (R)
    rw [hrot]
  have wvVuU : trace (Vᵀ * (V * (Uᵀ * (U)))) = trace (Vᵀ * (V)) - trace (Vᵀ * (V * (Vᵀ * (V)))) - trace (Rᵀ * (R * (Vᵀ * (V)))) := by
    have hrot : trace (Vᵀ * (V * (Uᵀ * (U)))) = trace (Uᵀ * (U * (Vᵀ * (V)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ * (V)) (Uᵀ * (U))
    rw [hrot]
    rw [← Matrix.mul_assoc Uᵀ U, hu]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have wvVuV : trace (Vᵀ * (V * (Uᵀ * (V)))) = trace (U * (Vᵀ * (V * (Vᵀ)))) := by
    conv_lhs => rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
    have hrot : trace (Vᵀ * (U * (Vᵀ * (V)))) = trace (U * (Vᵀ * (V * (Vᵀ)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ) (U * (Vᵀ * (V)))
    rw [hrot]
  have wvVuVrBR : trace (Vᵀ * (V * (Uᵀ * (V * (Rᵀ * (B * (R))))))) = -trace (B * (R * (Vᵀ * (U * (Vᵀ * (V * (Rᵀ))))))) := by
    conv_lhs => rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
    have hrot : trace (Rᵀ * (B * (R * (Vᵀ * (U * (Vᵀ * (V))))))) = trace (B * (R * (Vᵀ * (U * (Vᵀ * (V * (Rᵀ))))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ) (B * (R * (Vᵀ * (U * (Vᵀ * (V))))))
    rw [hrot]
  have wvVuVvU : trace (Vᵀ * (V * (Uᵀ * (V * (Vᵀ * (U)))))) = trace (U * (Vᵀ * (V * (Uᵀ * (V * (Vᵀ)))))) := by
    have hrot : trace (Vᵀ * (V * (Uᵀ * (V * (Vᵀ * (U)))))) = trace (U * (Vᵀ * (V * (Uᵀ * (V * (Vᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ * (V * (Uᵀ * (V * (Vᵀ))))) (U)
    rw [hrot]
  have wvVvU : trace (Vᵀ * (V * (Vᵀ * (U)))) = trace (U * (Vᵀ * (V * (Vᵀ)))) := by
    have hrot : trace (Vᵀ * (V * (Vᵀ * (U)))) = trace (U * (Vᵀ * (V * (Vᵀ)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ * (V * (Vᵀ))) (U)
    rw [hrot]
  have wvVvV : trace (Vᵀ * (V * (Vᵀ * (V)))) = trace (V * (Vᵀ * (V * (Vᵀ)))) := by
    have hrot : trace (Vᵀ * (V * (Vᵀ * (V)))) = trace (V * (Vᵀ * (V * (Vᵀ)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ) (V * (Vᵀ * (V)))
    rw [hrot]
  simp only [cost, n, ip, mix, left, other, proj, slack, extra, loss,
    Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_neg,
    Matrix.transpose_transpose, Matrix.transpose_smul, ha, hb, Matrix.mul_assoc,
    Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul, neg_neg]
  simp only [wARrRrA, wARuUr, wARuUrA, wARvVrA, wBRrRrB, wBRuUrB, wBRvVrB, wRrAARr, wRrARrA, wRrBBRr, wRrBRrB, wRuUr, wRuUrA, wRvVrA, wUvVu, wVuUv, wVuVu, wrAAR, wrABR, wrAR, wrARrAR, wrARrBR, wrARuU, wrARuV, wrARvU, wrARvV, wrBAR, wrBBR, wrBRrAR, wrBRrBR, wrBRrRrBR, wrBRrRuV, wrBRuU, wrBR, wrBRuUrBR, wrBRuUuV, wrBRuV, wrBRvU, wrBRvV, wrBRvVrBR, wrBRvVuV, wrR, wrRrAAR, wrRrAR, wrRrBBR, wrRrBR, wrRrBRrBR, wrRrR, wrRuVrBR, wrRvV, wuUrAR, wuUrBR, wuUuU, wrRuU, wuU, wuUuV, wrRuV, wuUvU, wrRvU, wuUvV, wuV, wuVrAR, wuVrBR, wuVuU, wuVuV, wuVvU, wuVvV, wvU, wvUrAR, wvUrBR, wvUrRrBR, wvUrRuV, wvUuU, wvUuUrBR, wrRrBRvU, wvUuUuV, wrRuVvU, wvUuV, wvUvU, wvUvV, wvUvVrBR, wvUvVuV, wvV, wvVrAAR, wvVrAR, wvVrBBR, wvVrBR, wvVrBRrBR, wvVrBRvU, wvVrR, wvVuU, wvVuV, wvVuVrBR, wvVuVvU, wvVvU, wvVvV]
  ring

theorem correction (l m h : ℝ) (U V R A B : Mat d)
    (hu : Uᵀ*U = 1-Vᵀ*V-Rᵀ*R) (ha : Aᵀ = A) (hb : Bᵀ = -B) :
    extra h U V R A B = slack h R A B +
    4*(ip (left l U R A) (-(V*Rᵀ*B)) + ip (left m V R A) (-(U*Rᵀ*B))) -
    4*(l-m)*mix U V R B := by
  have wARuVrB : trace (A * (R * (Uᵀ * (V * (Rᵀ * (B)))))) = -trace (A * (B * (R * (Vᵀ * (U * (Rᵀ)))))) := by
    conv_lhs => rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
    have hrot : trace (B * (R * (Vᵀ * (U * (Rᵀ * (A)))))) = trace (A * (B * (R * (Vᵀ * (U * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (B * (R * (Vᵀ * (U * (Rᵀ))))) (A)
    rw [hrot]
  have wARvUrB : trace (A * (R * (Vᵀ * (U * (Rᵀ * (B)))))) = -trace (A * (B * (R * (Uᵀ * (V * (Rᵀ)))))) := by
    conv_lhs => rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
    have hrot : trace (B * (R * (Uᵀ * (V * (Rᵀ * (A)))))) = trace (A * (B * (R * (Uᵀ * (V * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (B * (R * (Uᵀ * (V * (Rᵀ))))) (A)
    rw [hrot]
  have wRrAARr : trace (R * (Rᵀ * (A * (A * (R * (Rᵀ)))))) = trace (A * (A * (R * (Rᵀ * (R * (Rᵀ)))))) := by
    have hrot : trace (R * (Rᵀ * (A * (A * (R * (Rᵀ)))))) = trace (A * (A * (R * (Rᵀ * (R * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (R * (Rᵀ)) (A * (A * (R * (Rᵀ))))
    rw [hrot]
  have wRrABRr : trace (R * (Rᵀ * (A * (B * (R * (Rᵀ)))))) = trace (A * (B * (R * (Rᵀ * (R * (Rᵀ)))))) := by
    have hrot : trace (R * (Rᵀ * (A * (B * (R * (Rᵀ)))))) = trace (A * (B * (R * (Rᵀ * (R * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (R * (Rᵀ)) (A * (B * (R * (Rᵀ))))
    rw [hrot]
  have wRrBARr : trace (R * (Rᵀ * (B * (A * (R * (Rᵀ)))))) = -trace (A * (B * (R * (Rᵀ * (R * (Rᵀ)))))) := by
    conv_lhs => rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
    have hrot : trace (R * (Rᵀ * (A * (B * (R * (Rᵀ)))))) = trace (A * (B * (R * (Rᵀ * (R * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (R * (Rᵀ)) (A * (B * (R * (Rᵀ))))
    rw [hrot]
  have wRrBBRr : trace (R * (Rᵀ * (B * (B * (R * (Rᵀ)))))) = trace (B * (B * (R * (Rᵀ * (R * (Rᵀ)))))) := by
    have hrot : trace (R * (Rᵀ * (B * (B * (R * (Rᵀ)))))) = trace (B * (B * (R * (Rᵀ * (R * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (R * (Rᵀ)) (B * (B * (R * (Rᵀ))))
    rw [hrot]
  have wRuVrB : trace (R * (Uᵀ * (V * (Rᵀ * (B))))) = trace (B * (R * (Uᵀ * (V * (Rᵀ))))) := by
    have hrot : trace (R * (Uᵀ * (V * (Rᵀ * (B))))) = trace (B * (R * (Uᵀ * (V * (Rᵀ))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (R * (Uᵀ * (V * (Rᵀ)))) (B)
    rw [hrot]
  have wRvUrB : trace (R * (Vᵀ * (U * (Rᵀ * (B))))) = -trace (B * (R * (Uᵀ * (V * (Rᵀ))))) := by
    conv_lhs => rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
  have wUrAARu : trace (U * (Rᵀ * (A * (A * (R * (Uᵀ)))))) = trace (Rᵀ * (A * (A * (R)))) - trace (Vᵀ * (V * (Rᵀ * (A * (A * (R)))))) - trace (Rᵀ * (R * (Rᵀ * (A * (A * (R)))))) := by
    have hrot : trace (U * (Rᵀ * (A * (A * (R * (Uᵀ)))))) = trace (Uᵀ * (U * (Rᵀ * (A * (A * (R)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (U * (Rᵀ * (A * (A * (R))))) (Uᵀ)
    rw [hrot]
    rw [← Matrix.mul_assoc Uᵀ U, hu]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have wUrAARv : trace (U * (Rᵀ * (A * (A * (R * (Vᵀ)))))) = trace (A * (A * (R * (Uᵀ * (V * (Rᵀ)))))) := by
    conv_lhs => rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
    have hrot : trace (V * (Rᵀ * (A * (A * (R * (Uᵀ)))))) = trace (A * (A * (R * (Uᵀ * (V * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (V * (Rᵀ)) (A * (A * (R * (Uᵀ))))
    rw [hrot]
  have wUrABRu : trace (U * (Rᵀ * (A * (B * (R * (Uᵀ)))))) = trace (Rᵀ * (A * (B * (R)))) - trace (Vᵀ * (V * (Rᵀ * (A * (B * (R)))))) - trace (Rᵀ * (R * (Rᵀ * (A * (B * (R)))))) := by
    have hrot : trace (U * (Rᵀ * (A * (B * (R * (Uᵀ)))))) = trace (Uᵀ * (U * (Rᵀ * (A * (B * (R)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (U * (Rᵀ * (A * (B * (R))))) (Uᵀ)
    rw [hrot]
    rw [← Matrix.mul_assoc Uᵀ U, hu]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have wUrABRv : trace (U * (Rᵀ * (A * (B * (R * (Vᵀ)))))) = trace (A * (B * (R * (Vᵀ * (U * (Rᵀ)))))) := by
    have hrot : trace (U * (Rᵀ * (A * (B * (R * (Vᵀ)))))) = trace (A * (B * (R * (Vᵀ * (U * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (U * (Rᵀ)) (A * (B * (R * (Vᵀ))))
    rw [hrot]
  have wUrBARu : trace (U * (Rᵀ * (B * (A * (R * (Uᵀ)))))) = trace (Rᵀ * (B * (A * (R)))) - trace (Vᵀ * (V * (Rᵀ * (B * (A * (R)))))) - trace (Rᵀ * (R * (Rᵀ * (B * (A * (R)))))) := by
    have hrot : trace (U * (Rᵀ * (B * (A * (R * (Uᵀ)))))) = trace (Uᵀ * (U * (Rᵀ * (B * (A * (R)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (U * (Rᵀ * (B * (A * (R))))) (Uᵀ)
    rw [hrot]
    rw [← Matrix.mul_assoc Uᵀ U, hu]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have wUrBARv : trace (U * (Rᵀ * (B * (A * (R * (Vᵀ)))))) = -trace (A * (B * (R * (Uᵀ * (V * (Rᵀ)))))) := by
    conv_lhs => rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
    have hrot : trace (V * (Rᵀ * (A * (B * (R * (Uᵀ)))))) = trace (A * (B * (R * (Uᵀ * (V * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (V * (Rᵀ)) (A * (B * (R * (Uᵀ))))
    rw [hrot]
  have wUrBBRu : trace (U * (Rᵀ * (B * (B * (R * (Uᵀ)))))) = trace (Rᵀ * (B * (B * (R)))) - trace (Vᵀ * (V * (Rᵀ * (B * (B * (R)))))) - trace (Rᵀ * (R * (Rᵀ * (B * (B * (R)))))) := by
    have hrot : trace (U * (Rᵀ * (B * (B * (R * (Uᵀ)))))) = trace (Uᵀ * (U * (Rᵀ * (B * (B * (R)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (U * (Rᵀ * (B * (B * (R))))) (Uᵀ)
    rw [hrot]
    rw [← Matrix.mul_assoc Uᵀ U, hu]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have wUrBBRv : trace (U * (Rᵀ * (B * (B * (R * (Vᵀ)))))) = trace (B * (B * (R * (Uᵀ * (V * (Rᵀ)))))) := by
    conv_lhs => rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
    have hrot : trace (V * (Rᵀ * (B * (B * (R * (Uᵀ)))))) = trace (B * (B * (R * (Uᵀ * (V * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (V * (Rᵀ)) (B * (B * (R * (Uᵀ))))
    rw [hrot]
  have wUrRu : trace (U * (Rᵀ * (R * (Uᵀ)))) = trace (Rᵀ * (R)) - trace (Vᵀ * (V * (Rᵀ * (R)))) - trace (Rᵀ * (R * (Rᵀ * (R)))) := by
    have hrot : trace (U * (Rᵀ * (R * (Uᵀ)))) = trace (Uᵀ * (U * (Rᵀ * (R)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (U * (Rᵀ * (R))) (Uᵀ)
    rw [hrot]
    rw [← Matrix.mul_assoc Uᵀ U, hu]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have wUrRv : trace (U * (Rᵀ * (R * (Vᵀ)))) = trace (R * (Uᵀ * (V * (Rᵀ)))) := by
    conv_lhs => rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
    have hrot : trace (V * (Rᵀ * (R * (Uᵀ)))) = trace (R * (Uᵀ * (V * (Rᵀ)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (V * (Rᵀ)) (R * (Uᵀ))
    rw [hrot]
  have wVrAARu : trace (V * (Rᵀ * (A * (A * (R * (Uᵀ)))))) = trace (A * (A * (R * (Uᵀ * (V * (Rᵀ)))))) := by
    have hrot : trace (V * (Rᵀ * (A * (A * (R * (Uᵀ)))))) = trace (A * (A * (R * (Uᵀ * (V * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (V * (Rᵀ)) (A * (A * (R * (Uᵀ))))
    rw [hrot]
  have wVrAARv : trace (V * (Rᵀ * (A * (A * (R * (Vᵀ)))))) = trace (A * (A * (R * (Vᵀ * (V * (Rᵀ)))))) := by
    have hrot : trace (V * (Rᵀ * (A * (A * (R * (Vᵀ)))))) = trace (A * (A * (R * (Vᵀ * (V * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (V * (Rᵀ)) (A * (A * (R * (Vᵀ))))
    rw [hrot]
  have wVrABRu : trace (V * (Rᵀ * (A * (B * (R * (Uᵀ)))))) = trace (A * (B * (R * (Uᵀ * (V * (Rᵀ)))))) := by
    have hrot : trace (V * (Rᵀ * (A * (B * (R * (Uᵀ)))))) = trace (A * (B * (R * (Uᵀ * (V * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (V * (Rᵀ)) (A * (B * (R * (Uᵀ))))
    rw [hrot]
  have wVrABRv : trace (V * (Rᵀ * (A * (B * (R * (Vᵀ)))))) = trace (A * (B * (R * (Vᵀ * (V * (Rᵀ)))))) := by
    have hrot : trace (V * (Rᵀ * (A * (B * (R * (Vᵀ)))))) = trace (A * (B * (R * (Vᵀ * (V * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (V * (Rᵀ)) (A * (B * (R * (Vᵀ))))
    rw [hrot]
  have wVrBARu : trace (V * (Rᵀ * (B * (A * (R * (Uᵀ)))))) = -trace (A * (B * (R * (Vᵀ * (U * (Rᵀ)))))) := by
    conv_lhs => rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
    have hrot : trace (U * (Rᵀ * (A * (B * (R * (Vᵀ)))))) = trace (A * (B * (R * (Vᵀ * (U * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (U * (Rᵀ)) (A * (B * (R * (Vᵀ))))
    rw [hrot]
  have wVrBARv : trace (V * (Rᵀ * (B * (A * (R * (Vᵀ)))))) = -trace (A * (B * (R * (Vᵀ * (V * (Rᵀ)))))) := by
    conv_lhs => rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
    have hrot : trace (V * (Rᵀ * (A * (B * (R * (Vᵀ)))))) = trace (A * (B * (R * (Vᵀ * (V * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (V * (Rᵀ)) (A * (B * (R * (Vᵀ))))
    rw [hrot]
  have wVrBBRu : trace (V * (Rᵀ * (B * (B * (R * (Uᵀ)))))) = trace (B * (B * (R * (Uᵀ * (V * (Rᵀ)))))) := by
    have hrot : trace (V * (Rᵀ * (B * (B * (R * (Uᵀ)))))) = trace (B * (B * (R * (Uᵀ * (V * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (V * (Rᵀ)) (B * (B * (R * (Uᵀ))))
    rw [hrot]
  have wVrBBRv : trace (V * (Rᵀ * (B * (B * (R * (Vᵀ)))))) = trace (B * (B * (R * (Vᵀ * (V * (Rᵀ)))))) := by
    have hrot : trace (V * (Rᵀ * (B * (B * (R * (Vᵀ)))))) = trace (B * (B * (R * (Vᵀ * (V * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (V * (Rᵀ)) (B * (B * (R * (Vᵀ))))
    rw [hrot]
  have wVrRu : trace (V * (Rᵀ * (R * (Uᵀ)))) = trace (R * (Uᵀ * (V * (Rᵀ)))) := by
    have hrot : trace (V * (Rᵀ * (R * (Uᵀ)))) = trace (R * (Uᵀ * (V * (Rᵀ)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (V * (Rᵀ)) (R * (Uᵀ))
    rw [hrot]
  have wVrRv : trace (V * (Rᵀ * (R * (Vᵀ)))) = trace (R * (Vᵀ * (V * (Rᵀ)))) := by
    have hrot : trace (V * (Rᵀ * (R * (Vᵀ)))) = trace (R * (Vᵀ * (V * (Rᵀ)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (V * (Rᵀ)) (R * (Vᵀ))
    rw [hrot]
  have wrAAR : trace (Rᵀ * (A * (A * (R)))) = trace (A * (A * (R * (Rᵀ)))) := by
    have hrot : trace (Rᵀ * (A * (A * (R)))) = trace (A * (A * (R * (Rᵀ)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ) (A * (A * (R)))
    rw [hrot]
  have wrABR : trace (Rᵀ * (A * (B * (R)))) = trace (A * (B * (R * (Rᵀ)))) := by
    have hrot : trace (Rᵀ * (A * (B * (R)))) = trace (A * (B * (R * (Rᵀ)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ) (A * (B * (R)))
    rw [hrot]
  have wrBAR : trace (Rᵀ * (B * (A * (R)))) = -trace (A * (B * (R * (Rᵀ)))) := by
    conv_lhs => rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
    have hrot : trace (Rᵀ * (A * (B * (R)))) = trace (A * (B * (R * (Rᵀ)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ) (A * (B * (R)))
    rw [hrot]
  have wrBBR : trace (Rᵀ * (B * (B * (R)))) = trace (B * (B * (R * (Rᵀ)))) := by
    have hrot : trace (Rᵀ * (B * (B * (R)))) = trace (B * (B * (R * (Rᵀ)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ) (B * (B * (R)))
    rw [hrot]
  have wrR : trace (Rᵀ * (R)) = trace (R * (Rᵀ)) := by
    have hrot : trace (Rᵀ * (R)) = trace (R * (Rᵀ)) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ) (R)
    rw [hrot]
  have wrRrAAR : trace (Rᵀ * (R * (Rᵀ * (A * (A * (R)))))) = trace (A * (A * (R * (Rᵀ * (R * (Rᵀ)))))) := by
    have hrot : trace (Rᵀ * (R * (Rᵀ * (A * (A * (R)))))) = trace (A * (A * (R * (Rᵀ * (R * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ * (R * (Rᵀ))) (A * (A * (R)))
    rw [hrot]
  have wrRrABR : trace (Rᵀ * (R * (Rᵀ * (A * (B * (R)))))) = trace (A * (B * (R * (Rᵀ * (R * (Rᵀ)))))) := by
    have hrot : trace (Rᵀ * (R * (Rᵀ * (A * (B * (R)))))) = trace (A * (B * (R * (Rᵀ * (R * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ * (R * (Rᵀ))) (A * (B * (R)))
    rw [hrot]
  have wrRrBAR : trace (Rᵀ * (R * (Rᵀ * (B * (A * (R)))))) = -trace (A * (B * (R * (Rᵀ * (R * (Rᵀ)))))) := by
    conv_lhs => rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
    have hrot : trace (Rᵀ * (A * (B * (R * (Rᵀ * (R)))))) = trace (A * (B * (R * (Rᵀ * (R * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ) (A * (B * (R * (Rᵀ * (R)))))
    rw [hrot]
  have wrRrBBR : trace (Rᵀ * (R * (Rᵀ * (B * (B * (R)))))) = trace (B * (B * (R * (Rᵀ * (R * (Rᵀ)))))) := by
    have hrot : trace (Rᵀ * (R * (Rᵀ * (B * (B * (R)))))) = trace (B * (B * (R * (Rᵀ * (R * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ * (R * (Rᵀ))) (B * (B * (R)))
    rw [hrot]
  have wrRrR : trace (Rᵀ * (R * (Rᵀ * (R)))) = trace (R * (Rᵀ * (R * (Rᵀ)))) := by
    have hrot : trace (Rᵀ * (R * (Rᵀ * (R)))) = trace (R * (Rᵀ * (R * (Rᵀ)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ) (R * (Rᵀ * (R)))
    rw [hrot]
  have wvUrBR : trace (Vᵀ * (U * (Rᵀ * (B * (R))))) = -trace (B * (R * (Uᵀ * (V * (Rᵀ))))) := by
    conv_lhs => rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
    have hrot : trace (Rᵀ * (B * (R * (Uᵀ * (V))))) = trace (B * (R * (Uᵀ * (V * (Rᵀ))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ) (B * (R * (Uᵀ * (V))))
    rw [hrot]
  have wvVrAAR : trace (Vᵀ * (V * (Rᵀ * (A * (A * (R)))))) = trace (A * (A * (R * (Vᵀ * (V * (Rᵀ)))))) := by
    have hrot : trace (Vᵀ * (V * (Rᵀ * (A * (A * (R)))))) = trace (A * (A * (R * (Vᵀ * (V * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ * (V * (Rᵀ))) (A * (A * (R)))
    rw [hrot]
  have wvVrABR : trace (Vᵀ * (V * (Rᵀ * (A * (B * (R)))))) = trace (A * (B * (R * (Vᵀ * (V * (Rᵀ)))))) := by
    have hrot : trace (Vᵀ * (V * (Rᵀ * (A * (B * (R)))))) = trace (A * (B * (R * (Vᵀ * (V * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ * (V * (Rᵀ))) (A * (B * (R)))
    rw [hrot]
  have wvVrBAR : trace (Vᵀ * (V * (Rᵀ * (B * (A * (R)))))) = -trace (A * (B * (R * (Vᵀ * (V * (Rᵀ)))))) := by
    conv_lhs => rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, hb, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Matrix.mul_assoc]
    have hrot : trace (Rᵀ * (A * (B * (R * (Vᵀ * (V)))))) = trace (A * (B * (R * (Vᵀ * (V * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Rᵀ) (A * (B * (R * (Vᵀ * (V)))))
    rw [hrot]
  have wvVrBBR : trace (Vᵀ * (V * (Rᵀ * (B * (B * (R)))))) = trace (B * (B * (R * (Vᵀ * (V * (Rᵀ)))))) := by
    have hrot : trace (Vᵀ * (V * (Rᵀ * (B * (B * (R)))))) = trace (B * (B * (R * (Vᵀ * (V * (Rᵀ)))))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ * (V * (Rᵀ))) (B * (B * (R)))
    rw [hrot]
  have wvVrR : trace (Vᵀ * (V * (Rᵀ * (R)))) = trace (R * (Vᵀ * (V * (Rᵀ)))) := by
    have hrot : trace (Vᵀ * (V * (Rᵀ * (R)))) = trace (R * (Vᵀ * (V * (Rᵀ)))) := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Vᵀ * (V * (Rᵀ))) (R)
    rw [hrot]
  simp only [cost, n, ip, mix, left, other, proj, slack, extra, loss,
    Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_neg,
    Matrix.transpose_transpose, Matrix.transpose_smul, ha, hb, Matrix.mul_assoc,
    Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul, neg_neg]
  simp only [wARuVrB, wARvUrB, wRrAARr, wRrABRr, wRrBARr, wRrBBRr, wRuVrB, wRvUrB, wUrAARu, wUrAARv, wUrABRu, wUrABRv, wUrBARu, wUrBARv, wUrBBRu, wUrBBRv, wUrRu, wUrRv, wVrAARu, wVrAARv, wVrABRu, wVrABRv, wVrBARu, wVrBARv, wVrBBRu, wVrBBRv, wVrRu, wVrRv, wrAAR, wrABR, wrBAR, wrBBR, wrR, wrRrAAR, wrRrABR, wrRrBAR, wrRrBBR, wrRrR, wvUrBR, wvVrAAR, wvVrABR, wvVrBAR, wvVrBBR, wvVrR]
  ring

end
end OP1Proof
