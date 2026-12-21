import formal.Floor
namespace HP
open Pilot
noncomputable section

def heat (x v : ℝ) : ℝ :=
  x^6 + 15*x^4*v + 45*x^2*v^2 + 15*v^3

theorem heat_step (x a v : ℝ) (hv : 0 ≤ v) :
    (heat (x+a) v + heat (x-a) v)/2 ≤ heat x (a^2+v) := by
  have h : heat x (a^2+v) - (heat (x+a) v + heat (x-a) v)/2 =
      a^4*(30*x^2 + 30*v + 14*a^2) := by unfold heat; ring
  apply sub_nonneg.mp
  rw [h]
  positivity

theorem sixth (xs : List ℝ) (x : ℝ) :
    avg xs (fun y => y^6) x ≤ heat x (energy xs) := by
  induction xs generalizing x with
  | nil => simp [avg,energy,heat]
  | cons a xs ih =>
    rw [avg,energy]
    exact (div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)).trans
      (heat_step _ _ _ (energy_nonneg _))

theorem avg_scale (xs : List ℝ) (f : ℝ → ℝ) (r x : ℝ) :
    avg xs (fun y => r*f y) x = r*avg xs f x := by
  induction xs generalizing x with
  | nil => rfl
  | cons a xs ih => rw [avg,avg,ih,ih];ring

theorem symmetric_sixth (xs : List ℝ) (t : ℝ) (ht : 0 ≤ t) :
    2*t^6*avg xs (win t) 0 ≤ 15*(energy xs)^3 := by
  have h (x : ℝ) : t^6*(win t x + win t (-x)) ≤ x^6 := by
    unfold win
    split <;> split
    · linarith
    · rw [add_zero,mul_one]
      exact pow_le_pow_left₀ ht (by linarith) _
    · rw [zero_add,mul_one,show x^6=(-x)^6 by ring]
      exact pow_le_pow_left₀ ht (by linarith) _
    · simp [show (0:ℝ) ≤ x^6 by positivity]
  have h' := (avg_mono xs _ _ h 0).trans (sixth xs 0)
  rw [avg_scale,avg_add,avg_neg,neg_zero] at h'
  unfold heat at h'
  linarith

theorem compare16 : Comparison 16 (1/512) := by
  intro xs t ht he
  rcases ht.eq_or_lt with hz|hp
  · obtain ⟨b,hb,_,be,ha⟩ := sortedCopy xs
    rw [← ha,avgLeSum b hb.2]
    · norm_num
    · have cs := cauchy b
      have h0 : energy b = 0 := by linarith [energy_nonneg xs, congrArg (fun z : ℝ => z^2) hz]
      rw [h0,mul_zero] at cs
      nlinarith
  have hh := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 16)
    (energy_nonneg xs)) he 3
  apply le_of_mul_le_mul_left _ (show 0 < 2*t^6 by positivity)
  linarith only [symmetric_sixth xs t ht, hh, pow_nonneg (energy_nonneg xs) 3]

theorem pay_far {xs : List ℝ} (ho : Sorted xs) (r g : ℝ) (hr : 0 ≤ r) (hg : r ≤ g)
    (gap : 17*(energy xs+r^2/4) ≤ (g-r/2)^2) :
    256*avg xs (win g) 0 ≤ avg xs (ge r) 0 := by
  have h := loss_gain xs g r 16 (1/512) (by norm_num) (by norm_num) hr hg
    (by linarith) ho.1 ho.2 compare16
  linarith
end
end HP
