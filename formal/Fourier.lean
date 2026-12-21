import formal.Powers
namespace HP
open Pilot
noncomputable section

theorem both_small (t x : ℝ) (ht : 0 ≤ t) : both t x ≤ 1 := by
  unfold both win
  split <;> split <;> linarith

theorem remote (xs : List ℝ) (r : ℝ) (he : energy xs = 1)
    (hr : 0 ≤ r) (hs : 48 ≤ r^2) :
    avg xs (both r) 0 ≤ 1/1000000000 := by
  have u (x : ℝ) : 48^14 * both r x ≤ x^(2*14) := by
    by_cases h : r < |x|
    · apply (mul_le_mul_of_nonneg_left (both_small r x hr) (by norm_num : (0:ℝ) ≤ 48^14)).trans
      rw [mul_one,pow_mul]
      have w := pow_le_pow_left₀ hr h.le 2
      rw [sq_abs] at w
      exact pow_le_pow_left₀ (by norm_num) (hs.trans w) _
    · have v := abs_le.mp (le_of_not_gt h)
      rw [both,win,win,if_neg (not_lt.mpr v.2),if_neg (by linarith [v.1]),add_zero,mul_zero]
      rw [pow_mul];exact pow_nonneg (sq_nonneg x) _
  have h := (avg_mono xs _ _ u 0).trans (moment xs 14)
  rw [avg_scale,he,one_pow,mul_one,show oddFactor 14 = 213458046676875 by decide] at h
  norm_num at h
  linarith

def Harmonics (terms : List (ℝ × (ℝ → ℝ))) : Prop :=
  ∀ p ∈ terms, p.2 0 = 1 ∧ ∀ x b, p.2 (x+b) + p.2 (x-b) = 2 * p.2 x * p.2 b

def Price (a : List ℝ) (terms : List (ℝ × (ℝ → ℝ))) : ℝ :=
  (terms.map (fun p => p.1 * prod a p.2)).sum

theorem harmonic_bound (xs : List ℝ) (t r c : ℝ)
    (he : energy xs = 1) (ht : 0 ≤ t) (hr : 0 ≤ r) (hs : 48 ≤ r^2)
    (terms : List (ℝ × (ℝ → ℝ))) (h : Harmonics terms)
    (pos : ∀ x, 0 ≤ synth terms x)
    (band : ∀ x, t < |x| → |x| ≤ r → 1 ≤ synth terms x)
    (budget : Price xs terms + 1/1000000000 ≤ 2*c) :
    avg xs (win t) 0 ≤ c := by
  have point (x : ℝ) : both t x - both r x ≤ synth terms x := by
    by_cases hx : r < |x|
    · have hit : 1 ≤ both r x := by
        unfold both win
        rcases lt_abs.mp hx with hl|hl <;> simp only [if_pos hl] <;> split <;> norm_num
      exact le_trans (by linarith [both_small t x ht] : both t x - both r x ≤ 0) (pos x)
    · by_cases w : t < |x|
      · have q : 0 ≤ both r x := add_nonneg (win_nonneg _ _) (win_nonneg _ _)
        exact le_trans (by linarith [both_small t x ht] : both t x - both r x ≤ 1)
          (band x w (le_of_not_gt hx))
      · have v := abs_le.mp (le_of_not_gt w)
        have q : 0 ≤ both r x := add_nonneg (win_nonneg _ _) (win_nonneg _ _)
        apply le_trans _ (pos x)
        rw [both,win,win,if_neg (not_lt.mpr v.2),if_neg (by linarith [v.1])]
        linarith
  have h' := majorant xs terms _ point h
  have split : (fun x => both t x - both r x) =
      fun x => both t x + (-1) * both r x := by funext;ring
  rw [split,avg_add,avg_scale,show both t = fun x => win t x + win t (-x) from rfl,
      avg_add,avg_neg,neg_zero] at h'
  unfold Price at budget
  linarith only [h',budget,remote xs r he hr hs]

end
end HP
