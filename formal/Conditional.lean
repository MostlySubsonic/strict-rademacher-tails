import formal.Bins
namespace HP
open Pilot
noncomputable section

theorem mirror (xs : List ℝ) (f : ℝ → ℝ) (x : ℝ) :
    avg xs (fun y => f (-y)) x = avg xs f (-x) := by
  induction xs generalizing x with
  | nil => rfl
  | cons b xs ih =>
    rw [avg,ih,ih,avg,show -(x+b) = -x-b by ring,show -(x-b) = -x+b by ring,add_comm]

def double (f : ℝ → ℝ) (x : ℝ) := f x + f (-x)

theorem doubled (xs : List ℝ) (f : ℝ → ℝ) :
    avg xs (double f) 0 = 2*avg xs f 0 := by
  unfold double
  rw [avg_add,mirror,neg_zero,two_mul]

theorem double_le (xs : List ℝ) (f g : ℝ → ℝ) (hg : ∀ x, g (-x) = g x)
    (h : ∀ x, 0 ≤ x → double f x ≤ g x) : 2*avg xs f 0 ≤ avg xs g 0 := by
  rw [← doubled]
  apply avg_mono
  intro x
  rcases le_total 0 x with hx|hx
  · exact h x hx
  · simpa only [double,neg_neg,hg,add_comm] using h (-x) (neg_nonneg.mpr hx)

theorem match_five (xs : List ℝ) (a b c d e : ℝ) (h : 0 ≤ 2*a+2*b+c+d+e) :
    avg xs (win a) 0 + avg xs (win b) 0 + avg xs (win c) 0 +
      avg xs (win d) 0 + avg xs (win e) 0 ≤ 4 := by
  have r := double_le xs (fun x => win a x + win b x + win c x + win d x + win e x)
    (fun _ => 8) (fun _ => rfl) (fun x hx => by
      have u := five_rows a b c d e x hx h
      unfold both at u
      unfold double
      dsimp only
      linarith)
  simp only [avg_add,avg_constant] at r
  linarith

/-- An increment at a strict two-sided knot, with a price for the one-sided tail. -/
structure Step where
  height : ℝ
  knot : ℝ
  price : ℝ

def stairs : List Step → ℝ → ℝ
  | [], _ => 0
  | s::ss, x => s.height*both s.knot x + stairs ss x

def charge : List Step → ℝ
  | [] => 0
  | s::ss => 2*s.height*s.price + charge ss

theorem stairs_symm (ss : List Step) (x : ℝ) : stairs ss (-x) = stairs ss x := by
  induction ss with
  | nil => rfl
  | cons s ss ih => rw [stairs,stairs,ih,both,both,neg_neg,add_comm (win _ (-x))]

theorem stairs_bound (xs : List ℝ) (ss : List Step)
    (valid : ∀ s ∈ ss, 0 ≤ s.height ∧ avg xs (win s.knot) 0 ≤ s.price) :
    avg xs (stairs ss) 0 ≤ charge ss := by
  induction ss with
  | nil =>
    change avg xs (fun _ => 0) 0 ≤ 0
    exact (avg_constant xs 0 0).le
  | cons s ss ih =>
    have hs := valid s (List.mem_cons_self ..)
    have u := ih (fun z hz => valid z (List.mem_cons_of_mem _ hz))
    have h : stairs (s::ss) = fun x => s.height*double (win s.knot) x + stairs ss x := rfl
    rw [h,avg_add,avg_scale,doubled,charge]
    linarith [mul_le_mul_of_nonneg_left hs.2 hs.1]

/-- All thresholds are evaluated on the same finite continuation.
The pointwise envelope must hold at knots as well as between them. -/
theorem conditional (head xs : List ℝ) (t c base : ℝ) (ss : List Step)
    (point : ∀ x, 0 ≤ x → double (rows head (head.sum-t)) x ≤ base + stairs ss x)
    (valid : ∀ s ∈ ss, 0 ≤ s.height ∧ avg xs (win s.knot) 0 ≤ s.price)
    (budget : base + charge ss ≤ 2*2^head.length*c) :
    avg (head++xs) (win t) 0 ≤ c := by
  have w := double_le xs _ (fun x => base + stairs ss x) (by
    intro x; simp only [stairs_symm]) point
  rw [avg_add,avg_constant,rows_avg,sub_sub_cancel] at w
  apply le_of_mul_le_mul_left _ (show 0 < 2*(2:ℝ)^head.length by positivity)
  linarith only [w,stairs_bound xs ss valid,budget]
end
end HP
