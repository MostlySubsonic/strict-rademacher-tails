import formal.Fourier
namespace HP
open Pilot
noncomputable section

def powerSum (j : ℕ) : List ℝ → ℝ
  | [] => 0
  | a::xs => a^j + powerSum j xs

theorem fourth_eq (a : List ℝ) (x : ℝ) :
    avg a (· ^ 4) x = x^4 + 6*x^2*energy a + 3*(energy a)^2 - 2*powerSum 4 a := by
  induction a generalizing x with
  | nil => simp [avg,energy,powerSum]
  | cons b a ih => rw [avg,ih,ih,energy,powerSum];ring

theorem sixth_eq (a : List ℝ) (x : ℝ) :
    avg a (· ^ 6) x = heat x (energy a) - 30*(x^2+energy a)*powerSum 4 a +
      16*powerSum 6 a := by
  induction a generalizing x with
  | nil => simp [avg,energy,powerSum,heat]
  | cons b a ih => rw [avg,ih,ih,energy,powerSum,powerSum];unfold heat;ring

theorem capMoments (a : List ℝ) (e : energy a = 1)
    (cap : ∀ x ∈ a, 3*x^2 ≤ 1) :
    3*avg a (· ^ 6) 0 + 66 ≤ 37*avg a (· ^ 4) 0 := by
  have s : 3*powerSum 6 a ≤ powerSum 4 a := by
    clear e
    induction a with
    | nil => simp [powerSum]
    | cons b a ih =>
      have h := cap b (List.mem_cons_self ..)
      have u := ih (fun y hy => cap y (List.mem_cons_of_mem _ hy))
      rw [powerSum,powerSum]
      linarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ b^4)]
  rw [fourth_eq,sixth_eq,e,heat]
  linarith

/-- Each law is specified as the expectation operator for test functions
of the squared magnitude. The two signs have the same even moments. -/
def law3 (f : ℝ → ℝ) : ℝ :=
  (3/5)*f (1489/3750) + (2/5)*f ((138/100)^2)

def law4 (f : ℝ → ℝ) : ℝ :=
  (3/4)*f (2833931/7500000) + (1874/10000)*f ((153/100)^2) +
  (4/100)*f ((170/100)^2) + (226/10000)*f ((268/100)^2)

def Represents (a : List ℝ) (law : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ f, avg a (fun x => f (x^2)) 0 = law f

theorem negative_controls (a : List ℝ) (e : energy a = 1)
    (cap : ∀ x ∈ a, 3*x^2 ≤ 1) : ¬ Represents a law3 ∧ ¬ Represents a law4 := by
  have aux (L : (ℝ → ℝ) → ℝ) (h : Represents a L) :
      3*L (· ^ 3) + 66 ≤ 37*L (· ^ 2) := by
    rw [← h,← h]
    simp only [← pow_mul]
    exact capMoments a e cap
  constructor
  · intro h
    have r := aux _ h
    norm_num [law3] at r
  · intro h
    have r := aux _ h
    norm_num [law4] at r

end

-- Integer checks are reduced in the kernel.
example : hits 2 2 0 [1,1] 0 = 0 := by decide
example : hits 3 3 0 [1,1,1] 0 = 0 := by decide
example : hits 4 4 0 [1,1,1,1] 0 = 0 := by decide
example : hits 2 8 0 (List.replicate 8 1) 0 = 9 := by decide
example : hits 3 7 0 (List.replicate 7 1) 0 = 8 := by decide
example : hits 4 8 0 (List.replicate 8 1) 0 = 9 := by decide
example : hits 4 8 6 (List.replicate 8 1) 0 = 1 := by decide
example : hits 4 8 0 [] (-10) = 0 := by decide
end HP
