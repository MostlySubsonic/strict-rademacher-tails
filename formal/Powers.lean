import formal.Geometry
namespace HP
open Pilot
noncomputable section

theorem duplex (x b : ℝ) (hx : 0 ≤ x) (hb : 0 ≤ b) (n : ℕ) :
    0 ≤ (x+b)^n - (x-b)^n ∧
    (x+b)^(n+1)-(x-b)^(n+1) ≤ (n+1:ℝ)*b*((x+b)^n+(x-b)^n) := by
  have pos (m : ℕ) : |(x-b)^m| ≤ (x+b)^m := by
    rw [abs_pow]
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  induction n with
  | zero => norm_num; linarith
  | succ n ih =>
    refine ⟨sub_nonneg.mpr ((le_abs_self _).trans (pos _)),?_⟩
    have up := mul_le_mul_of_nonneg_left ih.2 hx
    have rem := mul_nonneg (show 0 ≤ ((n:ℝ)+1)*b^2 by positivity) ih.1
    rw [Nat.cast_succ,pow_succ _ (n+1),pow_succ _ (n+1)]
    simp only [pow_succ] at up ⊢
    linarith only [up,rem]

theorem derivative_pos (x b : ℝ) (hb : 0 ≤ b) (n : ℕ) :
    b*((x+b)^(2*n+1)-(x-b)^(2*n+1)) ≤
      (2*n+1:ℝ)*b^2*((x+b)^(2*n)+(x-b)^(2*n)) := by
  have hh (z : ℝ) (h : 0 ≤ z) :=
    mul_le_mul_of_nonneg_left (duplex z b h hb (2*n)).2 hb
  rcases le_total 0 x with hx|hx
  · have r := hh x hx
    rw [Nat.cast_mul,Nat.cast_ofNat] at r
    linarith
  · have r := hh (-x) (by linarith)
    rw [show -x+b=-(x-b) by ring,show -x-b=-(x+b) by ring,
      Nat.cast_mul,Nat.cast_ofNat] at r
    simp only [pow_succ _ (2*n),pow_mul,neg_sq] at r ⊢
    linarith

theorem derivative (x b : ℝ) (n : ℕ) :
    b*((x+b)^(2*n+1)-(x-b)^(2*n+1)) ≤
      (2*n+1:ℝ)*b^2*((x+b)^(2*n)+(x-b)^(2*n)) := by
  rcases le_total 0 b with hb|hb
  · exact derivative_pos x b hb n
  · have r := derivative_pos x (-b) (by linarith) n
    rw [← sub_eq_add_neg,sub_neg_eq_add] at r
    linarith

theorem mean_derivative (xs : List ℝ) (x b : ℝ) (n : ℕ) :
    b*(avg xs (· ^ (2*n+1)) (x+b) - avg xs (· ^ (2*n+1)) (x-b)) ≤
      (2*n+1:ℝ)*b^2*(avg xs (· ^ (2*n)) (x+b) + avg xs (· ^ (2*n)) (x-b)) := by
  induction xs generalizing x with
  | nil => exact derivative x b n
  | cons a xs ih =>
    simp only [avg,show x+b+a=x+a+b by ring,show x+b-a=x-a+b by ring,
      show x-b+a=x+a-b by ring, show x-b-a=x-a-b by ring]
    linarith only [ih (x+a),ih (x-a)]

theorem centered_moment (xs : List ℝ) (x : ℝ) (n : ℕ) :
    avg xs (fun y => (y-x)*y^(2*n+1)) x ≤
      (2*n+1:ℝ)*energy xs*avg xs (· ^ (2*n)) x := by
  induction xs generalizing x with
  | nil => simp [avg,energy]
  | cons b xs ih =>
    have w (a : ℝ) : avg xs (fun y => (y-x)*y^(2*n+1)) (x+a) =
        avg xs (fun y => (y-(x+a))*y^(2*n+1)) (x+a) + a*avg xs (· ^ (2*n+1)) (x+a) := by
      rw [← avg_scale,← avg_add]
      congr 1
      funext y
      ring
    have wm := w (-b)
    rw [← sub_eq_add_neg] at wm
    rw [avg,avg,energy,w,wm]
    linarith only [ih (x+b),ih (x-b),mean_derivative xs x b n]

def oddFactor : ℕ → ℕ
  | 0 => 1
  | n+1 => (2*n+1)*oddFactor n

theorem moment (xs : List ℝ) (n : ℕ) :
    avg xs (· ^ (2*n)) 0 ≤ oddFactor n * (energy xs)^n := by
  induction n with
  | zero => simp [oddFactor,avg_constant]
  | succ n ih =>
    have h := centered_moment xs 0 n
    have f : (fun y : ℝ => (y-0)*y^(2*n+1)) = (· ^ (2*(n+1))) := by
      funext y
      rw [show 2*(n+1) = (2*n+1)+1 by omega,pow_succ _ (2*n+1),sub_zero,mul_comm]
    rw [f] at h
    apply h.trans
    apply (mul_le_mul_of_nonneg_left ih (mul_nonneg (by positivity) (energy_nonneg xs))).trans
    rw [oddFactor,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,pow_succ]
    exact le_of_eq (by ring)
end
end HP
