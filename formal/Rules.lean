import formal.Signed
namespace HP
open Pilot
noncomputable section

theorem affine (xs : List ℝ) (f : ℝ → ℝ) (n : ℕ) (B u s : ℝ)
    (hs : 0 ≤ s) (hu : energy xs ≤ u)
    (point : ∀ x, f x ≤ (B - s*(oddFactor n * u^n)) + s * x^(2*n)) :
    avg xs f 0 ≤ B := by
  have h := avg_mono xs _ _ point 0
  rw [avg_add,avg_constant,avg_scale] at h
  have r := (moment xs n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (energy_nonneg xs) hu n) (Nat.cast_nonneg _))
  linarith only [h,mul_le_mul_of_nonneg_left r hs]

theorem moment_rows (head xs : List ℝ) (t c u s : ℝ) (n : ℕ)
    (hs : 0 ≤ s) (hu : energy xs ≤ u)
    (point : ∀ x, 0 ≤ x → double (rows head (head.sum-t)) x ≤
      (2*2^head.length*c - s*(oddFactor n * u^n)) + s*x^(2*n)) :
    avg (head++xs) (win t) 0 ≤ c := by
  have bound : ∀ x, double (rows head (head.sum-t)) x ≤
      (2*2^head.length*c - s*(oddFactor n * u^n)) + s*x^(2*n) := by
    intro x
    rcases le_total 0 x with h|h
    · exact point x h
    · simpa only [double,neg_neg,add_comm,pow_mul,neg_sq] using point (-x) (neg_nonneg.mpr h)
  have h := affine xs _ n _ _ _ hs hu bound
  rw [doubled,rows_avg,sub_sub_cancel] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2*(2:ℝ)^head.length by positivity)
  linarith only [h]

def window (a x : ℝ) := if |x| < a then (1:ℝ) else 0

theorem window_avg (xs : List ℝ) (a : ℝ) (ha : 0 < a) :
    avg xs (window a) 0 + 2*avg xs (ge a) 0 = 1 := by
  have e : (fun x => window a x + (1:ℝ)) = double (win (-a)) := by
    funext x
    unfold window double win
    simp only [abs_lt]
    by_cases lo : -a < x
    · by_cases hi : x < a
      · simp [lo,hi,show -a < -x by linarith]
      · simp [lo,hi,show ¬(-a < -x) by linarith]
    · simp [lo,show -a < -x by linarith]
  have u := congrArg (fun f => avg xs f 0) e
  dsimp only at u
  rw [avg_add,avg_constant,doubled] at u
  linarith only [u,loss_eq xs a]

def joint (a h c x : ℝ) := double (win h) x + c*window a x

theorem joint_iff (xs : List ℝ) (a h c : ℝ) (ha : 0 < a) :
    avg xs (joint a h c) 0 ≤ c ↔ avg xs (win h) 0 ≤ c*avg xs (ge a) 0 := by
  unfold joint
  rw [avg_add,avg_scale,doubled]
  have p := congrArg (fun z => c*z) (window_avg xs a ha)
  dsimp only at p
  constructor <;> intro u <;> linarith only [p,u]

theorem joint_majorant (xs : List ℝ) (a h c r e : ℝ) (ha : 0 < a)
    (ts : List (ℝ × (ℝ → ℝ))) (fe : Harmonics ts)
    (point : ∀ x, joint a h c x ≤ synth ts x + both r x)
    (remoteCost : avg xs (both r) 0 ≤ e)
    (sum : Price xs ts + e ≤ c) : avg xs (win h) 0 ≤ c*avg xs (ge a) 0 := by
  apply (joint_iff xs a h c ha).mp
  have w := avg_mono xs _ _ point 0
  rw [avg_add] at w
  have p := majorant xs ts (synth ts) (fun _ => le_rfl) fe
  exact w.trans ((add_le_add p remoteCost).trans sum)

/-- Gaussian comparison is an external input. Q denotes a supplied normal-tail
function. No property of Q or external bound is assumed without an explicit hypothesis. -/
def NormalInput (Q : ℝ → ℝ) : Prop :=
  ∀ a : List ℝ, energy a ≤ 1 → ∀ t : ℝ, 0 ≤ t →
    avg a (win t) 0 ≤ 159/50 * Q t

def CentralInput : Prop :=
  ∀ a : List ℝ, energy a = 1 →
    ∀ t : ℝ, 0 < t →
    (7*t^2 ≤ 1 → 1/4 ≤ avg a (ge t) 0) ∧
    (5*t^2 ≤ 1 → 29/128 ≤ avg a (ge t) 0) ∧
    (3*t^2 ≤ 1 → 3/16 ≤ avg a (ge t) 0) ∧
    (3*t^2 ≤ 2 → 1/8 ≤ avg a (ge t) 0) ∧
    (t ≤ 1 → 7/64 ≤ avg a (ge t) 0)

theorem scalar_price (Q : ℝ → ℝ) (gauss : NormalInput Q) (tom : Comparison 1 (1/4))
    (s2 : Comparison 2 (1/8)) (xs : List ℝ) (e : energy xs = 1)
    (k c t : ℝ) (ih : ScaleBound k c xs) (ht : 0 < t) :
    avg xs (win t) 0 ≤ 159/50*Q t ∧
    (1 ≤ t^2 → avg xs (win t) 0 ≤ 1/4) ∧
    (2 ≤ t^2 → avg xs (win t) 0 ≤ 1/8) ∧
    (k ≤ t^2 → avg xs (win t) 0 ≤ c) := by
  exact ⟨gauss xs e.le t ht.le,fun h => tom xs t ht.le (by rwa [e,mul_one]),
    fun h => s2 xs t ht.le (by rwa [e,mul_one]),fun h => ih t ht (by rwa [e,mul_one])⟩

theorem small_loss (lower : CentralInput) (xs : List ℝ) (e : energy xs = 1)
    (a : ℝ) (ha : 0 < a) (hu : a ≤ 1/4) :
    1/4 ≤ avg xs (ge a) 0 ∧ avg xs (ge a) 0 ≤ 1/2 := by
  have r := (lower xs e a ha).1 (by nlinarith)
  have v : 0 ≤ avg xs (window a) 0 := by
    conv => lhs;rw [← avg_constant xs 0 0]
    apply avg_mono
    intro x;unfold window;split <;> norm_num
  exact ⟨r,by linarith [window_avg xs a ha]⟩
end
end HP
