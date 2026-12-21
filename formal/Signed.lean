import formal.Specification
namespace HP
open Pilot
noncomputable section

/-- Bounds on a real product conditional on its sign. A zero upper bound
can encode an impossible strict sign. The floor applies to either sign. -/
structure Signed where
  pos : ℝ
  neg : ℝ
  floor : ℝ

def Signed.Has (u : Signed) (x : ℝ) : Prop :=
  0 ≤ u.pos ∧ 0 ≤ u.neg ∧ 0 ≤ u.floor ∧ x ≤ u.pos ∧ -x ≤ u.neg ∧ u.floor ≤ |x|

def Signed.join (u v : Signed) : Signed :=
  ⟨max (u.pos*v.pos) (u.neg*v.neg), max (u.pos*v.neg) (u.neg*v.pos), u.floor*v.floor⟩

theorem signed_join {x y : ℝ} {u v : Signed} (hx : u.Has x) (hy : v.Has y) :
    (u.join v).Has (x*y) := by
  obtain ⟨a,b,c,d,e,f⟩ := hx
  obtain ⟨g,h,i,j,k,l⟩ := hy
  unfold Signed.Has Signed.join
  simp only
  refine ⟨le_max_of_le_left (mul_nonneg a g), le_max_of_le_left (mul_nonneg a h),
    mul_nonneg c i, ?_,?_,by rw [abs_mul];exact mul_le_mul f l i (abs_nonneg _)⟩
  · rcases le_total 0 y with yp|yn
    · exact le_max_of_le_left (mul_le_mul d j yp a)
    · rw [← neg_mul_neg x y]
      exact le_max_of_le_right (mul_le_mul e k (neg_nonneg.mpr yn) b)
  · rcases le_total 0 y with yp|yn
    · rw [← neg_mul]
      exact le_max_of_le_right (mul_le_mul e j yp b)
    · rw [← mul_neg]
      exact le_max_of_le_left (mul_le_mul d k (neg_nonneg.mpr yn) a)

def assemble (f : ℝ → Signed) : List ℝ → Signed
  | [] => ⟨1,0,1⟩
  | x::xs => (f x).join (assemble f xs)

theorem signed_all (xs : List ℝ) (f : ℝ → Signed) (g : ℝ → ℝ)
    (h : ∀ x ∈ xs, (f x).Has (g x)) : (assemble f xs).Has (prod xs g) := by
  induction xs with
  | nil => norm_num [assemble,Signed.Has,prod]
  | cons a xs ih =>
    rw [assemble,show prod (a::xs) g = g a * prod xs g by simp [prod]]
    exact signed_join (h _ (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

def Signed.cost (s : Signed) (w : ℝ) : ℝ :=
  if 0 ≤ w then w*(if s.pos = 0 then -s.floor else s.pos)
  else (-w)*(if s.neg = 0 then -s.floor else s.neg)

theorem signed_cost {s : Signed} {x : ℝ} (h : s.Has x) (w : ℝ) : w*x ≤ s.cost w := by
  obtain ⟨_,_,_,p,q,l⟩ := h
  rw [Signed.cost]
  split
  next hw =>
    apply mul_le_mul_of_nonneg_left _ hw
    split
    next hz =>
      rw [abs_of_nonpos (p.trans_eq hz)] at l
      linarith
    · exact p
  next hw =>
    rw [← neg_mul_neg w x]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    split
    next hz =>
      rw [abs_of_nonneg (by linarith : 0 ≤ x)] at l
      linarith
    · exact q

theorem harmonic_signed (xs : List ℝ) (t r c : ℝ) (he : energy xs = 1)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (hs : 48 ≤ r^2)
    (terms : List (ℝ × (ℝ → ℝ))) (h : Harmonics terms)
    (pos : ∀ x, 0 ≤ synth terms x) (band : ∀ x, t < |x| → |x| ≤ r → 1 ≤ synth terms x)
    (bound : (ℝ × (ℝ → ℝ)) → Signed)
    (valid : ∀ p ∈ terms, (bound p).Has (prod xs p.2))
    (budget : (terms.map (fun p => (bound p).cost p.1)).sum + 1/1000000000 ≤ 2*c) :
    avg xs (win t) 0 ≤ c := by
  apply harmonic_bound xs t r c he ht hr hs terms h pos band
  exact le_trans (add_le_add (List.sum_le_sum
    (fun p hp => signed_cost (valid p hp) p.1)) le_rfl) budget

/-- Transfer an endpoint margin through the quadratic interpolation remainder. -/
theorem interpolate {l r x y goal M : ℝ} (m : 0 ≤ M) (a : goal+M/8 ≤ l)
    (b : goal+M/8 ≤ r) (h : 0 ≤ x) (u : x ≤ 1)
    (err : (1-x)*l+x*r-M*x*(1-x)/2 ≤ y) : goal ≤ y := by
  linarith only [err, mul_le_mul_of_nonneg_left a (sub_nonneg.mpr u),
    mul_le_mul_of_nonneg_left b h, mul_nonneg m (sq_nonneg (2*x-1))]
end
end HP
