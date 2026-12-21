import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Pilot
theorem strict_test (s q k : ℝ) (hq : 0 < q) (hk : 0 ≤ k) :
    s / Real.sqrt q > Real.sqrt k ↔ 0 < s ∧ k * q < s ^ 2 := by
  have h := Real.sqrt_pos.mpr hq
  rw [gt_iff_lt, lt_div_iff₀ h, ← Real.sqrt_mul hk]
  constructor
  · intro a
    have hs := lt_of_le_of_lt (Real.sqrt_nonneg _) a
    exact ⟨hs, (Real.sqrt_lt' hs).mp a⟩
  · rintro ⟨hs, a⟩
    exact (Real.sqrt_lt' hs).mpr a

noncomputable def avg : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], f, x => f x
  | b :: bs, f, x => (avg bs f (x+b) + avg bs f (x-b)) / 2

theorem avg_mono (a : List ℝ) (f g : ℝ → ℝ) (h : ∀ x, f x ≤ g x) (x : ℝ) :
    avg a f x ≤ avg a g x := by
  induction a generalizing x with
  | nil => exact h x
  | cons b bs ih =>
    rw [avg, avg]
    linarith [ih (x+b), ih (x-b)]

noncomputable def prod (a : List ℝ) (f : ℝ → ℝ) : ℝ := (a.map f).prod

theorem spectral (a : List ℝ) (f : ℝ → ℝ)
    (h : ∀ x b, f (x+b) + f (x-b) = 2 * f x * f b) (x : ℝ) :
    avg a f x = f x * prod a f := by
  induction a generalizing x with
  | nil => simp [avg, prod]
  | cons b bs ih =>
    rw [avg, ih, ih, ← add_mul, h]
    simp only [prod, List.map_cons, List.prod_cons]
    ring

noncomputable def synth (terms : List (ℝ × (ℝ → ℝ))) (x : ℝ) : ℝ :=
  (terms.map (fun p => p.1 * p.2 x)).sum

theorem linearity (a : List ℝ) (terms : List (ℝ × (ℝ → ℝ))) (x : ℝ) :
    avg a (synth terms) x = (terms.map (fun p => p.1 * avg a p.2 x)).sum := by
  induction a generalizing x with
  | nil => simp [avg, synth]
  | cons b bs ih =>
    rw [avg, ih, ih]
    clear ih
    induction terms with
    | nil => simp
    | cons p ps hp =>
      simp only [List.map_cons, List.sum_cons, avg] at hp ⊢
      linarith

theorem majorant (a : List ℝ) (terms : List (ℝ × (ℝ → ℝ))) (f : ℝ → ℝ)
    (h : ∀ x, f x ≤ synth terms x)
    (hc : ∀ p ∈ terms, p.2 0 = 1 ∧ ∀ x b, p.2 (x+b) + p.2 (x-b) = 2 * p.2 x * p.2 b) :
    avg a f 0 ≤ (terms.map (fun p => p.1 * prod a p.2)).sum := by
  apply le_trans (avg_mono a f _ h 0)
  rw [linearity]
  apply le_of_eq
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [spectral a p.2 (hc p hp).2, (hc p hp).1, one_mul]
end Pilot
#check Pilot.strict_test
#print axioms Pilot.strict_test
#check Pilot.majorant
#print axioms Pilot.majorant
namespace Pilot

noncomputable def win (t x : ℝ) : ℝ := if t < x then 1 else 0
noncomputable def energy : List ℝ → ℝ
  | [] => 0
  | x :: xs => x^2 + energy xs

theorem energy_nonneg (xs : List ℝ) : 0 ≤ energy xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => rw [energy]; exact add_nonneg (sq_nonneg _) ih

theorem avg_add (xs : List ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    avg xs (fun y => f y + g y) x = avg xs f x + avg xs g x := by
  induction xs generalizing x with
  | nil => rfl
  | cons b bs ih => rw [avg, ih, ih, avg, avg]; ring

theorem avg_shift (xs : List ℝ) (t u x : ℝ) :
    avg xs (win (t-u)) x = avg xs (win t) (u+x) := by
  induction xs generalizing x with
  | nil => simp only [avg,win,sub_lt_iff_lt_add',add_comm]
  | cons b bs ih => rw [avg, ih, ih, avg, ← add_assoc, ← add_sub_assoc]

theorem avg_neg (xs : List ℝ) (t x : ℝ) :
    avg xs (fun y => win t (-y)) x = avg xs (win t) (-x) := by
  induction xs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    rw [avg, ih, ih, avg, show -(x+b) = -x-b by ring, show -(x-b) = -x+b by ring,add_comm]

noncomputable def cost (a b c d x : ℝ) : ℝ :=
  win (-d) (-x) + win (2*a-d) x + win (2*b-d) x + win (2*c-d) x +
  win (2*(a+b)-d) x + win (2*(a+c)-d) x + win (2*(b+c)-d) x + win (2*(a+b+c)-d) x

theorem expand (xs : List ℝ) (a b c t d : ℝ) (hd : d=a+b+c-t) :
    avg xs (cost a b c d) 0 = 8*avg (a::b::c::xs) (win t) 0 := by
  unfold cost
  simp only [avg_add, avg_neg, neg_zero, avg, zero_add]
  have aux (s : ℝ) : avg xs (win s) 0 = avg xs (win t) (t-s) := by
    simpa using avg_shift xs t (t-s) 0
  rw [aux,aux,aux,aux,aux,aux,aux,aux]
  subst d
  ring_nf

def Bound (xs : List ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → 2 * energy xs ≤ t^2 → avg xs (win t) 0 ≤ 1/8

theorem win_le {t u x y : ℝ} (h : x-t ≤ y-u) : win t x ≤ win u y := by
  unfold win
  split <;> split <;> linarith

theorem trans (xs : List ℝ) (y : ℝ) (f : ℝ → ℝ) (z : ℝ) :
    avg xs (fun x => f (y+x)) z = avg xs f (y+z) := by
  induction xs generalizing z with
  | nil => rfl
  | cons b bs ih => rw [avg, ih, ih, avg, ← add_assoc, ← add_sub_assoc]

theorem moved (xs : List ℝ) (a b c t d y s : ℝ) (ht : 0 < t)
    (hd : d=a+b+c-t) (hp : 0 ≤ d) (hy : d ≤ y)
    (hw : y*(y-d) ≤ s) (he : 2*(a^2+b^2+c^2+s+energy xs) ≤ t^2)
    (ih : Bound ((a-y)::(b-y)::(c-y)::xs)) :
    avg xs (cost a b c d) y ≤ 1 := by
  have yn : 0 ≤ y := hp.trans hy
  have sn : 0 ≤ s := le_trans (mul_nonneg yn (sub_nonneg.mpr hy)) hw
  have cs : (t+d)^2 ≤ 3*(a^2+b^2+c^2) := by
    rw [hd]
    nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]
  have hdt : d ≤ t := by
    by_contra! hh
    nlinarith [energy_nonneg xs,mul_nonneg hp ht.le]
  have ht' : 0 < t-2*y := by
    by_contra! hh
    have hs : t ≤ 2*y := by linarith
    nlinarith [energy_nonneg xs, mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hdt),
      mul_nonneg hp ht.le, sq_nonneg (2*y-t),sq_nonneg d]
  have he' : 2*energy ((a-y)::(b-y)::(c-y)::xs) ≤ (t-2*y)^2 := by
    simp only [energy]
    rw [hd] at hw
    nlinarith
  have sub := ih (t-2*y) ht' he'
  have hd' : d-y = (a-y)+(b-y)+(c-y)-(t-2*y) := by linarith
  have bound := expand xs (a-y) (b-y) (c-y) (t-2*y) (d-y) hd'
  have cmp : avg xs (fun x => cost a b c d (y+x)) 0 ≤
      avg xs (cost (a-y) (b-y) (c-y) (d-y)) 0 := by
    apply avg_mono
    intro x
    unfold cost
    repeat' apply add_le_add
    all_goals (apply win_le; linarith only [yn])
  rw [trans,add_zero] at cmp
  linarith

theorem walk (a b c t d : ℝ) (ht : 0 < t) (hd : d = a+b+c-t)
    (hp : 0 ≤ d) (ha : d ≤ a) (hb : d ≤ b) (hc : d ≤ c)
    (n : ℕ) (hyp : ∀ l : List ℝ, l.length < n → Bound l)
    (xs : List ℝ) (y s : ℝ)
    (hn : xs.length+3 ≤ n)
    (ord : xs.Pairwise (· ≥ ·)) (pos : ∀ x ∈ xs, 0 ≤ x)
    (he : 2*(a^2+b^2+c^2+s+energy xs) ≤ t^2)
    (hy : y ≤ d) (hw : ∀ x ∈ xs, y*x ≤ s) :
    avg xs (cost a b c d) y ≤ 1 := by
  induction xs generalizing y s with
  | nil =>
    have zero (z : ℝ) (hz : d ≤ z) : win (2*z-d) y = 0 := by
      exact if_neg (by linarith)
    have small : win (-d) (-y) ≤ 1 := by unfold win; split <;> norm_num
    rw [avg,cost,zero a ha,zero b hb,zero c hc,zero (a+b) (by linarith),
        zero (a+c) (by linarith),zero (b+c) (by linarith),zero (a+b+c) (by linarith)]
    linarith
  | cons x xs ih =>
    obtain ⟨hx, ho⟩ := List.pairwise_cons.mp ord
    have hnn := pos x (List.mem_cons_self ..)
    have tailpos : ∀ z ∈ xs, 0 ≤ z := fun z hz => pos z (List.mem_cons_of_mem _ hz)
    have hs := hw x (List.mem_cons_self ..)
    rw [energy] at he
    rw [List.length_cons] at hn
    have ht' : 2*(a^2+b^2+c^2+(s+x^2)+energy xs) ≤ t^2 := by linarith
    have lo : avg xs (cost a b c d) (y-x) ≤ 1 := by
      apply ih (y-x) (s+x^2) (by omega) ho tailpos ht' (by linarith)
      intro z hz
      nlinarith [hw z (List.mem_cons_of_mem _ hz),tailpos z hz,mul_nonneg hnn (tailpos z hz)]
    have hi : avg xs (cost a b c d) (y+x) ≤ 1 := by
      by_cases hit : d ≤ y+x
      · apply moved xs a b c t d (y+x) (s+x^2) ht hd hp hit _ ht'
        · apply hyp
          simp only [List.length_cons]
          omega
        · nlinarith [mul_nonneg (show 0 ≤ y+x by linarith) (sub_nonneg.mpr hy)]
      · apply ih (y+x) (s+x^2) (by omega) ho tailpos ht' (by linarith)
        intro z hz
        nlinarith [hw z (List.mem_cons_of_mem _ hz),mul_nonneg hnn (sub_nonneg.mpr (hx z hz))]
    rw [avg]
    linarith

theorem positive_chamber (xs : List ℝ) (a b c t : ℝ) (ht : 0 < t)
    (he : 2 * energy (a::b::c::xs) ≤ t^2)
    (hp : t ≤ a+b+c)
    (ord : xs.Pairwise (· ≥ ·)) (pos : ∀ x ∈ xs, 0 ≤ x)
    (hyp : ∀ l : List ℝ, l.length < (a::b::c::xs).length → Bound l) :
    avg (a::b::c::xs) (win t) 0 ≤ 1/8 := by
  simp only [energy] at he
  have aux (x y z : ℝ) (h : 2*(x^2+y^2+z^2+energy xs) ≤ t^2) : x+y ≤ t := by
    by_contra! hh
    nlinarith [sq_nonneg (x-y),sq_nonneg z,energy_nonneg xs]
  have h := walk a b c t (a+b+c-t) ht rfl (by linarith)
    (by linarith [aux b c a (by linarith)]) (by linarith [aux a c b (by linarith)])
    (by linarith [aux a b c (by linarith)])
    _ hyp xs 0 0 (by simp) ord pos (by linarith) (by linarith) (by simp)
  rw [expand xs a b c t _ rfl] at h
  linarith
end Pilot
#check Pilot.positive_chamber
#print axioms Pilot.positive_chamber

namespace Pilot
noncomputable def ge (r x : ℝ) : ℝ := if r ≤ x then 1 else 0

theorem halfspace (xs : List ℝ) (r y : ℝ) (h : r ≤ y) :
    1 ≤ 2 * avg xs (ge r) y := by
  have aux (zs : List ℝ) (x : ℝ) :
      1 ≤ avg zs (ge r) (y+x) + avg zs (ge r) (y-x) := by
    induction zs generalizing x with
    | nil =>
      simp only [avg, ge]
      split <;> split <;> linarith
    | cons b bs ih =>
      rw [avg, avg]
      have h₁ := ih (x+b)
      have h₂ := ih (x-b)
      rw [← add_assoc, ← sub_sub] at h₁
      rw [← add_sub_assoc, show y-(x-b) = y-x+b by ring] at h₂
      linarith
  simpa only [add_zero, sub_zero, two_mul] using aux xs 0

def Comparison (q c : ℝ) : Prop :=
  ∀ (xs : List ℝ) (t : ℝ), 0 ≤ t → q * energy xs ≤ t^2 → avg xs (win t) 0 ≤ c

theorem hit_bound (xs : List ℝ) (g r v q c y s : ℝ) (hq : 0 < q) (hc : 0 ≤ c)
    (hr : 0 ≤ r) (hg : r ≤ g)
    (gap : (q+1)*(v+r^2/4) ≤ (g-r/2)^2)
    (he : s+energy xs ≤ v) (hy : r ≤ y) (hs : y*(y-r) ≤ s)
    (hyp : Comparison q c) :
    avg xs (win g) y ≤ 2*c * avg xs (ge r) y := by
  have ht : 0 ≤ g-y := by
    by_contra! h
    have hv : 0 ≤ v+r^2/4 := by
      nlinarith [energy_nonneg xs, mul_nonneg (hr.trans hy) (sub_nonneg.mpr hy)]
    nlinarith [energy_nonneg xs, mul_nonneg hq.le hv,
      mul_nonneg (show 0 ≤ y-g by linarith) (sub_nonneg.mpr hg),
      sq_pos_of_ne_zero (show y-g ≠ 0 by linarith)]
  have bound : q * energy xs ≤ (g-y)^2 := by
    have h₁ : 0 ≤ (q+1)*((g-y)^2-q*(v-y*(y-r))) := by
      have e : (q+1)*((g-y)^2-q*(v-y*(y-r))) =
        q*((g-r/2)^2-(q+1)*(v+r^2/4)) + ((q+1)*(y-r/2)-(g-r/2))^2 := by ring
      rw [e]
      exact add_nonneg (mul_nonneg hq.le (sub_nonneg.mpr gap)) (sq_nonneg _)
    have h₂ := nonneg_of_mul_nonneg_right h₁ (show 0 < q+1 by linarith)
    have h₃ : energy xs ≤ v-y*(y-r) := by linarith
    linarith [mul_le_mul_of_nonneg_left h₃ hq.le]
  have a := hyp xs (g-y) ht bound
  rw [avg_shift, add_zero] at a
  linarith [mul_le_mul_of_nonneg_left (halfspace xs r y hy) hc]

theorem walk_bound (g r v q c : ℝ) (hq : 0 < q) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hg : r ≤ g) (gap : (q+1)*(v+r^2/4) ≤ (g-r/2)^2)
    (hyp : Comparison q c)
    (xs : List ℝ) (y s : ℝ)
    (ord : xs.Pairwise (· ≥ ·)) (pos : ∀ x ∈ xs, 0 ≤ x)
    (he : s+energy xs ≤ v) (hy : y ≤ r) (hw : ∀ x ∈ xs, y*x ≤ s) :
    avg xs (win g) y ≤ 2*c * avg xs (ge r) y := by
  induction xs generalizing y s with
  | nil =>
    simp only [avg, win, ge]
    split <;> split <;> nlinarith
  | cons x xs ih =>
    obtain ⟨hx,ho⟩ := List.pairwise_cons.mp ord
    have hp := pos x (List.mem_cons_self ..)
    have hxs : ∀ z ∈ xs, 0 ≤ z := fun z hz => pos z (List.mem_cons_of_mem _ hz)
    rw [energy] at he
    have he' : s+x^2+energy xs ≤ v := by linarith
    have lo : avg xs (win g) (y-x) ≤ 2*c * avg xs (ge r) (y-x) := by
      apply ih (y-x) (s+x^2) ho hxs he' (by linarith)
      intro z hz
      nlinarith [hw z (List.mem_cons_of_mem _ hz),mul_nonneg hp (hxs z hz)]
    have hi : avg xs (win g) (y+x) ≤ 2*c * avg xs (ge r) (y+x) := by
      by_cases h : r ≤ y+x
      · apply hit_bound xs g r v q c (y+x) (s+x^2) hq hc hr hg gap he' h _ hyp
        nlinarith [hw x (List.mem_cons_self ..),
          mul_nonneg (hr.trans h) (sub_nonneg.mpr hy)]
      · apply ih (y+x) (s+x^2) ho hxs he' (by linarith)
        intro z hz
        nlinarith [hw z (List.mem_cons_of_mem _ hz),mul_nonneg hp (sub_nonneg.mpr (hx z hz))]
    rw [avg, avg]
    linarith

theorem loss_gain (xs : List ℝ) (g r q c : ℝ) (hq : 0 < q) (hc : 0 ≤ c)
    (hr : 0 ≤ r) (hg : r ≤ g) (gap : (q+1)*(energy xs+r^2/4) ≤ (g-r/2)^2)
    (ord : xs.Pairwise (· ≥ ·)) (pos : ∀ x ∈ xs, 0 ≤ x) (hyp : Comparison q c) :
    avg xs (win g) 0 ≤ 2*c * avg xs (ge r) 0 :=
  walk_bound g r (energy xs) q c hq hc hr hg gap hyp xs 0 0 ord pos
    (by simp) hr (by simp)
end Pilot
#check Pilot.loss_gain
#print axioms Pilot.loss_gain

namespace Pilot
theorem triple_zero (xs : List ℝ) (f : ℝ → ℝ) (h0 : f 0 = 1)
    (h : ∀ x b, f (x+b) + f (x-b) = 2 * f x * f b)
    (z : avg xs f 0 = 0) :
    avg xs (fun x => f (3*x)) 0 = 0 := by
  have eq : ∀ x b : ℝ, f (3*(x+b)) + f (3*(x-b)) = 2*f (3*x)*f (3*b) := by
    intro x b
    rw [mul_add, mul_sub, h]
  rw [spectral _ _ h, h0, one_mul] at z
  rw [spectral xs (fun x => f (3*x)) eq, mul_zero, h0, one_mul]
  induction xs with
  | nil => simp [prod] at z
  | cons b bs ih =>
    rw [show prod (b::bs) f = f b * prod bs f by simp [prod]] at z
    simp only [prod, List.map_cons, List.prod_cons]
    rcases mul_eq_zero.mp z with hz | hz
    · have hh := h (2*b) b
      rw [show 2*b+b=3*b by ring, show 2*b-b=b by ring, hz] at hh
      rw [show f (3*b)=0 by linarith, zero_mul]
    · exact mul_eq_zero.mpr (.inr (ih hz))

noncomputable def both (t y : ℝ) : ℝ := win t y + win t (-y)

theorem five_rows (a b c d e y : ℝ) (hy : 0 ≤ y)
    (h : 0 ≤ 2*a+2*b+c+d+e) :
    both a y + both b y + both c y + both d y + both e y ≤ 8 := by
  have aux (t : ℝ) : both t y ≤ 2 ∧
      (both t y = 0 ∨ t < (3-2*both t y)*y) := by
    unfold both win
    split <;> split <;> constructor
    all_goals first | linarith | left; linarith | right; linarith
  obtain ⟨ua,ha⟩ := aux a
  obtain ⟨ub,hb⟩ := aux b
  obtain ⟨uc,hc⟩ := aux c
  obtain ⟨ud,hd⟩ := aux d
  obtain ⟨ue,he⟩ := aux e
  rcases ha with ha|ha
  · linarith
  rcases hb with hb|hb
  · linarith
  rcases hc with hc|hc
  · linarith
  rcases hd with hd|hd
  · linarith
  rcases he with he|he
  · linarith
  apply le_of_not_gt
  intro hh
  have coarse : 21 ≤ 2*(2*both a y + 2*both b y + both c y + both d y + both e y) := by
    have disc (t : ℝ) (ht : 0 < both t y) : both t y = 1 ∨ both t y = 2 := by
      unfold both win at ht ⊢
      split <;> split <;> first | left; linarith | right; linarith | rename_i h1 h2; simp [h1,h2] at ht
    rcases disc a (by linarith) with h1 | h1 <;> rcases disc b (by linarith) with h2 | h2
    all_goals first | linarith
  linarith [mul_le_mul_of_nonneg_right coarse hy]
end Pilot
#check Pilot.triple_zero
#print axioms Pilot.triple_zero
#check Pilot.five_rows
#print axioms Pilot.five_rows
