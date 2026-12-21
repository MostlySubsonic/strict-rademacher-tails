import formal.Moment
namespace HP
open Pilot
noncomputable section

theorem win_nonneg (t x : ℝ) : 0 ≤ win t x := by unfold win; split <;> norm_num

theorem win_bound (t x : ℝ) : win t x ≤ 1 := by unfold win; split <;> norm_num

theorem rows_small (a : List ℝ) (ha : ∀ x ∈ a, 0 ≤ x) (d g x : ℝ) (hd : d ≤ -g) :
    rows a d x ≤ 2^a.length * win g x := by
  induction a generalizing d with
  | nil => rw [rows,List.length_nil,pow_zero,one_mul];apply win_le;linarith
  | cons b a ih =>
    have h := ha _ (List.mem_cons_self ..)
    have u := ih (fun y hy => ha y (List.mem_cons_of_mem _ hy))
    rw [rows,List.length_cons,pow_succ]
    linarith [u d hd,u (d-2*b) (by linarith)]

theorem rest_small (a : List ℝ) (ha : ∀ x ∈ a, 0 ≤ x) (d g x : ℝ)
    (hh : ∀ b ∈ a, d-2*b ≤ -g) : rest a d x ≤ 2^a.length * win g x := by
  induction a with
  | nil => simpa [rest] using win_nonneg g x
  | cons b a ih =>
    have hp : ∀ y ∈ a, 0 ≤ y := fun y hy => ha y (List.mem_cons_of_mem _ hy)
    have u := ih hp (fun y hy => hh y (List.mem_cons_of_mem _ hy))
    have v := rows_small a hp _ g x (hh _ (List.mem_cons_self ..))
    rw [rest,List.length_cons,pow_succ]
    linarith

def Pairs (a : List ℝ) (d g : ℝ) : Prop :=
  a.Pairwise (fun x y => d-2*x-2*y ≤ -g)

theorem singleton_budget (a : List ℝ) (ha : ∀ x ∈ a, 0 ≤ x) (d g x : ℝ)
    (hh : Pairs a d g) : rest a d x ≤ a.length + 2^a.length * win g x := by
  induction a with
  | nil => simpa [rest] using win_nonneg g x
  | cons b a ih =>
    have hp : ∀ y ∈ a, 0 ≤ y := fun y hy => ha y (List.mem_cons_of_mem _ hy)
    obtain ⟨hb,hp'⟩ := List.pairwise_cons.mp hh
    have u := ih hp hp'
    have v := rest_small a hp (d-2*b) g x hb
    rw [rest,rows_rest,List.length_cons,Nat.cast_succ,pow_succ]
    linarith [win_bound (-(d-2*b)) x]

theorem budget (b : ℝ) (a : List ℝ) (ha : ∀ x ∈ a, 0 ≤ x) (d g x : ℝ)
    (hh : Pairs (b::a) d g) :
    rows (b::a) d x ≤ ((a.length:ℝ)+1) + win (-(d-2*b)) x +
      2^(b::a).length * win g x := by
  obtain ⟨hb,hp⟩ := List.pairwise_cons.mp hh
  have h := singleton_budget a ha d g x hp
  have u := rest_small a ha (d-2*b) g x hb
  rw [rows,rows_rest a d,rows_rest a (d-2*b),List.length_cons,pow_succ]
  linarith [win_bound (-d) x]

theorem loss_eq (xs : List ℝ) (r : ℝ) :
    avg xs (win (-r)) 0 + avg xs (ge r) 0 = 1 := by
  have u : (fun x => win (-r) (-x) + ge r x) = fun _ => (1:ℝ) := by
    funext x
    unfold win ge
    split <;> split <;> linarith
  have h := congrArg (fun f => avg xs f 0) u
  dsimp only at h
  rw [avg_add,avg_neg,neg_zero,avg_constant] at h
  exact h

theorem compensation (b : ℝ) (a xs : List ℝ) (ha : ∀ x ∈ a, 0 ≤ x)
    (t g : ℝ) (hh : Pairs (b::a) ((b::a).sum-t) g)
    (paying : 2^(b::a).length * avg xs (win g) 0 ≤ avg xs (ge ((b::a).sum-t-2*b)) 0) :
    2^(b::a).length * avg ((b::a)++xs) (win t) 0 ≤ (b::a).length + (1:ℝ) := by
  have u := avg_mono xs _ _ (fun x => budget b a ha _ g x hh) 0
  rw [rows_avg,sub_sub_cancel,avg_add,avg_add,avg_constant,avg_scale] at u
  have v := loss_eq xs ((b::a).sum-t-2*b)
  simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at u paying ⊢
  linarith

theorem covered (b : ℝ) (a xs : List ℝ) (ha : ∀ x ∈ a, 0 ≤ x) (ho : Sorted xs)
    (len : (b::a).length ≤ 8) (t g r : ℝ)
    (hh : Pairs (b::a) ((b::a).sum-t) g) (hr : 0 ≤ r)
    (hr' : (b::a).sum-t-2*b ≤ r) (hg : r ≤ g)
    (gap : 17*(energy xs+r^2/4) ≤ (g-r/2)^2) :
    2^(b::a).length * avg ((b::a)++xs) (win t) 0 ≤ (b::a).length + (1:ℝ) := by
  apply compensation b a xs ha t g hh
  have hp : 0 ≤ avg xs (win g) 0 := by
    simpa only [avg_constant] using avg_mono xs (fun _ => 0) _ (win_nonneg g) 0
  have hm : (2:ℝ)^(b::a).length ≤ 256 := by
    have v := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) len
    norm_num at v
    exact v
  apply (mul_le_mul_of_nonneg_right hm hp).trans
  apply (pay_far ho r g hr hg gap).trans
  apply avg_mono
  intro y
  unfold ge
  split <;> split <;> linarith

end
end HP
