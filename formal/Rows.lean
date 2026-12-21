import formal.Basic
namespace HP
open Pilot
noncomputable section

/-- All head patterns, in row units. d is the all-positive surplus. -/
def rows : List ℝ → ℝ → ℝ → ℝ
  | [], d, x => win (-d) x
  | a::as, d, x => rows as d x + rows as (d-2*a) x

/-- All except the all-positive head pattern. -/
def rest : List ℝ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | a::as, d, x => rest as d x + rows as (d-2*a) x

/-- Reflect only the all-positive row, on the common symmetric remainder. -/
def pay (as : List ℝ) (d x : ℝ) := win (-d) (-x) + rest as d x

theorem rows_rest (as : List ℝ) (d x : ℝ) :
    rows as d x = win (-d) x + rest as d x := by
  induction as with
  | nil => simp [rows,rest]
  | cons a as ih => rw [rows,rest,ih,add_assoc]

theorem rows_avg (as xs : List ℝ) (d x : ℝ) :
    avg xs (rows as d) x = 2^as.length * avg (as++xs) (win (as.sum-d)) x := by
  induction as generalizing d x with
  | nil =>
    have e : rows [] d = win (-d) := by funext;rw [rows]
    rw [e,List.length_nil,pow_zero,one_mul,List.nil_append,List.sum_nil,zero_sub]
  | cons a as ih =>
    have e : rows (a::as) d = fun z => rows as d z + rows as (d-2*a) z := by
      funext;rw [rows]
    let t := (a::as).sum-d
    have u : as.sum-d = t-a := by dsimp [t];ring
    have v : as.sum-(d-2*a) = t-(-a) := by dsimp [t];ring
    rw [e,avg_add, ih, ih, u,v,avg_shift _ t a,avg_shift _ t (-a),List.length_cons,pow_succ,
        List.cons_append,avg,add_comm a x,add_comm (-a) x,← sub_eq_add_neg]
    dsimp [t];ring

theorem pay_avg (as xs : List ℝ) (d : ℝ) :
    avg xs (pay as d) 0 = 2^as.length * avg (as++xs) (win (as.sum-d)) 0 := by
  have e : rows as d = fun z => win (-d) z + rest as d z := funext (rows_rest as d)
  rw [← rows_avg,e,avg_add]
  unfold pay
  rw [avg_add,avg_neg,neg_zero]

theorem rows_shift (as : List ℝ) (d e y x z : ℝ) (hy : 0 ≤ y)
    (h : d+x ≤ e+z) : rows as d x ≤ rows (as.map (· - y)) e z := by
  induction as generalizing d e with
  | nil => rw [List.map_nil,rows,rows];apply win_le; linarith
  | cons a as ih =>
    rw [List.map_cons,rows,rows]
    exact add_le_add (ih d e h) (ih _ _ (by linarith))

theorem pay_shift (as : List ℝ) (d y z : ℝ) (hy : 0 ≤ y) :
    pay as d (y+z) ≤ pay (as.map (· - y)) (d-y) z := by
  unfold pay
  apply add_le_add (win_le (by linarith))
  induction as with
  | nil => simp [rest]
  | cons a as ih =>
    rw [List.map_cons,rest,rest]
    exact add_le_add ih (rows_shift as _ _ y _ _ hy (by linarith))

theorem rows_zero (as : List ℝ) (d x : ℝ) (hn : ∀ a ∈ as, 0 ≤ a)
    (h : d+x ≤ 0) : rows as d x = 0 := by
  induction as generalizing d with
  | nil => rw [rows,win,if_neg (by linarith)]
  | cons a as ih =>
    have ha := hn a (by simp)
    have hs : ∀ b ∈ as, 0 ≤ b := fun b hb => hn b (List.mem_cons_of_mem _ hb)
    rw [rows,ih d hs h,ih _ hs (by linarith),add_zero]

theorem pay_miss (as : List ℝ) (d y : ℝ) (hd : 0 ≤ d)
    (ha : ∀ a ∈ as, d ≤ a) (hy : y ≤ d) : pay as d y ≤ 1 := by
  have r : rest as d y = 0 := by
    induction as with
    | nil => rfl
    | cons a as ih =>
      have hh : ∀ b ∈ as, d ≤ b := fun b hb => ha b (List.mem_cons_of_mem _ hb)
      have h := ha a (by simp)
      rw [rest,ih hh,rows_zero _ _ _ (fun b hb => hd.trans (hh b hb)) (by linarith),add_zero]
  rw [pay,r,add_zero,win]
  split <;> norm_num

end
end HP
